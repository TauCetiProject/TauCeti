/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Variation
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# The transverse derivatives of the metric pairings along a variation

A *variation* of a curve `γ` in a manifold is a two-parameter family `F : ℝ → ℝ → M` with
`F 0 = γ`, whose first argument is the variation parameter `s` and whose second argument is the
curve parameter `t`.  Its *variation field* `V = TauCeti.Manifold.variationField I F`, defined in
`TauCeti.Geometry.Manifold.MFDeriv.Curve`, is the transverse velocity `V(t) = ∂F/∂s (0, t)`, a
tangent vector at `γ t`.  Hypotheses on a variation are stated on the uncurried map
`fun z : ℝ × ℝ ↦ F z.1 z.2`.

In a Riemannian manifold with its Levi-Civita connection, this file records pointwise derivative
formulas valid at every parameter where the family is `C²`. These give the transverse derivative
of the squared speed of the curves `F s` in the ambient or a bundled metric, and the product rule
for `⟪V, γ'⟫` along `γ`.  They are the pointwise content of the first variation of energy
(`TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic`).

Both formulas are special cases of those for a bilinear pairing of tangent vectors, in
`AlongCurve/Variation.lean`.  The versions for a nondegenerate metric of any signature, from which
the Gauss lemma is proved, are in `AlongCurve/NondegenerateMetric/Variation.lean`.  Both files are
in the directory `TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative`.

## Main results

* `TauCeti.Manifold.hasDerivAt_norm_sq_curveVelocity`: the transverse derivative of the squared
  speed at any slice is twice the pairing of the transverse field's covariant derivative
  with the curve velocity.
* `Bundle.ContMDiffRiemannianMetric.hasDerivAt_inner_curveVelocity_self`: the same squared-speed
  derivative expressed using the bundled metric's pairing.
* `TauCeti.Manifold.hasDerivAt_inner_variationField_curveVelocity`: the product rule
  `d/dt ⟪V, γ'⟫ = ⟪D_t V, γ'⟫ + ⟪V, D_t γ'⟫`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Lemma 3.5 and Ch. 9, §2,
  Proposition 2.4, whose proofs are the two derivative formulas.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2nd ed., 2018, Ch. 6, variations
  of curves and their variation fields.
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : ℝ → ℝ → M}

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
/-- The metric pairing of two differentiable vector fields, written with `innerSL`, is
differentiable. -/
private theorem mdifferentiableAt_innerSL_apply {x : M} {Y Z : Π x : M, TangentSpace I x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ innerSL ℝ (E := TangentSpace I y) (Y y) (Z y)) x := by
  simp only [innerSL_apply_apply]
  exact MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
    (b := id) hY hZ

/-- The product rule of the Levi-Civita connection for the metric pairing, written with
`innerSL`. -/
private theorem mvfderiv_innerSL_apply {x : M} {Y Z : Π x : M, TangentSpace I x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ innerSL ℝ (E := TangentSpace I y) (Y y) (Z y)) x v =
      innerSL ℝ (E := TangentSpace I x) (leviCivitaConnection I M Y x v) (Z x) +
        innerSL ℝ (E := TangentSpace I x) (Y x) (leviCivitaConnection I M Z x v) := by
  simp only [innerSL_apply_apply]
  exact (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    (fun _ ↦ v) hY hZ

/-- At a slice `s` where the family is `C²` at `(s, t)`, the transverse derivative of
squared speed is twice the pairing of the covariant derivative of the transverse velocity with
the curve velocity, `2 ⟪D_t ∂_s F(s,t), ∂_t F(s,t)⟫`.
Integrating in `t` gives the first variation of energy. -/
theorem hasDerivAt_norm_sq_curveVelocity {s t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t)) :
    HasDerivAt (fun q ↦ ‖curveVelocity I (F q) t‖ ^ 2)
      (2 * inner ℝ (alongCurve (leviCivitaConnection I M) (F s)
        (fun x ↦ curveVelocity I (fun q ↦ F q x) s) t) (curveVelocity I (F s) t)) s := by
  -- By definition `innerSL ℝ v w` is `inner ℝ v w` (`innerSL_apply_apply`). The proof uses this for
  -- the symmetry of the pairing, and to read `hself` as a statement about `inner`.
  have hself := CovariantDerivative.hasDerivAt_apply_curveVelocity_self
    (cov := leviCivitaConnection I M) (b := fun x ↦ innerSL ℝ (E := TangentSpace I x))
    (fun _ _ ↦ mdifferentiableAt_innerSL_apply) (fun _ _ ↦ mvfderiv_innerSL_apply)
    (fun v w ↦ real_inner_comm w v)
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)) hf
  exact hself.congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (real_inner_self_eq_norm_sq _).symm)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- In a fixed bundled metric, the transverse derivative of squared speed is
`2 ⟪D_t ∂_s F, ∂_t F⟫`, using the Levi-Civita connection of the metric. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.hasDerivAt_inner_curveVelocity_self {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n) {s t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    HasDerivAt (fun q ↦ g.inner (F q t) (curveVelocity I (F q) t) (curveVelocity I (F q) t))
      (2 * inner ℝ (alongCurve (leviCivitaConnection I M) (F s)
        (fun x ↦ curveVelocity I (fun q ↦ F q x) s) t) (curveVelocity I (F s) t)) s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  exact (hasDerivAt_norm_sq_curveVelocity hf).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (g.norm_sq (F q t) (curveVelocity I (F q) t)).symm)

/-- **The product rule for the variation field against the velocity.** At a parameter where the
family is `C²`, the function `t ↦ ⟪V(t), γ'(t)⟫` has derivative `⟪D_t V, γ'⟫ + ⟪V, D_t γ'⟫`.
Integrated over `[a, b]`, this is the integration by parts in the first variation formula. -/
theorem hasDerivAt_inner_variationField_curveVelocity {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun r ↦ inner ℝ (variationField I F r) (curveVelocity I (F 0) r))
      (inner ℝ (alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t)
          (curveVelocity I (F 0) t) +
        inner ℝ (variationField I F t)
          (acceleration (leviCivitaConnection I M) (F 0) t)) t :=
  -- By definition `innerSL ℝ v w` is `inner ℝ v w` (`innerSL_apply_apply`), so the general formula
  -- for the pairing `innerSL` is the one stated.
  CovariantDerivative.hasDerivAt_apply_variationField_curveVelocity
    (cov := leviCivitaConnection I M) (b := fun x ↦ innerSL ℝ (E := TangentSpace I x))
    (fun _ _ ↦ mdifferentiableAt_innerSL_apply) (fun _ _ ↦ mvfderiv_innerSL_apply) hf

end TauCeti.Manifold

end
