/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SkewEndomorphism
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Extension

/-!
# The Hermitian barrier identity on an almost-Kähler four-manifold

Let `(M, g, o)` be an oriented Riemannian four-manifold with an almost complex structure `j`
compatible with the metric and the orientation, whose Kähler form `ω` is closed, and let
`(V, J, ∇)` be a Hermitian line over `M` (`CovariantDerivative.IsHermitianLine`) with curvature
`R = f_L J` (`CovariantDerivative.lineCurvatureForm`). In Taubes's analysis of the large-parameter
Seiberg–Witten equations, `V` is the twisting line, `α` is the component along the canonical line
of the rescaled spinor `α u₀ + β`, and the real curvature form `Φ = -f_L` of the connection
satisfies a curvature equation

`Φ + ⋆Φ = (k - (r / 4) |α|²) ω + η`,

where `k` collects the constant `r / 4` and the terms in `|β|²`, and `η` the remaining self-dual
terms (the component of the quadratic map off `ω`, the forcing and the background curvature).
The Hermitian part `B(v, v) = Φ(v, j v)` of `Φ` has least eigenvalue `⟨ω, Φ⟩ / 2 - |Φ⁻| / √2`,
and Hamilton's maximum principle for the Hermitian part with a non-parallel `j`
(`CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`) bounds it below
from the rough Laplacian `(∇*∇Φ)(v, j v)` at the minimizing unit vectors.

This file computes that rough Laplacian. With `θ = ∂bar_∇ α` (`CovariantDerivative.covariantDBar`),
for every tangent vector `v` at `x`,

`(∇*∇Φ)(v, j v) = -(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  + r (⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²)`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v) + 𝓡_Φ(v, j v)`

(`TauCeti.SeibergWitten.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq`), where
`𝓡_Φ` is the Weitzenböck curvature term of the metric. If `∂bar_∇ α = 0` near `x`, the terms in
`θ` drop out (`TauCeti.SeibergWitten.`
`roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq_of_covariantDBar_eq_zero`). The
curvature term is bounded by `16 C_R C_F |v|²` when the curvature of the metric and `Φ` are
bounded by `C_R` and `C_F` at `x`
(`TauCeti.SeibergWitten.abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq_sub_norm_sq`).

The identity combines the rough Laplacian of a closed two-form along a complex line on an
almost-Kähler four-manifold
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`roughLaplacian_apply_self_eq_of_add_hodgeStar_eq`),
which turns the part of the curvature equation along `ω` into the Hessian of its coefficient,
with the Hessian of `|α|²` along a complex line
(`CovariantDerivative.IsHermitianLine.hessian_norm_sq_add_hessian_norm_sq_eq`), whose curvature
term `2 f_L(v, j v) |α|²` is `-2 |α|² B(v, v)`. Neither `j` nor the metric is assumed parallel or
flat: the derivative of `j` enters only through the term `J θ((∇_v j) v)`, which vanishes with
`θ`. Its analogue on flat space with a constant complex structure, where the curvature term
vanishes and the Laplacian has the opposite sign, is
`TauCeti.SeibergWitten.laplacian_hermitianForm_apply_self_eq_add_hermitianBarrierRemainder`.
The term `-(r / 2) |α|² B(v, v)` is the potential of Taubes's barrier: for `0 ≤ r`, at a unit
vector with `B(v, v) < 0` it is nonnegative, as is `r |∇_v α|²`.

On a compact boundaryless manifold, Hamilton's maximum principle
(`CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`) turns the identity
into a lower bound `B ≥ -C`
(`TauCeti.SeibergWitten.neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq`). It is
enough to check that at each unit vector minimizing `B(w, w)` over the unit tangent vectors of
`M`, with value below `-C`, the barrier terms exceed the derivatives of `j` and the curvature of
the metric. The rough Laplacian of `Φ` is that of the smooth endomorphism field `K` with
`⟪K a, c⟫ = Φ(a, c)` (`TauCeti.SmoothTwoForm.innerOperator`).

Where `|α| ≥ s`, the barrier terms close by themselves
(`TauCeti.SeibergWitten.sub_le_barrier_of_le_norm`): the gradient terms are
`r (|∇_v α - θ(v)|² + |θ(v)|²) ≥ 0`, the potential is at least `(r / 2) |α|² C` at a unit vector
with `Φ(v, j v) ≤ -C`, and the term in `∇θ` and `∇j` is at least `-r |α| D` for a constant `D`
bounding `∇θ`, `θ` and `∇j`. So for `C` with `2 D ≤ s C` and `r s (s C / 2 - D)` larger than the
bounds on the remaining terms, the maximum principle needs its barrier condition only at
minimizing unit vectors where `|α| < s`
(`TauCeti.SeibergWitten.neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_norm_lt`),
and none at all if `|α| ≥ s` everywhere.

## Main results

* `TauCeti.SeibergWitten.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq`: the
  rough Laplacian of the curvature along a complex line, from the curvature equation.
* `TauCeti.SeibergWitten.`
  `roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq_of_covariantDBar_eq_zero`: the
  same for a section with `∂bar_∇ α = 0` near the point.
* `TauCeti.SeibergWitten.abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq_sub_norm_sq`:
  the curvature term of the metric is of order zero in `Φ`.
* `TauCeti.SeibergWitten.neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq`: the
  Hermitian part of `Φ` is bounded below by `-C` on all of `M`, provided the barrier terms
  dominate at every global minimizing unit vector with value below `-C`.
* `TauCeti.SeibergWitten.sub_le_barrier_of_le_norm`: a lower bound for the barrier terms where
  `|α| ≥ s`.
* `TauCeti.SeibergWitten.`
  `neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_norm_lt`: the barrier
  condition is only needed where `|α| < s`.
* `TauCeti.SeibergWitten.`
  `neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_forall_le_norm`: the
  Hermitian part of `Φ` is bounded below by `-C` when `|α| ≥ s` on all of `M`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Proposition 3.4).
* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 4.
-/

public section

open Bundle Filter Module CovariantDerivative
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [TopologicalSpace (TotalSpace G V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle G V] [VectorBundle ℝ G V] [ContMDiffVectorBundle ∞ G V I]
  [IsContMDiffRiemannianBundle I ∞ G V]
  {cov : _root_.CovariantDerivative I G V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x} {j : SmoothAlmostComplexStructure I M}
  {o : Manifold.Orientation I M (Fin (2 + 2))} {α : Π x : M, V x} {r : ℝ} {k : M → ℝ}
  {f : C^∞⟮I, M; ℝ⟯} {Φ η : SmoothForm I M ℝ 2}

/-- The Hessian of the coefficient `k - (r / 4) |α|²` of `ω` along a complex line, through the
Hessian of `|α|²` (`CovariantDerivative.IsHermitianLine.hessian_norm_sq_add_hessian_norm_sq_eq`)
and the identification `f_L = -Φ` of the curvature form of the line at `x`. -/
private theorem hessian_add_hessian_eq_of_eq_sub_norm_sq (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (x : M)
    (hΦL : Φ.val x = -cov.lineCurvatureForm J x) (v : TangentSpace I x) :
    -(Manifold.hessian I f x v v + Manifold.hessian I f x (j x v) (j x v)) =
      -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 +
        r * (⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
              J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
              J x (cov.covariantDBar J j α x
                ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
                  v v)),
            α x⟫_ℝ -
          2 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
          2 * ‖cov.covariantDBar J j α x v‖ ^ 2) -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) := by
  -- `|α|²` is smooth, and `k = f + (r / 4) |α|²` is `C²`.
  have hsq : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖α y‖ ^ 2) := by
    have h : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ⟪α y, α y⟫_ℝ) := (hα.inner_bundle hα).of_le (by simp)
    simpa only [real_inner_self_eq_norm_sq] using h
  have hk : k = (⇑f) + (r / 4) • fun y ↦ ‖α y‖ ^ 2 := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf]
    ring
  have hfC : ContMDiff I 𝓘(ℝ) 2 (⇑f) := f.contMDiff.of_le (by simp)
  have hHk (u : TangentSpace I x) : Manifold.hessian I k x u u =
      Manifold.hessian I f x u u + r / 4 * Manifold.hessian I (fun y ↦ ‖α y‖ ^ 2) x u u := by
    have hsq' : ContMDiff I 𝓘(ℝ) 2 ((r / 4) • fun y ↦ ‖α y‖ ^ 2) := contMDiff_const.mul hsq
    rw [hk, Manifold.hessian_add I hfC hsq', Manifold.hessian_smul I _ hsq]
  have hHα := IsHermitianLine.hessian_norm_sq_add_hessian_norm_sq_eq j hL hjo.inner_apply_apply hω
    hα x v
  -- The curvature form of the line along `(v, j v)` is `-Φ(v, j v)`.
  have hfL : cov.lineCurvatureForm J x ![v, j x v] = -Φ.val x ![v, j x v] := by
    rw [hΦL, neg_apply, neg_neg]
  beta_reduce at hHα hfL
  rw [hfL] at hHα
  rw [hHk, hHk]
  linear_combination (r / 4) * hHα

/-- **The Hermitian barrier identity on an almost-Kähler four-manifold.** Let `j` be compatible
with the metric and the orientation, with closed Kähler form `ω`, let `α` be a smooth section of a
Hermitian line `(V, J, ∇)` with `θ = ∂bar_∇ α`, and let the closed real two-form `Φ` satisfy the
curvature equation `Φ + ⋆Φ = f ω + η` with `f = k - (r / 4) |α|²`. If `Φ` is the real curvature
form `-f_L` of the line at `x`, then for every orthonormal basis `bᵢ` and tangent vector `v` at
`x`,

`(∇*∇Φ)(v, j v) = -(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  + r (⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²)`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v) + 𝓡_Φ(v, j v)`,

where `𝓡_Φ(v, j v)` is the Weitzenböck sum
`∑ᵢ (Φ(R(bᵢ, v) bᵢ, j v) + Φ(bᵢ, R(bᵢ, v) j v) - Φ(R(bᵢ, j v) bᵢ, v) - Φ(bᵢ, R(bᵢ, j v) v))` of
the curvature `R` of the metric. -/
theorem roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq
    (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (hΦ : mextDerivₗ I 2 Φ = 0)
    (hΦη : Φ + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) Φ =
      SmoothForm.funSMulₗ f (j.kahlerTwoForm hjo.inner_apply_apply) + η)
    (x : M) (hΦL : Φ.val x = -cov.lineCurvatureForm J x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
        (leviCivitaConnection I M) Φ.val x ![v, j x v] =
      -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 +
        r * (⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
              J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
              J x (cov.covariantDBar J j α x
                ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
                  v v)),
            α x⟫_ℝ -
          2 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
          2 * ‖cov.covariantDBar J j α x v‖ ^ 2) -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, j x v] +
        ∑ i, (Φ.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) v (b i), j x v] +
          Φ.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) v (j x v)] -
          Φ.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) (j x v) (b i), v] -
          Φ.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) (j x v) v]) := by
  rw [hjo.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq hω f hΦ hΦη x b v,
    hessian_add_hessian_eq_of_eq_sub_norm_sq hjo hω hL hα hf x hΦL v]

/-- **The Hermitian barrier identity for a holomorphic section.** Under the hypotheses of
`TauCeti.SeibergWitten.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq`, if moreover
`∂bar_∇ α = 0` near `x`, then

`(∇*∇Φ)(v, j v) = -(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v) + 𝓡_Φ(v, j v)`. -/
theorem roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq_of_covariantDBar_eq_zero
    (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (hΦ : mextDerivₗ I 2 Φ = 0)
    (hΦη : Φ + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) Φ =
      SmoothForm.funSMulₗ f (j.kahlerTwoForm hjo.inner_apply_apply) + η)
    {x : M} (hΦL : Φ.val x = -cov.lineCurvatureForm J x)
    (hdbar : ∀ᶠ y in 𝓝 x, cov.covariantDBar J j α y = 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
        (leviCivitaConnection I M) Φ.val x ![v, j x v] =
      -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, j x v] +
        ∑ i, (Φ.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) v (b i), j x v] +
          Φ.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) v (j x v)] -
          Φ.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) (j x v) (b i), v] -
          Φ.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) (j x v) v]) := by
  rw [roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq hjo hω hL hα hf hΦ hΦη x hΦL
    b v, ((leviCivitaConnection I M).hom cov).apply_eq_zero_of_notMem_closure
      fun h ↦ (mem_closure_iff_nhds.1 h _ hdbar).elim fun _ hy ↦ hy.2 hy.1,
    hdbar.self_of_nhds]
  simp

/-- **The Hermitian barrier identity up to a bounded term.** Under the hypotheses of
`TauCeti.SeibergWitten.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq`, suppose
that at `x` the curvature `R` of the metric and the form `Φ` are bounded by `C_R` and `C_F`:
`|R(u, w) z| ≤ C_R |u| |w| |z|` and `|Φ(a, c)| ≤ C_F |a| |c|`. Then `(∇*∇Φ)(v, j v)` differs from

`-(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  + r (⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²)`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v)`

by at most `16 C_R C_F |v|²`. -/
theorem abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq_sub_norm_sq
    (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (hΦ : mextDerivₗ I 2 Φ = 0)
    (hΦη : Φ + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) Φ =
      SmoothForm.funSMulₗ f (j.kahlerTwoForm hjo.inner_apply_apply) + η)
    (x : M) (hΦL : Φ.val x = -cov.lineCurvatureForm J x) {C_R C_F : ℝ}
    (hR : ∀ u w z : TangentSpace I x,
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hΦC : ∀ a c : TangentSpace I x, |Φ.val x ![a, c]| ≤ C_F * ‖a‖ * ‖c‖)
    (v : TangentSpace I x) :
    |((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
        (leviCivitaConnection I M) Φ.val x ![v, j x v] -
      (-(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 +
        r * (⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
              J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
              J x (cov.covariantDBar J j α x
                ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
                  v v)),
            α x⟫_ℝ -
          2 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
          2 * ‖cov.covariantDBar J j α x v‖ ^ 2) -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, j x v])| ≤
      16 * C_R * C_F * ‖v‖ ^ 2 := by
  have h := hjo.abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq hω f hΦ hΦη x hR hΦC v
  rwa [hessian_add_hessian_eq_of_eq_sub_norm_sq hjo hω hL hα hf x hΦL v] at h

/-- **Hamilton's maximum principle for the Hermitian barrier.** Let `M` be compact and
boundaryless, and assume the hypotheses of
`TauCeti.SeibergWitten.abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq_sub_norm_sq` at
every point, with `Φ = -f_L` everywhere. Let `K` be the endomorphism field of `Φ`,
`Φ(a, c) = ⟪K a, c⟫` (`TauCeti.SmoothTwoForm.innerOperator`), and bound `∇j` and `∇K` by
`|(∇_a j) u| ≤ C_j |a| |u|` and `|(∇_a K) u| ≤ C_K |a| |u|`. Let `v ∈ T_x M` be a unit vector
minimizing `Φ(w, j w)` over all unit tangent vectors `w` of `M`, with value below `-C`. Suppose
that at every such `v` the barrier terms dominate the derivatives of `j` and the curvature of the
metric:

`|∇*∇j| |K| + 2 n C_j C_K + 16 C_R C_F < -(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  + r (⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²)`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v)`,

where `θ = ∂bar_∇ α` and `n` is the dimension. Then the Hermitian part of `Φ` is bounded below by
`-C`: `-C |u|² ≤ Φ(u, j u)` for every tangent vector `u`. -/
theorem neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq [I.Boundaryless]
    [CompactSpace M] (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (hΦ : mextDerivₗ I 2 Φ = 0)
    (hΦη : Φ + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) Φ =
      SmoothForm.funSMulₗ f (j.kahlerTwoForm hjo.inner_apply_apply) + η)
    (hΦL : ∀ x, Φ.val x = -cov.lineCurvatureForm J x) {C_R C_F C_j C_K C : ℝ}
    (hR : ∀ x (u w z : TangentSpace I x),
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hΦC : ∀ x (a c : TangentSpace I x), |Φ.val x ![a, c]| ≤ C_F * ‖a‖ * ‖c‖)
    (hj : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x a u‖ ≤
        C_j * ‖a‖ * ‖u‖)
    (hK : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          (SmoothTwoForm.innerOperator Φ) x a u‖ ≤ C_K * ‖a‖ * ‖u‖)
    (hΔ : ∀ x (v : TangentSpace I x), ‖v‖ = 1 →
      (∀ y (w : TangentSpace I y), ‖w‖ = 1 → Φ.val x ![v, j x v] ≤ Φ.val y ![w, j y w]) →
      Φ.val x ![v, j x v] < -C →
      ‖((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
            (leviCivitaConnection I M) j.toEndomorphism x‖ *
          ‖SmoothTwoForm.innerOperator Φ x‖ +
        2 * finrank ℝ E * C_j * C_K + 16 * C_R * C_F <
      -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 +
        r * (⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
              J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
              J x (cov.covariantDBar J j α x
                ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
                  v v)),
            α x⟫_ℝ -
          2 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
          2 * ‖cov.covariantDBar J j α x v‖ ^ 2) -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, j x v])
    (x : M) (u : TangentSpace I x) : -C * ‖u‖ ^ 2 ≤ Φ.val x ![u, j x u] := by
  refine (isMetricCompatible_leviCivitaConnection I).forall_le_apply_vecCons_self_apply
    (fun y a c ↦ by rw [SmoothTwoForm.inner_innerOperator_apply, SmoothBundleForm.eval₂_apply])
    Φ.contMDiff j.toEndomorphism.contMDiff (SmoothTwoForm.innerOperator Φ).contMDiff
    (fun y a c ↦ ?_) TauCeti.Manifold.exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero
    (fun y v hv hmin hlt ↦ ?_) x u
  · -- `j` is skew-adjoint.
    rw [j.inner_apply_left_eq_neg_swap hjo.inner_apply_apply y a c, real_inner_comm]
  · -- The barrier identity computes `(∇*∇Φ)(v, j v)` up to `16 C_R C_F`.
    have h := abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq_sub_norm_sq hjo hω hL hα
      hf hΦ hΦη y (hΦL y) (hR y) (hΦC y) v
    rw [hv, one_pow, mul_one] at h
    have hlt' := hΔ y v hv hmin hlt
    -- The bounds on `∇j` and `∇K` are bounds on their operator norms; at the unit vector `v`
    -- such a bound `N ≤ C |v| |v|` on a norm `N` shows `0 ≤ C`.
    have hnn : ∀ {N C : ℝ}, 0 ≤ N → N ≤ C * ‖v‖ * ‖v‖ → 0 ≤ C := fun hN hNC ↦ by
      rw [hv, mul_one, mul_one] at hNC
      exact hN.trans hNC
    have hj' := ContinuousLinearMap.opNorm_le_bound₂ _ (hnn (norm_nonneg _) (hj y v v)) (hj y)
    have hK' := ContinuousLinearMap.opNorm_le_bound₂ _ (hnn (norm_nonneg _) (hK y v v)) (hK y)
    calc _ ≤ ‖((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
              (leviCivitaConnection I M) j.toEndomorphism y‖ *
            ‖SmoothTwoForm.innerOperator Φ y‖ + 2 * finrank ℝ E * C_j * C_K := by
          gcongr
          exact mul_nonneg (by positivity) ((ContinuousLinearMap.opNorm_nonneg _).trans hj')
      _ < _ := by linarith [(abs_le.1 h).1]

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- **The barrier terms where `|α|` is bounded below.** Let `j` be orthogonal at `x`, let `J` be
the complex structure of a Hermitian line, and let `v ∈ T_x M` be a unit vector with
`Φ(v, j v) ≤ -C` for some `C ≥ 0`. Bound `θ = ∂bar_∇ α`, its covariant derivative, `∇j`, the
Hessian of `k` and `d d*η` at `x` by `|θ(u)| ≤ C_θ |u|`, `|(∇_a θ)(u)| ≤ D_θ |a| |u|`,
`|(∇_a j) u| ≤ C_j |a| |u|`, `|Hess k (u, u)| ≤ C_k |u|²` and `|(d d*η)(u, j u)| ≤ C_η |u|²`, and
set `D = 2 D_θ + C_θ C_j`. If `0 ≤ r`, `s ≤ |α(x)|` and `2 D ≤ s C`, then the barrier terms
of the Hermitian barrier identity are at least `r s (s C / 2 - D) - (2 C_k + C_η)`:

`r s (s C / 2 - D) - (2 C_k + C_η) ≤ -(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  + r (⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²)`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v)`.

The potential `-(r / 2) |α|² Φ(v, j v)` is at least `(r / 2) |α|² C`, the gradient terms
`r (|∇_v α|² - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²) = r (|∇_v α - θ(v)|² + |θ(v)|²)` are nonnegative, and
the term in `∇θ` and `∇j` is at least `-r |α| D`. -/
theorem sub_le_barrier_of_le_norm {x : M}
    (hj₀ : ∀ u w : TangentSpace I x, ⟪j x u, j x w⟫_ℝ = ⟪u, w⟫_ℝ)
    (hL : cov.IsHermitianLine J) {v : TangentSpace I x} (hv : ‖v‖ = 1)
    {C s C_θ D_θ C_j C_k C_η : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hsα : s ≤ ‖α x‖)
    (hle : Φ.val x ![v, j x v] ≤ -C)
    (hθ : ∀ u : TangentSpace I x, ‖cov.covariantDBar J j α x u‖ ≤ C_θ * ‖u‖)
    (hDθ : ∀ a u : TangentSpace I x,
      ‖(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x a u‖ ≤ D_θ * ‖a‖ * ‖u‖)
    (hj : ∀ a u : TangentSpace I x,
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x a u‖ ≤
        C_j * ‖a‖ * ‖u‖)
    (hk : ∀ u : TangentSpace I x, |Manifold.hessian I k x u u| ≤ C_k * ‖u‖ ^ 2)
    (hη : ∀ u : TangentSpace I x,
      |(mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![u, j x u]| ≤ C_η * ‖u‖ ^ 2)
    (hsC : 2 * (2 * D_θ + C_θ * C_j) ≤ s * C) :
    r * s * (s * C / 2 - (2 * D_θ + C_θ * C_j)) - (2 * C_k + C_η) ≤
      -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 +
        r * (⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
              J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
              J x (cov.covariantDBar J j α x
                ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
                  v v)),
            α x⟫_ℝ -
          2 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
          2 * ‖cov.covariantDBar J j α x v‖ ^ 2) -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, j x v] := by
  set θ := cov.covariantDBar J j α
  set Dθ := (leviCivitaConnection I M).hom cov θ x
  set Dj := (leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
  set X := Dθ v v - J x (Dθ (j x v) v) - J x (θ x (Dj v v))
  have hjv : ‖j x v‖ = 1 := by
    rw [← hv, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hj₀]
  -- The term in `∇θ` and `∇j` is at most `D = 2 D_θ + C_θ C_j` in norm.
  have hCθ : 0 ≤ C_θ := by simpa [hv] using (norm_nonneg _).trans (hθ v)
  have hX : ‖X‖ ≤ 2 * D_θ + C_θ * C_j := by
    have h₁ := hDθ v v
    have h₂ := hDθ (j x v) v
    have h₃ : ‖θ x (Dj v v)‖ ≤ C_θ * C_j :=
      (hθ _).trans (mul_le_mul_of_nonneg_left (by simpa [hv] using hj v v) hCθ)
    rw [hv] at h₁ h₂
    rw [hjv] at h₂
    calc ‖X‖ ≤ ‖Dθ v v‖ + ‖J x (Dθ (j x v) v)‖ + ‖J x (θ x (Dj v v))‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by rw [hL.norm_apply, hL.norm_apply]; linarith
  have hXα : -(‖α x‖ * (2 * D_θ + C_θ * C_j)) ≤ ⟪X, α x⟫_ℝ := by
    have := (abs_le.1 (abs_real_inner_le_norm X (α x))).1
    nlinarith [norm_nonneg (α x)]
  -- The gradient terms are `|∇_v α - θ(v)|² + |θ(v)|² ≥ 0`.
  have hgrad : 0 ≤ ‖cov α x v‖ ^ 2 - 2 * ⟪cov α x v, θ x v⟫_ℝ + 2 * ‖θ x v‖ ^ 2 := by
    nlinarith [norm_sub_sq_real (cov α x v) (θ x v), sq_nonneg ‖cov α x v - θ x v‖,
      sq_nonneg ‖θ x v‖]
  have hk₁ := (abs_le.1 (hk v)).2
  have hk₂ := (abs_le.1 (hk (j x v))).2
  have hη₁ := (abs_le.1 (hη v)).1
  rw [hv] at hk₁ hη₁
  rw [hjv] at hk₂
  -- The potential is at least `(r / 2) |α|² C`, and `r |α| (|α| C / 2 - D)` increases in `|α| ≥ s`.
  have hpot : r / 2 * ‖α x‖ ^ 2 * C ≤ -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] := by
    nlinarith [mul_nonneg hr (sq_nonneg ‖α x‖)]
  have hmono : r * s * (s * C / 2 - (2 * D_θ + C_θ * C_j)) ≤
      r * ‖α x‖ * (‖α x‖ * C / 2 - (2 * D_θ + C_θ * C_j)) := by
    have h : 0 ≤ (‖α x‖ - s) * (C * (‖α x‖ + s) / 2 - (2 * D_θ + C_θ * C_j)) :=
      mul_nonneg (sub_nonneg.2 hsα) (by nlinarith [mul_nonneg hC (norm_nonneg (α x))])
    nlinarith [mul_nonneg hr h]
  nlinarith [mul_le_mul_of_nonneg_left hXα hr, mul_nonneg hr hgrad]

/-- **Hamilton's maximum principle for the Hermitian barrier, away from the small values of
`|α|`.** Assume the hypotheses of
`TauCeti.SeibergWitten.neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq` except its
barrier condition, and bound `∇*∇j`, `θ = ∂bar_∇ α`, `∇θ`, the Hessian of `k` and `d d*η` on `M`
by `|∇*∇j| ≤ C_Δ`, `|θ(u)| ≤ C_θ |u|`, `|(∇_a θ)(u)| ≤ D_θ |a| |u|`, `|Hess k (u, u)| ≤ C_k |u|²`
and `|(d d*η)(u, j u)| ≤ C_η |u|²`. Let `0 ≤ r`, `0 ≤ C` and `D = 2 D_θ + C_θ C_j`, with
`2 D ≤ s C` and

`C_Δ C_F + 2 n C_j C_K + 16 C_R C_F + 2 C_k + C_η < r s (s C / 2 - D)`,

where `n` is the dimension. Then the barrier condition holds automatically at every point where
`|α| ≥ s` (`TauCeti.SeibergWitten.sub_le_barrier_of_le_norm`), so it is only needed at the
minimizing unit vectors `v ∈ T_x M` with value below `-C` and `|α(x)| < s`: if there

`|∇*∇j| |K| + 2 n C_j C_K + 16 C_R C_F < -(r / 2) |α|² Φ(v, j v) + r |∇_v α|²`
`  + r (⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 2 ⟪∇_v α, θ(v)⟫ + 2 |θ(v)|²)`
`  - (Hess k (v, v) + Hess k (j v, j v)) + (d d*η)(v, j v)`,

then `-C |u|² ≤ Φ(u, j u)` for every tangent vector `u`. -/
theorem neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_norm_lt [I.Boundaryless]
    [CompactSpace M] (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (hΦ : mextDerivₗ I 2 Φ = 0)
    (hΦη : Φ + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) Φ =
      SmoothForm.funSMulₗ f (j.kahlerTwoForm hjo.inner_apply_apply) + η)
    (hΦL : ∀ x, Φ.val x = -cov.lineCurvatureForm J x)
    {C_R C_F C_j C_K C_Δ C_θ D_θ C_k C_η C s : ℝ}
    (hR : ∀ x (u w z : TangentSpace I x),
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hΦC : ∀ x (a c : TangentSpace I x), |Φ.val x ![a, c]| ≤ C_F * ‖a‖ * ‖c‖)
    (hj : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x a u‖ ≤
        C_j * ‖a‖ * ‖u‖)
    (hK : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          (SmoothTwoForm.innerOperator Φ) x a u‖ ≤ C_K * ‖a‖ * ‖u‖)
    (hΔj : ∀ x, ‖((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
      (leviCivitaConnection I M) j.toEndomorphism x‖ ≤ C_Δ)
    (hθ : ∀ x (u : TangentSpace I x), ‖cov.covariantDBar J j α x u‖ ≤ C_θ * ‖u‖)
    (hDθ : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x a u‖ ≤ D_θ * ‖a‖ * ‖u‖)
    (hk : ∀ x (u : TangentSpace I x), |Manifold.hessian I k x u u| ≤ C_k * ‖u‖ ^ 2)
    (hη : ∀ x (u : TangentSpace I x),
      |(mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![u, j x u]| ≤ C_η * ‖u‖ ^ 2)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hsC : 2 * (2 * D_θ + C_θ * C_j) ≤ s * C)
    (hrs : C_Δ * C_F + 2 * finrank ℝ E * C_j * C_K + 16 * C_R * C_F + 2 * C_k + C_η <
      r * s * (s * C / 2 - (2 * D_θ + C_θ * C_j)))
    (hΔ : ∀ x (v : TangentSpace I x), ‖v‖ = 1 → ‖α x‖ < s →
      (∀ y (w : TangentSpace I y), ‖w‖ = 1 → Φ.val x ![v, j x v] ≤ Φ.val y ![w, j y w]) →
      Φ.val x ![v, j x v] < -C →
      ‖((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
            (leviCivitaConnection I M) j.toEndomorphism x‖ *
          ‖SmoothTwoForm.innerOperator Φ x‖ +
        2 * finrank ℝ E * C_j * C_K + 16 * C_R * C_F <
      -(r / 2) * ‖α x‖ ^ 2 * Φ.val x ![v, j x v] + r * ‖cov α x v‖ ^ 2 +
        r * (⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
              J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
              J x (cov.covariantDBar J j α x
                ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x
                  v v)),
            α x⟫_ℝ -
          2 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
          2 * ‖cov.covariantDBar J j α x v‖ ^ 2) -
        (Manifold.hessian I k x v v + Manifold.hessian I k x (j x v) (j x v)) +
        (mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![v, j x v])
    (x : M) (u : TangentSpace I x) : -C * ‖u‖ ^ 2 ≤ Φ.val x ![u, j x u] := by
  refine neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq hjo hω hL hα hf hΦ hΦη hΦL
    hR hΦC hj hK (fun y v hv hmin hlt ↦ ?_) x u
  rcases lt_or_ge ‖α y‖ s with hαs | hαs
  · exact hΔ y v hv hαs hmin hlt
  -- Where `|α| ≥ s`, the barrier terms exceed `r s (s C / 2 - D) - (2 C_k + C_η)`.
  refine lt_of_lt_of_le ?_ (sub_le_barrier_of_le_norm (hjo.inner_apply_apply y) hL hv hr hC hαs
    hlt.le (hθ y) (hDθ y) (hj y) (hk y) (hη y) hsC)
  -- The left side is at most `C_Δ C_F + 2 n C_j C_K + 16 C_R C_F`.
  have hC_F : 0 ≤ C_F := by simpa [hv] using (abs_nonneg _).trans (hΦC y v v)
  have hKF := SmoothTwoForm.norm_innerOperator_le Φ hC_F fun a c ↦ by
    rw [SmoothBundleForm.eval₂_apply]
    exact hΦC y a c
  have hΔK : ‖((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
        (leviCivitaConnection I M) j.toEndomorphism y‖ * ‖SmoothTwoForm.innerOperator Φ y‖ ≤
      C_Δ * C_F :=
    mul_le_mul (hΔj y) hKF (ContinuousLinearMap.opNorm_nonneg _)
      ((ContinuousLinearMap.opNorm_nonneg _).trans (hΔj y))
  linarith

/-- **Taubes's Hermitian curvature bound where `|α|` is bounded below.** Under the hypotheses of
`TauCeti.SeibergWitten.neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_norm_lt`
without its barrier condition, if `s ≤ |α|` on all of `M`, then the Hermitian part of `Φ` is
bounded below by `-C`: `-C |u|² ≤ Φ(u, j u)` for every tangent vector `u`. -/
theorem neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_forall_le_norm
    [I.Boundaryless] [CompactSpace M] (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α))
    (hf : ∀ y, f y = k y - r / 4 * ‖α y‖ ^ 2) (hΦ : mextDerivₗ I 2 Φ = 0)
    (hΦη : Φ + SmoothForm.hodgeStar o (show 2 + 2 = 2 + 2 from rfl) Φ =
      SmoothForm.funSMulₗ f (j.kahlerTwoForm hjo.inner_apply_apply) + η)
    (hΦL : ∀ x, Φ.val x = -cov.lineCurvatureForm J x)
    {C_R C_F C_j C_K C_Δ C_θ D_θ C_k C_η C s : ℝ}
    (hR : ∀ x (u w z : TangentSpace I x),
      ‖(leviCivitaConnection I M).curvatureTensor x u w z‖ ≤ C_R * ‖u‖ * ‖w‖ * ‖z‖)
    (hΦC : ∀ x (a c : TangentSpace I x), |Φ.val x ![a, c]| ≤ C_F * ‖a‖ * ‖c‖)
    (hj : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x a u‖ ≤
        C_j * ‖a‖ * ‖u‖)
    (hK : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom (leviCivitaConnection I M)
          (SmoothTwoForm.innerOperator Φ) x a u‖ ≤ C_K * ‖a‖ * ‖u‖)
    (hΔj : ∀ x, ‖((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
      (leviCivitaConnection I M) j.toEndomorphism x‖ ≤ C_Δ)
    (hθ : ∀ x (u : TangentSpace I x), ‖cov.covariantDBar J j α x u‖ ≤ C_θ * ‖u‖)
    (hDθ : ∀ x (a u : TangentSpace I x),
      ‖(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x a u‖ ≤ D_θ * ‖a‖ * ‖u‖)
    (hk : ∀ x (u : TangentSpace I x), |Manifold.hessian I k x u u| ≤ C_k * ‖u‖ ^ 2)
    (hη : ∀ x (u : TangentSpace I x),
      |(mextDerivₗ I 1 (SmoothForm.codifferential o (show 1 + 1 + 2 = 2 + 2 from rfl) η)).val x
          ![u, j x u]| ≤ C_η * ‖u‖ ^ 2)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hsC : 2 * (2 * D_θ + C_θ * C_j) ≤ s * C)
    (hrs : C_Δ * C_F + 2 * finrank ℝ E * C_j * C_K + 16 * C_R * C_F + 2 * C_k + C_η <
      r * s * (s * C / 2 - (2 * D_θ + C_θ * C_j)))
    (hsα : ∀ x, s ≤ ‖α x‖) (x : M) (u : TangentSpace I x) :
    -C * ‖u‖ ^ 2 ≤ Φ.val x ![u, j x u] :=
  neg_mul_norm_sq_le_apply_self_of_add_hodgeStar_eq_sub_norm_sq_of_norm_lt hjo hω hL hα hf hΦ hΦη
    hΦL hR hΦC hj hK hΔj hθ hDθ hk hη hr hC hsC hrs
    (fun y _ _ hαs ↦ ((hsα y).not_gt hαs).elim) x u

end TauCeti.SeibergWitten
