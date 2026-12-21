/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Hessian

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
The term `-(r / 2) |α|² B(v, v)` is the potential of Taubes's barrier: at a unit vector with
`B(v, v) < 0` it is nonnegative, as is `r |∇_v α|²`.

## Main results

* `TauCeti.SeibergWitten.roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq`: the
  rough Laplacian of the curvature along a complex line, from the curvature equation.
* `TauCeti.SeibergWitten.`
  `roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq_of_covariantDBar_eq_zero`: the
  same for a section with `∂bar_∇ α = 0` near the point.
* `TauCeti.SeibergWitten.abs_roughLaplacian_apply_self_sub_le_of_add_hodgeStar_eq_sub_norm_sq`:
  the curvature term of the metric is of order zero in `Φ`.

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
  set covT := leviCivitaConnection I M
  -- `θ` vanishes near `x`, so its covariant derivative vanishes at `x`.
  have hθ : covT.hom cov (cov.covariantDBar J j α) x = 0 := by
    rw [(covT.hom cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
      ((cov.contMDiff_covariantDBar j hL.contMDiff hα x).mdifferentiableAt (by simp))
      (σ' := 0) hdbar]
    simp
  rw [roughLaplacian_apply_self_eq_of_add_hodgeStar_eq_sub_norm_sq hjo hω hL hα hf hΦ hΦη x hΦL
    b v, hθ, hdbar.self_of_nhds]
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

end TauCeti.SeibergWitten
