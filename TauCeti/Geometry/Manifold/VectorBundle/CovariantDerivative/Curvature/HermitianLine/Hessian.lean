/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# The Hessian of `|α|²` along a complex line, for a section of a Hermitian line

Let `(V, J, ∇)` be a Hermitian line (`CovariantDerivative.IsHermitianLine`) over a manifold with
an almost complex structure `j`, with curvature `R = f J`
(`CovariantDerivative.lineCurvatureForm`), and let `α` be a smooth section with
`θ = ∂bar_∇ α = (∇α + J ∇α ∘ j) / 2` (`CovariantDerivative.covariantDBar`). This file computes
the sum of the second derivatives of `α` along `v` and `j v`.

* For any connection `∇ᵀ` on the tangent bundle, the second covariant derivative of `α` in a
  `j`-rotated direction is
  `∇²α(u, j w) = J ∇²α(u, w) - 2 J (∇_u θ)(w) - ∇_{(∇_u j) w} α`
  (`CovariantDerivative.IsHermitianLine.secondCovariantDerivative_apply_apply_eq_sub_covariantDBar`).
  It follows from the formula for the covariant derivative of `∂bar_∇ α`
  (`CovariantDerivative.hom_covariantDBar_apply`), since `J` is parallel.
* If `∇ᵀ` is torsion free, the Ricci identity `∇²α(j v, v) - ∇²α(v, j v) = R(j v, v) α` turns this
  into the identity on a complex line
  `∇²α(v, v) + ∇²α(j v, j v) = f(v, j v) α + 2 ((∇_v θ)(v) - J (∇_{j v} θ)(v))`
  `  - J ∇_{(∇_v j) v} α - ∇_{(∇_{j v} j) v} α`
  (`CovariantDerivative.IsHermitianLine.secondCovariantDerivative_add_secondCovariantDerivative_eq`).
* On a Riemannian manifold whose almost complex structure `j` is orthogonal with closed Kähler
  form, the Levi-Civita derivative of `j` satisfies the quasi-Kähler identity
  `(∇_{j v} j) v = -j ((∇_v j) v)`
  (`TauCeti.SmoothAlmostComplexStructure.hom_apply_apply_anticomm_left_of_mextDerivₗ_kahlerTwoForm_eq_zero`),
  and the two terms in `∇j` collapse to `-2 J θ((∇_v j) v)`. Pairing with `α`, the Hessian of
  `|α|²` along `v` and `j v` is
  `Hess |α|² (v, v) + Hess |α|² (j v, j v) = 4 |∇_v α|² + 2 f(v, j v) |α|²`
  `  + 4 ⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 8 ⟪∇_v α, θ(v)⟫ + 8 |θ(v)|²`
  (`CovariantDerivative.IsHermitianLine.hessian_norm_sq_add_hessian_norm_sq_eq`).
  For a section with `∂bar_∇ α = 0` near the point this is
  `Hess |α|² (v, v) + Hess |α|² (j v, j v) = 4 |∇_v α|² + 2 f(v, j v) |α|²`
  (`CovariantDerivative.IsHermitianLine.hessian_norm_sq_add_hessian_norm_sq_eq_of_covariantDBar_eq_zero`).

No integrability of `j` and no parallelism of `j` are assumed: the terms in `∇j` are kept until
the quasi-Kähler identity removes them. On flat space with a constant complex structure these are
the identities `TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq` and
`TauCeti.SeibergWitten.fderiv_fderiv_norm_sq_add_eq_of_covariantDBar_eq_zero` of the flat model.
In Taubes's bound on the Hermitian part of the curvature of a solution of the Seiberg–Witten
equations on a symplectic four-manifold, `V` is the twisting line `E`, `α` is the component of the
spinor along the canonical line, and the Hessian of `|α|²` along `v` and `j v` is the term of the
Laplacian of the curvature that the curvature equation produces.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 7 (the Ricci identities).
-/

public section

open Bundle Filter
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x} (j : TauCeti.SmoothAlmostComplexStructure I M)
  {α : Π x : M, V x}

/-- **The second covariant derivative in a `j`-rotated direction.** For a smooth section `α` of a
Hermitian line and any connection `∇ᵀ` on the tangent bundle,

`∇²α(u, j w) = J ∇²α(u, w) - 2 J (∇_u ∂bar_∇ α)(w) - ∇_{(∇_u j) w} α`,

where `∇²α` is built with `∇ᵀ` and `∇_u j` is the derivative of `j` for `∇ᵀ`. -/
theorem secondCovariantDerivative_apply_apply_eq_sub_covariantDBar (hL : cov.IsHermitianLine J)
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hα : CMDiff ∞ (T% α)) (x : M) (u w : TangentSpace I x) :
    cov.secondCovariantDerivative covT α x u (j x w) =
      J x (cov.secondCovariantDerivative covT α x u w) -
        (2 : ℝ) • J x (covT.hom cov (cov.covariantDBar J j α) x u w) -
        cov α x (covT.hom covT j.toEndomorphism x u w) := by
  rw [cov.hom_covariantDBar_apply covT j hL.contMDiff hα x u w, hL.hom_eq_zero x]
  simp only [zero_apply, add_zero, map_smul, map_add, hL.apply_apply, smul_add, smul_neg,
    smul_smul]
  norm_num
  abel

/-- **Second derivatives of a section along a complex line.** For a smooth section `α` of a
Hermitian line with curvature form `f` and a torsion-free connection `∇ᵀ` on the tangent bundle,
with `θ = ∂bar_∇ α`,

`∇²α(v, v) + ∇²α(j v, j v) = f(v, j v) α + 2 ((∇_v θ)(v) - J (∇_{j v} θ)(v))`
`  - J ∇_{(∇_v j) v} α - ∇_{(∇_{j v} j) v} α`. -/
theorem secondCovariantDerivative_add_secondCovariantDerivative_eq (hL : cov.IsHermitianLine J)
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : covT.IsTorsionFree) (hα : CMDiff ∞ (T% α)) (x : M) (v : TangentSpace I x) :
    cov.secondCovariantDerivative covT α x v v +
        cov.secondCovariantDerivative covT α x (j x v) (j x v) =
      cov.lineCurvatureForm J x ![v, j x v] • α x +
        (2 : ℝ) • (covT.hom cov (cov.covariantDBar J j α) x v v -
          J x (covT.hom cov (cov.covariantDBar J j α) x (j x v) v)) -
        J x (cov α x (covT.hom covT j.toEndomorphism x v v)) -
        cov α x (covT.hom covT j.toEndomorphism x (j x v) v) := by
  -- The Ricci identity exchanges the slots of `∇²α(j v, v)` at the cost of `R(j v, v) α`.
  have hR := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree covT ht hα x (j x v) v
  rw [hL.curvatureTensor_eq_lineCurvatureForm_smul,
    ContinuousAlternatingMap.apply_vecCons_swap] at hR
  rw [secondCovariantDerivative_apply_apply_eq_sub_covariantDBar j hL covT hα x (j x v) v,
    eq_add_of_sub_eq hR, secondCovariantDerivative_apply_apply_eq_sub_covariantDBar j hL covT hα]
  simp only [map_add, map_sub, map_smul, hL.apply_apply]
  module

section AlmostKahler

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The Hessian of `|α|²` along a complex line.** Let `α` be a smooth section of a Hermitian
line with curvature form `f`, over a Riemannian manifold whose almost complex structure `j` is
orthogonal with closed Kähler form, and let `θ = ∂bar_∇ α`. With the Levi-Civita connection on the
tangent bundle, for every tangent vector `v`,

`Hess |α|² (v, v) + Hess |α|² (j v, j v) = 4 |∇_v α|² + 2 f(v, j v) |α|²`
`  + 4 ⟪(∇_v θ)(v) - J (∇_{j v} θ)(v) - J θ((∇_v j) v), α⟫ - 8 ⟪∇_v α, θ(v)⟫ + 8 |θ(v)|²`. -/
theorem hessian_norm_sq_add_hessian_norm_sq_eq (hL : cov.IsHermitianLine J)
    (hj : ∀ (x : M) (u v : TangentSpace I x), ⟪j x u, j x v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hω : TauCeti.mextDerivₗ I 2 (j.kahlerTwoForm hj) = 0) (hα : CMDiff ∞ (T% α)) (x : M)
    (v : TangentSpace I x) :
    TauCeti.Manifold.hessian I (fun y ↦ ‖α y‖ ^ 2) x v v +
        TauCeti.Manifold.hessian I (fun y ↦ ‖α y‖ ^ 2) x (j x v) (j x v) =
      4 * ‖cov α x v‖ ^ 2 + 2 * cov.lineCurvatureForm J x ![v, j x v] * ‖α x‖ ^ 2 +
        4 * ⟪(leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x v v -
            J x ((leviCivitaConnection I M).hom cov (cov.covariantDBar J j α) x (j x v) v) -
            J x (cov.covariantDBar J j α x
              ((leviCivitaConnection I M).hom (leviCivitaConnection I M) j.toEndomorphism x v v)),
          α x⟫_ℝ -
        8 * ⟪cov α x v, cov.covariantDBar J j α x v⟫_ℝ +
        8 * ‖cov.covariantDBar J j α x v‖ ^ 2 := by
  set covT := leviCivitaConnection I M
  set θ := cov.covariantDBar J j α
  have ht : covT.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero covT).2 (torsion_leviCivitaConnection_eq_zero I)
  -- By the quasi-Kähler identity, the two terms in `∇j` collapse to `-2 J θ((∇_v j) v)`.
  have hS := secondCovariantDerivative_add_secondCovariantDerivative_eq j hL ht hα x v
  rw [j.hom_apply_apply_anticomm_left_of_mextDerivₗ_kahlerTwoForm_eq_zero hj hω x v v, map_neg,
    cov.covariantDerivative_apply_eq_sub_covariantDBar J j α (hL.apply_apply x)] at hS
  have hpair : ⟪cov.secondCovariantDerivative covT α x v v, α x⟫_ℝ +
      ⟪cov.secondCovariantDerivative covT α x (j x v) (j x v), α x⟫_ℝ =
        cov.lineCurvatureForm J x ![v, j x v] * ‖α x‖ ^ 2 +
          2 * ⟪covT.hom cov θ x v v - J x (covT.hom cov θ x (j x v) v) -
            J x (θ x (covT.hom covT j.toEndomorphism x v v)), α x⟫_ℝ := by
    rw [← inner_add_left, hS, ← real_inner_smul_left, ← real_inner_self_eq_norm_sq,
      ← real_inner_smul_left, ← inner_add_left]
    congr 1
    module
  -- `∇_{j v} α = J (∇_v α - 2 θ(v))`, and `J` is an isometry.
  have hjv : cov α x (j x v) = J x (cov α x v - (2 : ℝ) • θ x v) := by
    rw [cov.covariantDerivative_apply_eq_sub_covariantDBar J j α (hL.apply_apply x), map_sub,
      map_smul]
  have hJJ (a b : V x) : ⟪J x a, J x b⟫_ℝ = ⟪a, b⟫_ℝ := by
    rw [hL.inner_apply_left, hL.apply_apply, inner_neg_right, neg_neg]
  rw [hL.isMetricCompatible.hessian_norm_sq hα x v v,
    hL.isMetricCompatible.hessian_norm_sq hα x (j x v) (j x v), hjv, hJJ]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (cov α x v) (θ x v), norm_smul,
    Real.norm_ofNat] at hpair ⊢
  linear_combination 2 * hpair

/-- **The Hessian of `|α|²` along a complex line, for a holomorphic section.** If `∂bar_∇ α = 0`
near `x`, for a smooth section `α` of a Hermitian line with curvature form `f` over a Riemannian
manifold whose almost complex structure `j` is orthogonal with closed Kähler form, then for every
tangent vector `v` at `x`,

`Hess |α|² (v, v) + Hess |α|² (j v, j v) = 4 |∇_v α|² + 2 f(v, j v) |α|²`. -/
theorem hessian_norm_sq_add_hessian_norm_sq_eq_of_covariantDBar_eq_zero
    (hL : cov.IsHermitianLine J)
    (hj : ∀ (x : M) (u v : TangentSpace I x), ⟪j x u, j x v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hω : TauCeti.mextDerivₗ I 2 (j.kahlerTwoForm hj) = 0) (hα : CMDiff ∞ (T% α)) {x : M}
    (hdbar : ∀ᶠ y in 𝓝 x, cov.covariantDBar J j α y = 0) (v : TangentSpace I x) :
    TauCeti.Manifold.hessian I (fun y ↦ ‖α y‖ ^ 2) x v v +
        TauCeti.Manifold.hessian I (fun y ↦ ‖α y‖ ^ 2) x (j x v) (j x v) =
      4 * ‖cov α x v‖ ^ 2 + 2 * cov.lineCurvatureForm J x ![v, j x v] * ‖α x‖ ^ 2 := by
  set covT := leviCivitaConnection I M
  have h₀ : covT.hom cov (cov.covariantDBar J j α) x = 0 := by
    rw [(covT.hom cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
      ((cov.contMDiff_covariantDBar j hL.contMDiff hα x).mdifferentiableAt (by simp))
      (σ' := 0) hdbar]
    simp
  rw [hessian_norm_sq_add_hessian_norm_sq_eq j hL hj hω hα x v, h₀, hdbar.self_of_nhds]
  simp

end AlmostKahler

end CovariantDerivative.IsHermitianLine
