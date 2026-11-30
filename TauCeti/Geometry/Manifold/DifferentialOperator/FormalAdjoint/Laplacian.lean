/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic

/-!
# The Laplacian of formally adjoint pairs on a compact manifold

Let `V`, `W` and `U` be real vector bundles over a manifold `M` whose fibres carry inner
products varying continuously, and `μ` a measure on `M` that is finite on compact sets. Consider
operators `P : Γ(V) → Γ(W)` and `R : Γ(W) → Γ(U)` between smooth sections, with formal adjoints
`Q : Γ(W) → Γ(V)` and `S : Γ(U) → Γ(W)` for `μ` (`LinearMap.IsFormalAdjoint`). For a complex
`Γ(V) → Γ(W) → Γ(U)` of differential or pseudodifferential operators, the operator

`Δ = P Q + S R : Γ(W) → Γ(W)`

is its Laplacian at `W`, such as the Hodge Laplacian `d d* + d* d` of the de Rham complex. The
adjoint identities apply to compactly supported sections `u` and give its quadratic form

`∫ ⟪Δ u, u⟫ dμ = ∫ ‖Q u‖² dμ + ∫ ‖R u‖² dμ`

(`LinearMap.IsFormalAdjoint.integral_inner_comp_add_comp_apply_self`). Every section of a compact
manifold has compact support. For a measure that is moreover positive on nonempty open sets, a
compactly supported section with `∫ ‖s‖² dμ = 0` vanishes
(`ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero`), so on a compact manifold the smooth
**harmonic sections**, the solutions of `Δ u = 0`, are exactly the sections with `Q u = 0`
and `R u = 0` (`LinearMap.IsFormalAdjoint.comp_add_comp_apply_eq_zero_iff`, and
`LinearMap.IsFormalAdjoint.ker_comp_add_comp` for the kernels). Neither statement uses that
`R P = 0`.

## Main results

* `LinearMap.IsFormalAdjoint.integral_inner_comp_add_comp_apply_self`: the quadratic form of
  `P Q + S R` on compactly supported sections.
* `LinearMap.IsFormalAdjoint.comp_add_comp_apply_eq_zero_iff`: on a compact manifold, the kernel of
  `P Q + S R` is the common kernel of `Q` and `R`.
* `LinearMap.IsFormalAdjoint.ker_comp_add_comp`: the same statement as an equality of kernels.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (elliptic complexes, their Laplacians and harmonic sections).
-/

public section

open MeasureTheory Bundle
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [IsContinuousRiemannianBundle F' W]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace ℝ (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
  {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯} {S : Cₛ^∞⟮I; F'', U⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}

namespace LinearMap

/-- **The quadratic form of the Laplacian.** If `Q` is a formal adjoint of `P : Γ(V) → Γ(W)` and
`S` one of `R : Γ(W) → Γ(U)`, then on a compactly supported section `u` of `W` the Laplacian
`P Q + S R` at `W` has the quadratic form

`∫ ⟪(P Q + S R) u, u⟫ dμ = ∫ ⟪Q u, Q u⟫ dμ + ∫ ⟪R u, R u⟫ dμ`. -/
theorem IsFormalAdjoint.integral_inner_comp_add_comp_apply_self (hPQ : P.IsFormalAdjoint Q μ)
    (hRS : R.IsFormalAdjoint S μ) {u : Cₛ^∞⟮I; F', W⟯} (hu : IsCompact u.tsupport) :
    ∫ x, ⟪(P ∘ₗ Q + S ∘ₗ R) u x, u x⟫ ∂μ =
      ∫ x, ⟪Q u x, Q u x⟫ ∂μ + ∫ x, ⟪R u x, R u x⟫ ∂μ := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContMDiffSection.coe_add, Pi.add_apply,
    inner_add_left]
  rw [integral_add (ContMDiffSection.integrable_inner (Or.inr hu))
      (ContMDiffSection.integrable_inner (Or.inr hu)),
    hPQ.integral_inner_eq (Or.inr hu), hRS.symm.integral_inner_eq (Or.inr hu)]

variable [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle F'' U]

/-- **Harmonic sections.** On a compact manifold with a measure `μ` positive on nonempty open sets,
if `Q` is a formal adjoint of `P : Γ(V) → Γ(W)` and `S` one of `R : Γ(W) → Γ(U)`, then a smooth
section `u` of `W` satisfies `(P Q + S R) u = 0` exactly when `Q u = 0` and `R u = 0`. -/
theorem IsFormalAdjoint.comp_add_comp_apply_eq_zero_iff [CompactSpace M] [μ.IsOpenPosMeasure]
    (hPQ : P.IsFormalAdjoint Q μ) (hRS : R.IsFormalAdjoint S μ) (u : Cₛ^∞⟮I; F', W⟯) :
    (P ∘ₗ Q + S ∘ₗ R) u = 0 ↔ Q u = 0 ∧ R u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h.1, h.2]⟩
  have h0 := hPQ.integral_inner_comp_add_comp_apply_self hRS u.isClosed_tsupport.isCompact
  rw [h, ContMDiffSection.coe_zero] at h0
  simp only [Pi.zero_apply, inner_zero_left, integral_zero] at h0
  -- Both integrals are nonnegative and add up to `0`, so both vanish.
  have hQ := integral_nonneg (μ := μ) (f := fun x ↦ ⟪Q u x, Q u x⟫)
    fun x ↦ real_inner_self_nonneg
  have hR := integral_nonneg (μ := μ) (f := fun x ↦ ⟪R u x, R u x⟫)
    fun x ↦ real_inner_self_nonneg
  exact ⟨ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ)
      (Q u).isClosed_tsupport.isCompact (by linarith),
    ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ)
      (R u).isClosed_tsupport.isCompact (by linarith)⟩

/-- **Harmonic sections.** On a compact manifold with a measure `μ` positive on nonempty open sets,
if `Q` is a formal adjoint of `P : Γ(V) → Γ(W)` and `S` one of `R : Γ(W) → Γ(U)`, then the kernel of
the Laplacian `P Q + S R` is the common kernel of `Q` and `R`. -/
theorem IsFormalAdjoint.ker_comp_add_comp [CompactSpace M] [μ.IsOpenPosMeasure]
    (hPQ : P.IsFormalAdjoint Q μ) (hRS : R.IsFormalAdjoint S μ) :
    LinearMap.ker (P ∘ₗ Q + S ∘ₗ R) = LinearMap.ker Q ⊓ LinearMap.ker R := by
  ext u
  simpa using hPQ.comp_add_comp_apply_eq_zero_iff hRS u

end LinearMap
