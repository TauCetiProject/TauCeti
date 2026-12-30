/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.IntegralInner
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich

/-!
# The Schauder estimate on the orthogonal complement of the kernel

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, `ν` a positive continuous density measure
on `M` (`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume, and let `E`, `F` be smooth
complex vector bundles over `M` with finite-dimensional model fibres and finite bundle atlases `A`
and `B`, the fibres of `E` carrying real inner products that form a continuous Riemannian metric.
Let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of real order `m`
(`TauCeti.IsSectionClassicalElliptic`). For exponents `0 < α, α' < 1` and natural numbers `a`, `b`
with `b + α' + m = a + α` it acts as a Fredholm operator `P : C^{a,α}(E) → C^{b,α'}(F)`, whose
kernel is the finite-dimensional space of smooth solutions of `P v = 0`
(`TauCeti.IsSectionClassicalElliptic.map_ker_holderSectionPseudodifferentialCLM`).

The Schauder estimate `‖w‖_{C^{a,α}} ≤ C (‖P w‖_{C^{b,α'}} + ‖w‖_{C^{c,γ}})`
(`exists_norm_le_mul_norm_holderSectionPseudodifferentialCLM_add`, in the namespace
`TauCeti.IsSectionClassicalElliptic`) needs its lower-order term as soon as the kernel is nonzero:
on the circle, the Laplacian kills the constant function `1`. This file removes the term for the
`w` that are `L²`-orthogonal to the kernel:

`‖w‖_{C^{a,α}} ≤ C ‖P w‖_{C^{b,α'}}` whenever `∫ ⟪v, w⟫ dν = 0` for every smooth `v` with `P v = 0`.

The elements orthogonal to the kernel form a topological complement of the kernel in `C^{a,α}(E)`,
and `P` has closed range, so it is bounded below on that complement
(`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem`). This is the Hölder form of the estimates of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection` on the `L²`
Sobolev scale.

## Main results

* `TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_holderSectionPseudodifferentialCLM`: the kernel
  of `P` and its `L²`-orthogonal complement are topological complements in `C^{a,α}(E)`.
* `exists_norm_le_mul_norm_holderSectionPseudodifferentialCLM_of_integralInnerL_eq_zero`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: the Schauder estimate without lower-order term on
  the orthogonal complement of the kernel.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) (the Hölder estimates from the parametrix).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace TauCeti.IsSectionClassicalElliptic

open HolderSection

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [IsContinuousRiemannianBundle V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F) {a b : ℕ} {α α' : ℝ≥0} {ν : Measure M}
  (hν : IsPositiveDensityMeasure 𝓘(ℝ, CoordinateSpace n) ν)

/-- **The kernel of an elliptic operator and its orthogonal complement in `C^{a,α}`.** On a compact
manifold with a positive continuous density measure `ν`, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`. The kernel of `P : C^{a,α}(E) → C^{b,α'}(F)`
and the elements `w` of `C^{a,α}(E)` with `∫ ⟪v x, w x⟫ dν = 0` for every smooth solution `v` of
`P v = 0` are topological complements. So the `L²`-orthogonal projection onto the smooth kernel
extends to a continuous projection of `C^{a,α}(E)` (`Submodule.projectionL`). -/
theorem isTopCompl_ker_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm).ker.IsTopCompl
      (⨅ v : (LinearMap.ker P).restrictScalars ℝ,
        (integralInnerL A a α hν (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)).ker) := by
  have := A.compactSpace
  have := hPe.finiteDimensional_ker_restrictScalars hP
  rw [← hPe.map_ker_holderSectionPseudodifferentialCLM A B hP hα0 hα1 hα0' hα1' hm]
  exact isTopCompl_map_ofContMDiffSection hν (by simp) hα1.le ((LinearMap.ker P).restrictScalars ℝ)

/-- **The Schauder estimate without lower-order term.** On a compact manifold with a positive
continuous density measure `ν`, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of order `m`, and let `b + α' + m = a + α` for exponents `0 < α, α' < 1`. There is `C > 0`
with `‖w‖_{C^{a,α}} ≤ C ‖P w‖_{C^{b,α'}}` for every `w ∈ C^{a,α}(E)` such that
`∫ ⟪v x, w x⟫ dν = 0` for every smooth solution `v` of `P v = 0`. -/
theorem exists_norm_le_mul_norm_holderSectionPseudodifferentialCLM_of_integralInnerL_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) :
    ∃ C > 0, ∀ w : HolderSection A a α, (∀ v, P v = 0 → integralInnerL A a α hν v w = 0) →
      ‖w‖ ≤ C * ‖holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le w‖ := by
  obtain ⟨C, hC, h⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem _
    (hPe.isFredholm_holderSectionPseudodifferentialCLM A B hP hα0 hα1 hα0' hα1' hm).isClosed_range
    (hPe.isTopCompl_ker_holderSectionPseudodifferentialCLM A B hν hP hα0 hα1 hα0' hα1' hm.le)
  exact ⟨C, hC, fun w hw ↦ h w (Submodule.mem_iInf _ |>.2 fun v ↦ hw v v.property)⟩

end TauCeti.IsSectionClassicalElliptic
