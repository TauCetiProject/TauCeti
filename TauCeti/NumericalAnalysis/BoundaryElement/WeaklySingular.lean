/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.MeasureTheory.Integral.Kernel.ContinuousMap
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Kernel.WeaklySingular

/-!
# Weakly singular kernels on a boundary

Let `Ω ⊆ ℝ × E` be a Lipschitz domain, for instance a domain of class `C²`, with compact boundary
`Γ = ∂Ω` of dimension `m = dim E` and surface measure `σ = TauCeti.boundaryMeasure Ω`, seen on the
subtype `Γ` as `TauCeti.surfaceMeasure Ω`. Small balls centred on `Γ` carry surface measure at
most a constant times `r^m`, so every ball does, with another constant. Two consequences are the
tools of the classical theory of boundary integral equations:

* the **surface estimate**: for `α > 0` the integral of `|x - y|^(α - m)` over the boundary points
  `y` with `|x - y| < r` is at most `C r^α`, for every point `x` of the ambient space and every
  radius `r`;
* **weakly singular kernels are compact**: a kernel `k` on `Γ` continuous off the diagonal with
  `|k(x, y)| ≤ M |x - y|^(α - m)`, `α > 0`, is the kernel of a compact integral operator on the
  continuous functions on `Γ` (Kress, Theorem 2.30), and is integrable on `Γ × Γ`.

Kress states the compactness for `α ≤ m`; for `α > m` the kernel is bounded and the theorem holds
as well. For `m = 0` the boundary is a finite set and every kernel on it is continuous.

## Main results

* `Set.IsLipschitzDomainWith.exists_isKernelOperator_isCompactOperator_of_weaklySingular`:
  compactness of weakly singular kernels on the boundary of a Lipschitz domain.
* `Set.IsLipschitzDomainWith.integrable_uncurry_of_weaklySingular`: these kernels are integrable
  for the product of the surface measure with itself.
* `TauCeti.exists_isKernelOperator_isCompactOperator_of_weaklySingular`: the same on a `C²`
  boundary.
* `TauCeti.lintegral_rpow_le_of_isC2Domain`: the surface estimate on a `C²` boundary.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, (2.9) and Theorem 2.30.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

namespace Set

open TauCeti

/-- **Weakly singular kernels on a Lipschitz boundary are compact.** Let `Ω ⊆ ℝ × E` be a
Lipschitz domain with compact frontier, where `m = dim E` is the dimension of the boundary.
A kernel `k` on the frontier that is continuous off the diagonal and satisfies
`|k(x, y)| ≤ M |x - y|^(α - m)` for `x ≠ y`, with `α > 0`, is the kernel of a compact integral
operator on the continuous functions on the frontier, for the surface measure. Each kernel
section multiplied by a continuous density is integrable. -/
theorem IsLipschitzDomainWith.exists_isKernelOperator_isCompactOperator_of_weaklySingular
    {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L) [CompactSpace (frontier Ω)]
    (k : frontier Ω → frontier Ω → 𝕜) (hk : ContinuousOn (Function.uncurry k) {p | p.1 ≠ p.2})
    {M α : ℝ} (hα : 0 < α)
    (hkM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * ‖(x : WithLp 2 (ℝ × E)) - y‖ ^ (α - finrank ℝ E)) :
    (∀ (φ : C(frontier Ω, 𝕜)) (x : frontier Ω),
      Integrable (fun y ↦ k x y * φ y) (surfaceMeasure Ω)) ∧
      ∃ A : C(frontier Ω, 𝕜) →L[𝕜] C(frontier Ω, 𝕜),
        IsKernelOperator (surfaceMeasure Ω) k A ∧ IsCompactOperator A := by
  have hc : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension `0` the frontier is discrete and every kernel on it is continuous.
    have := hΩ.isLipschitzDomain.discreteTopology_frontier
    have := hΩ.isFiniteMeasure_surfaceMeasure hc
    let K : C(frontier Ω × frontier Ω, 𝕜) := ⟨Function.uncurry k, continuous_of_discreteTopology⟩
    have hK := isKernelOperator_kernelOperator (surfaceMeasure Ω) K
    exact ⟨fun φ x ↦ Continuous.integrable_of_compactSpace continuous_of_discreteTopology,
      _, hK, isCompactOperator_of_continuousKernel _ K hK⟩
  obtain ⟨C, hC⟩ := hΩ.exists_forall_surfaceMeasure_closedBall_le hc
  exact exists_isCompactOperator_of_weaklySingular_of_measure_closedBall_le hC
    (Nat.cast_pos.2 finrank_pos) hk hα
    fun x y hxy ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using hkM x y hxy

/-- **Weakly singular kernels on a Lipschitz boundary are integrable on the product.** Let
`Ω ⊆ ℝ × E` be a Lipschitz domain with compact frontier, where `m = dim E` is the dimension of the
boundary. A kernel `k` on the frontier that is continuous off the diagonal and satisfies
`|k(x, y)| ≤ M |x - y|^(α - m)` for `x ≠ y`, with `α > 0`, is integrable for the product of the
surface measure with itself. -/
theorem IsLipschitzDomainWith.integrable_uncurry_of_weaklySingular
    {L : ℝ≥0} (hΩ : Ω.IsLipschitzDomainWith L) [CompactSpace (frontier Ω)]
    {k : frontier Ω → frontier Ω → 𝕜} (hk : ContinuousOn (Function.uncurry k) {p | p.1 ≠ p.2})
    {M α : ℝ} (hα : 0 < α)
    (hkM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * ‖(x : WithLp 2 (ℝ × E)) - y‖ ^ (α - finrank ℝ E)) :
    Integrable (Function.uncurry k) ((surfaceMeasure Ω).prod (surfaceMeasure Ω)) := by
  have hc : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := hΩ.isLipschitzDomain.discreteTopology_frontier
    have := hΩ.isFiniteMeasure_surfaceMeasure hc
    exact Continuous.integrable_of_compactSpace continuous_of_discreteTopology
  obtain ⟨C, hC⟩ := hΩ.exists_forall_surfaceMeasure_closedBall_le hc
  exact integrable_uncurry_of_weaklySingular_of_measure_closedBall_le hC
    (Nat.cast_pos.2 finrank_pos) hk hα
    fun x y hxy ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using hkM x y hxy

end Set

namespace TauCeti

/-- **Weakly singular kernels on a `C²` boundary are compact** (Kress, Theorem 2.30). Let
`Ω ⊆ ℝ × E` be a domain of class `C²` with compact frontier, where `m = dim E` is the
dimension of the boundary. A kernel `k` on the frontier that is continuous off the diagonal and
satisfies `|k(x, y)| ≤ M |x - y|^(α - m)` for `x ≠ y`, with `α > 0`, is the kernel of a compact
integral operator on the continuous functions on the frontier, for the surface measure. -/
theorem exists_isKernelOperator_isCompactOperator_of_weaklySingular
    (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)] (k : frontier Ω → frontier Ω → 𝕜)
    (hk : ContinuousOn (Function.uncurry k) {p | p.1 ≠ p.2}) {M α : ℝ} (hα : 0 < α)
    (hkM : ∀ x y, x ≠ y → ‖k x y‖ ≤ M * ‖(x : WithLp 2 (ℝ × E)) - y‖ ^ (α - finrank ℝ E)) :
    ∃ A : C(frontier Ω, 𝕜) →L[𝕜] C(frontier Ω, 𝕜),
      IsKernelOperator (surfaceMeasure Ω) k A ∧ IsCompactOperator A :=
  ((hΩ.isLipschitzDomainWith one_pos).exists_isKernelOperator_isCompactOperator_of_weaklySingular
    k hk hα hkM).2

/-- **The surface estimate** on a `C²` boundary. Let `Ω ⊆ ℝ × E` be a domain of class `C²` with
compact frontier, `m = dim E` the dimension of the boundary and `α > 0`. There is a constant `C`
such that for every point `x` of the ambient space and every radius `r` the integral of
`|x - y|^(α - m)` over the boundary points `y` with `|x - y| < r` is at most `C r^α`. -/
theorem lintegral_rpow_le_of_isC2Domain (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)] {α : ℝ}
    (hα : 0 < α) :
    ∃ C : ℝ, ∀ (x : WithLp 2 (ℝ × E)) (r : ℝ),
      ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (α - finrank ℝ E)) ∂boundaryMeasure Ω ≤
        ENNReal.ofReal (C * r ^ α) :=
  (hΩ.isLipschitzDomainWith one_pos).exists_lintegral_ball_rpow_le
    (isCompact_iff_compactSpace.2 ‹_›) hα

end TauCeti
