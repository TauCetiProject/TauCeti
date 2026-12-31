/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
public import TauCeti.NumericalAnalysis.BoundaryElement.WeaklySingular
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth

/-!
# The double-layer operator on a `C²` boundary and its adjoint

Let `Ω ⊆ ℝ × E` be a domain of class `C²` with compact boundary `Γ = ∂Ω` of dimension `m = dim E`,
outer unit normal `ν` and surface measure `σ`, and let
`k(x, y) = ∂Φ(x - y)/∂ν(y) = ⟪ν(y), x - y⟫ / (ω |x - y|^(m + 1))` be the double-layer kernel of the
Laplace equation. On a `C²` boundary `⟪ν(y), x - y⟫` is at most a constant times `|x - y|²`, so the
kernel is weakly singular: `|k(x, y)| ≤ M |x - y|^(1 - m)`. Hence the boundary operators

`K φ(x) = ∫ k(x, y) φ(y) dσ(y)`,  `K' φ(x) = ∫ k(y, x) φ(y) dσ(y)`

are compact operators on the continuous functions on `Γ`, and they are adjoint for the pairing
`∫ φ ψ dσ`. Kress's operators have an additional factor `2`.

## Main results

* `Set.IsC2Domain.exists_abs_doubleLayerKernel_outerUnitNormal_le`: the bound
  `|k(x, y)| ≤ M |x - y|^(1 - m)` on the boundary.
* `Set.IsC2Domain.integrable_doubleLayerKernel_left`,
  `Set.IsC2Domain.integrable_doubleLayerKernel_left_mul`: the kernel `k(y, x)` of `K'`,
  and its product with an essentially bounded density, are integrable in `y` for every `x`.
* `TauCeti.exists_boundaryOperators`: `K` and `K'` are compact integral operators, adjoint for the
  pairing `∫ φ ψ dσ`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 2.30, Lemma 6.16 and
  (6.35)–(6.36), p. 91.
-/

public section

open MeasureTheory Module Set TauCeti
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- **The double-layer kernel of a `C²` boundary is weakly singular**: for a domain `Ω ⊆ ℝ × E` of
class `C²` with compact frontier, `m = dim E` the dimension of the boundary, the double-layer
kernel of the outer unit normal is at most a constant times `|x - y|^(1 - m)` on the frontier. -/
theorem Set.IsC2Domain.exists_abs_doubleLayerKernel_outerUnitNormal_le (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) :
    ∃ M : ℝ, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |doubleLayerKernel Ω.outerUnitNormal x y| ≤ M * ‖x - y‖ ^ (1 - finrank ℝ E : ℝ) := by
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hc
  have hfin : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by
    simp [Nat.add_comm]
  have hω := roundSphereVolume_pos (finrank ℝ E)
  refine ⟨|L| / roundSphereVolume (finrank ℝ E), fun x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [doubleLayerKernel_self, abs_zero]
    positivity
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hνy : |⟪Ω.outerUnitNormal y, x - y⟫| ≤ |L| * ‖x - y‖ ^ 2 := by
    have h := (hL y hy x hx).1
    rw [← neg_sub x y, inner_neg_right, abs_neg, norm_neg] at h
    exact h.trans (by gcongr; exact le_abs_self L)
  have hpow : ‖x - y‖ ^ (1 - finrank ℝ E : ℝ) = ‖x - y‖ ^ 2 / ‖x - y‖ ^ (finrank ℝ E + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hpos]
    congr 1
    push_cast
    ring
  rw [doubleLayerKernel_eq_inner_div, hfin, hpow]
  simp only [Nat.add_sub_cancel, abs_div, div_mul_div_comm,
    abs_of_pos (mul_pos hω (pow_pos hpos (finrank ℝ E + 1)))]
  gcongr

/-- **The adjoint double-layer kernel of a `C²` boundary is integrable**: on a `C²` domain with
compact boundary the kernel `∂Φ(x - y)/∂ν(x)` of the adjoint double-layer operator is integrable in
`y` against the surface measure, for every point `x`; off the boundary `ν(x) = 0` and the kernel
vanishes. For the double-layer kernel itself see `Set.IsC2Domain.integrable_doubleLayerKernel`. -/
theorem Set.IsC2Domain.integrable_doubleLayerKernel_left (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (x : WithLp 2 (ℝ × E)) :
    Integrable (fun y ↦ doubleLayerKernel Ω.outerUnitNormal y x) (boundaryMeasure Ω) := by
  by_cases hx : x ∈ frontier Ω
  swap
  · simp [doubleLayerKernel_def, outerUnitNormal_eq_zero_of_notMem_frontier hx]
  obtain ⟨M, hM⟩ := hΩ.exists_abs_doubleLayerKernel_outerUnitNormal_le hc
  obtain ⟨C, hC⟩ := (hΩ.isLipschitzDomainWith one_pos)
    |>.exists_forall_mem_frontier_lintegral_rpow_sub_le hc one_pos
  have hint : Integrable (fun y ↦ M * ‖x - y‖ ^ (1 - finrank ℝ E : ℝ)) (boundaryMeasure Ω) := by
    refine Integrable.const_mul ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩ _
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by positivity)]
    exact (hC x hx).trans_lt ENNReal.coe_lt_top
  refine hint.mono' (measurable_doubleLayerKernel_left _ x).aestronglyMeasurable ?_
  filter_upwards [ae_mem_frontier_boundaryMeasure Ω] with y hy
  rw [norm_sub_rev]
  exact hM y hy x hx

/-- On a `C²` domain with compact boundary the integrand of the adjoint double-layer operator
`TauCeti.adjointDoubleLayer` of an essentially bounded density is integrable at every
point `x`. -/
theorem Set.IsC2Domain.integrable_doubleLayerKernel_left_mul (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) {φ : WithLp 2 (ℝ × E) → ℝ} (hφ : MemLp φ ∞ (boundaryMeasure Ω))
    (x : WithLp 2 (ℝ × E)) :
    Integrable (fun y ↦ doubleLayerKernel Ω.outerUnitNormal y x * φ y) (boundaryMeasure Ω) :=
  (hΩ.integrable_doubleLayerKernel_left hc x).mul_of_top_left hφ

namespace TauCeti

/-- **The double-layer operator and its adjoint are compact** (Kress, Theorem 2.30 with
Lemma 6.16, and (6.35)–(6.36)). Let `Ω ⊆ ℝ × E` be a domain of class `C²` with compact frontier.
The double-layer kernel `∂Φ(x - y)/∂ν(y)` of the outer unit normal `ν`, and the kernel
`∂Φ(x - y)/∂ν(x)` with the two points exchanged, are the kernels of compact integral operators on
the continuous functions on the frontier, for the surface measure `σ`. The two operators are
adjoint for the pairing `∫ φ ψ dσ`. -/
theorem exists_boundaryOperators (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)] :
    ∃ A B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ),
      IsKernelOperator (surfaceMeasure Ω)
          (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A ∧
        IsKernelOperator (surfaceMeasure Ω)
          (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) B ∧
        IsCompactOperator A ∧ IsCompactOperator B ∧
        ∀ φ ψ, ∫ x, A φ x * ψ x ∂surfaceMeasure Ω = ∫ x, φ x * B ψ x ∂surfaceMeasure Ω := by
  have hc : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  have hLip := hΩ.isLipschitzDomainWith one_pos
  have := hLip.isFiniteMeasure_surfaceMeasure hc
  obtain ⟨M, hM⟩ := hΩ.exists_abs_doubleLayerKernel_outerUnitNormal_le hc
  have hk : ContinuousOn
      (Function.uncurry fun x y : frontier Ω ↦ doubleLayerKernel Ω.outerUnitNormal x y)
      {p | p.1 ≠ p.2} :=
    hΩ.continuousOn_outerUnitNormal.uncurry_doubleLayerKernel.comp
      (f := Prod.map Subtype.val Subtype.val) (by fun_prop)
      fun p hp ↦ ⟨Subtype.coe_ne_coe.2 hp, p.2.property⟩
  have hk' := hk.comp (s := {p | p.1 ≠ p.2}) continuous_swap.continuousOn fun p hp ↦ Ne.symm hp
  obtain ⟨A, hA, hAc⟩ := exists_isKernelOperator_isCompactOperator_of_weaklySingular hΩ _ hk
    one_pos fun x y _ ↦ hM x x.property y y.property
  obtain ⟨B, hB, hBc⟩ := exists_isKernelOperator_isCompactOperator_of_weaklySingular hΩ
    (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) hk' one_pos fun x y _ ↦ by
      rw [norm_sub_rev]
      exact hM y y.property x x.property
  exact ⟨A, B, hA, hB, hAc, hBc, hA.integral_apply_mul hB
    (hLip.integrable_uncurry_of_weaklySingular hk one_pos
      fun x y _ ↦ hM x x.property y y.property)⟩

end TauCeti
