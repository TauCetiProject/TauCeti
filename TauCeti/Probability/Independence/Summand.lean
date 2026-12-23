/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Recovering moments of independent summands

A finite sum of independent, a.e. strongly measurable random vectors belongs to `Lᵖ`
if and only if every summand does. No symmetry assumption is needed. Every exponent
is allowed, including zero, those below one, and infinity; neither completeness nor
separability of the normed additive commutative target is required.

This recovers the individual moment hypotheses needed to apply deterministic contraction
estimates when only the total sum is known to have a finite moment. Independence is
essential: a random vector and its negative always sum to zero.

The proof uses the two-summand result
`ProbabilityTheory.IndepFun.memLp_left_of_memLp_add`, after restricting strongly
measurable versions to a common separable integer submodule.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II:
  Probabilistic Methods and Operator Theory*, Springer, 2017, §6.1, pp. 5–10.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E} {p : ℝ≥0∞}

/-- A finite independent sum belongs to `Lᵖ` exactly when every summand does. This
includes all exponents below one and infinity, and requires neither symmetry nor
separability or completeness of the normed additive commutative target. -/
theorem memLp_sum_iff (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) :
    MemLp (fun ω ↦ ∑ i, Z i ω) p μ ↔ ∀ i, MemLp (Z i) p μ := by
  classical
  refine ⟨fun hsum i ↦ ?_, fun h ↦ memLp_finsetSum Finset.univ fun i _ ↦ h i⟩
  have := hi.isProbabilityMeasure
  -- Integer scalar multiplication suffices to localize to a separable additive subgroup.
  obtain ⟨V, -, hsep, r, hr, -, heq⟩ :=
    TauCeti.exists_separable_submodule_measurable_retraction (R := ℤ) hZ
  have : TopologicalSpace.SeparableSpace V := hsep.separableSpace
  let W : ι → Ω → V := fun k ω ↦ r (Z k ω)
  have hm (k : ι) : AEMeasurable (W k) μ := hr.comp_aemeasurable (hZ k).aemeasurable
  have hW : iIndepFun W μ := hi.comp _ fun _ ↦ hr
  have hsumW : AEStronglyMeasurable (fun ω ↦ ∑ k, W k ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hm k).aestronglyMeasurable
  have hnorm : (fun ω ↦ ‖∑ k, W k ω‖) =ᵐ[μ] fun ω ↦ ‖∑ k, Z k ω‖ := by
    filter_upwards [ae_all_iff.2 heq] with ω hω
    simp only [← Submodule.norm_coe, Submodule.coe_sum, W, hω]
  have hmem := hsum.congr_norm hsumW hnorm.symm
  -- This coordinate is independent of the sum of the remaining coordinates.
  have hind := (hW.indepFun_finsetSum_of_notMem₀ hm
    (Finset.notMem_erase i Finset.univ)).symm
  have hadd : MemLp (W i + ∑ k ∈ Finset.univ.erase i, W k) p μ := by
    rw [Finset.add_sum_erase Finset.univ W (Finset.mem_univ i), Finset.sum_fn]
    exact hmem
  have hWi := hind.memLp_left_of_memLp_add (hm i)
    (Finset.aemeasurable_sum _ fun k _ ↦ hm k) hadd
  exact hWi.congr_norm (hZ i) ((heq i).mono fun ω hω ↦ by
    simpa only [Submodule.norm_coe] using congrArg norm hω)

end ProbabilityTheory.iIndepFun
