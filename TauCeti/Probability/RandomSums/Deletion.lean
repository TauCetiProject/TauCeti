/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Probability.IndependentSeries.Reflection
import TauCeti.Probability.Independence.PhaseContraction

/-!
# Deleting terms from independent symmetric sums

For independent sign-symmetric random vectors, finite subsums increase in extended
`Lᵖ` norm as their index sets grow, for `1 ≤ p ≤ ∞`. No moment assumption is needed.
If the partial sums converge in measure to a specified random vector, every finite
subsum is bounded by the norm of that limit, and their supremum equals its norm.
The upper bound needs only convergence in measure against each continuous linear
functional. This also applies to complex spaces through their real scalar action.

These estimates control finite truncations of convergent random series without
assuming convergence in `Lᵖ`, or completeness or separability of the target space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 5–10, and proof of Theorem 6.4.5.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- Deleting terms from a finite independent sign-symmetric sum cannot increase its
extended `Lᵖ` norm for `1 ≤ p ≤ ∞`, even when the larger sum has infinite norm. -/
theorem eLpNorm_finsetSum_le_of_subset {Z : ι → Ω → E} {s t : Finset ι}
    (hi : iIndepFun (t.restrict Z) μ)
    (hZ : ∀ i ∈ t, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i ∈ t, (μ.map (Z i)).IsNegInvariant)
    (hst : s ⊆ t) (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ := by
  classical
  obtain ht | ht := t.eq_empty_or_nonempty
  · have hs : s = ∅ := Finset.subset_empty.mp (ht ▸ hst)
    simp [ht, hs]
  obtain ⟨j, hj⟩ := ht
  have h := hi.eLpNorm_sum_smul_le_of_phase_invariant_except_one
    (fun i ↦ hZ i i.property) ⟨j, hj⟩
    (fun i _ ↦ TauCeti.symmetricLaw_iff.mp
      (TauCeti.symmetricLaw_real_iff.2 ⟨(hZ i i.property).aemeasurable, hs i i.property⟩))
    (a := fun i : t ↦ if (i : ι) ∈ s then (1 : ℝ) else 0) (M := 1)
    (by intro i; split_ifs <;> norm_num) hp
  simp only [Finset.restrict_def, ite_smul, one_smul, zero_smul] at h
  have hsubsum (ω : Ω) :
      (∑ i : t, if (i : ι) ∈ s then Z i ω else 0) = ∑ i ∈ s, Z i ω := by
    rw [Finset.sum_coe_sort t (fun i ↦ if i ∈ s then Z i ω else 0)]
    simp only [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hst]
  have hfull (ω : Ω) : (∑ i : t, Z i ω) = ∑ i ∈ t, Z i ω :=
    Finset.sum_coe_sort t (fun i ↦ Z i ω)
  simpa only [hsubsum, hfull, ENNReal.coe_one, one_mul] using h

/-- Every finite subsum of an independent symmetric series is bounded in `Lᵖ` by a
prescribed weak scalar limit. Scalar convergence is in measure separately for every
continuous real linear functional; no moment assumption is imposed on the limit. -/
theorem eLpNorm_finsetSum_le_of_tendstoInMeasure_dual {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant)
    {S : Ω → E} (hS : AEStronglyMeasurable S μ)
    (hc : ∀ L : StrongDual ℝ E,
      TendstoInMeasure μ (fun k ω ↦ L (partialSum Z k ω)) atTop (L ∘ S))
    (s : Finset ℕ) (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ eLpNorm S p μ := by
  classical
  let n := s.sup id + 1
  have hsn : s ⊆ Finset.range n := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine ((hi.restrict (Finset.range n)).eLpNorm_finsetSum_le_of_subset
    (fun i _ ↦ hZ i) (fun i _ ↦ hs i) hsn hp).trans ?_
  have href := hi.reflected_limit_law hZ
    (fun i ↦ by simpa using
      (TauCeti.symmetricLaw_iff.mp
        (TauCeti.symmetricLaw_real_iff.2 ⟨(hZ i).aemeasurable, hs i⟩)) (-1) (by simp))
    hS hc n
  have heq : partialSum Z n = (2⁻¹ : ℝ) •
      (S - fun ω ↦ S ω - (2 : ℝ) • partialSum Z n ω) := by
    ext ω
    simp [smul_smul]
  have hsum : (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) = partialSum Z n :=
    (funext (partialSum_apply Z n)).symm
  rw [hsum, heq, eLpNorm_const_smul]
  calc
    _ ≤ ‖(2⁻¹ : ℝ)‖ₑ *
        (eLpNorm S p μ + eLpNorm (fun ω ↦ S ω - (2 : ℝ) • partialSum Z n ω) p μ) :=
      mul_le_mul' le_rfl (eLpNorm_sub_le hp)
    _ = eLpNorm S p μ := by
      rw [href.eLpNorm_eq p, ← two_mul]
      norm_num [Real.eNorm_eq_ofReal, ENNReal.ofReal_div_of_pos, ← mul_assoc,
        ENNReal.inv_mul_cancel]

/-- The norm of a limit in measure of an independent symmetric series equals the
supremum of the norms of all its finite subsums, including at the exponent infinity.
In particular, convergence in `Lᵖ` is not needed for this identity. -/
theorem eLpNorm_eq_iSup_finsetSum_of_tendstoInMeasure {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant)
    {S : Ω → E} (hc : TendstoInMeasure μ (partialSum Z) atTop S) (hp : 1 ≤ p) :
    eLpNorm S p μ = ⨆ s : Finset ℕ, eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ := by
  apply le_antisymm
  · exact eLpNorm_le_of_tendstoInMeasure
      (.of_forall fun n ↦ by
        simpa only [show partialSum Z n = (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω)
          from funext (partialSum_apply Z n)] using
          (le_iSup (fun s : Finset ℕ ↦ eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ)
            (Finset.range n))) hc
      (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i))
  · apply iSup_le
    intro s
    have hS := hc.aestronglyMeasurable
      (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i))
    exact hi.eLpNorm_finsetSum_le_of_tendstoInMeasure_dual hZ hs hS
      (fun L ↦ hc.uniformContinuous_comp L.uniformContinuous) s hp

end ProbabilityTheory.iIndepFun
