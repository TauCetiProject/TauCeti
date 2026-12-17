/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Probability.IndependentSeries.Reflection

/-!
# Deleting terms from independent symmetric sums

Deleting sign-symmetric terms from a finite independent sum cannot increase its
extended `Lᵖ` norm for `1 ≤ p ≤ ∞`. The retained terms may have arbitrary laws.
No moment assumption is needed. For an independent sign-symmetric series whose
partial sums converge in measure to a specified random vector, every finite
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

/-- Deleting sign-symmetric terms from a finite independent sum cannot increase its
extended `Lᵖ` norm for `1 ≤ p ≤ ∞`, even when the larger sum has infinite norm.
The retained terms may have arbitrary laws. -/
theorem eLpNorm_finsetSum_le_of_subset {Z : ι → Ω → E} {s t : Finset ι}
    (hi : iIndepFun (t.restrict Z) μ)
    (hZ : ∀ i ∈ t, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i ∈ t, i ∉ s → (μ.map (Z i)).IsNegInvariant)
    (hst : s ⊆ t) (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤
      eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ := by
  classical
  have := hi.isProbabilityMeasure
  let R (i : t) (ω : Ω) := if (i : ι) ∈ s then Z i ω else -Z i ω
  have hid (i : t) : IdentDistrib (Z i) (R i) μ μ := by
    by_cases his : (i : ι) ∈ s
    · simpa only [R, ite_eq_left his] using IdentDistrib.refl (hZ i i.property).aemeasurable
    · simpa only [R, ite_eq_right his, neg_one_smul] using
        ((TauCeti.symmetricLaw_iff.mp (TauCeti.symmetricLaw_real_iff.2
          ⟨(hZ i i.property).aemeasurable, hs i i.property his⟩)) (-1) (by simp)).symm
  have hjoint := IdentDistrib.pi hid hi
    (hi.comp (fun i z ↦ if (i : ι) ∈ s then z else -z) (fun i ↦ by
      split_ifs <;> fun_prop))
  have hsum : AEStronglyMeasurable (fun z : t → E ↦ ∑ i, z i)
      (μ.map fun ω (i : t) ↦ Z i ω) := by
    rw [hi.map_fun_eq_pi_map (fun (i : t) ↦ (hZ i i.property).aemeasurable)]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hZ i i.property).aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun i : t ↦ μ.map (Z i)) i).quasiMeasurePreserving
  have href := (hjoint.comp_of_aemeasurable hsum.aemeasurable).eLpNorm_eq p
  have hfull (ω : Ω) : (∑ i : t, Z i ω) = ∑ i ∈ t, Z i ω :=
    Finset.sum_coe_sort t (fun i ↦ Z i ω)
  have hreflect (ω : Ω) : (∑ i : t, R i ω) =
      ∑ i ∈ t, if i ∈ s then Z i ω else -Z i ω :=
    Finset.sum_coe_sort t (fun i ↦ if i ∈ s then Z i ω else -Z i ω)
  simp only [Function.comp_def, hfull, hreflect] at href
  have heq : (fun ω ↦ ∑ i ∈ s, Z i ω) = (2⁻¹ : ℝ) •
      ((fun ω ↦ ∑ i ∈ t, Z i ω) +
        fun ω ↦ ∑ i ∈ t, if i ∈ s then Z i ω else -Z i ω) := by
    ext ω
    simp only [Pi.smul_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    have hterm (i : ι) : Z i ω + (if i ∈ s then Z i ω else -Z i ω) =
        if i ∈ s then (2 : ℝ) • Z i ω else 0 := by split_ifs <;> simp [two_smul]
    simp [hterm, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hst,
      ← Finset.smul_sum, smul_smul]
  rw [heq, eLpNorm_const_smul]
  calc
    _ ≤ ‖(2⁻¹ : ℝ)‖ₑ *
        (eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ +
          eLpNorm (fun ω ↦ ∑ i ∈ t, if i ∈ s then Z i ω else -Z i ω) p μ) :=
      mul_le_mul' le_rfl (eLpNorm_add_le hp)
    _ = eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ := by
      rw [← href, ← two_mul]
      norm_num [Real.eNorm_eq_ofReal, ENNReal.ofReal_div_of_pos, ← mul_assoc,
        ENNReal.inv_mul_cancel]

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
  let n := (s.sup id).succ
  refine ((hi.restrict (Finset.range n)).eLpNorm_finsetSum_le_of_subset
    (fun i _ ↦ hZ i) (fun i _ _ ↦ hs i) s.subset_range_sup_succ hp).trans ?_
  have href := hi.reflected_limit_law hZ
    (fun i ↦ by simpa using
      (TauCeti.symmetricLaw_iff.mp
        (TauCeti.symmetricLaw_real_iff.2 ⟨(hZ i).aemeasurable, hs i⟩)) (-1) (by simp))
    hS hc n
  have heq : partialSum Z n = (2⁻¹ : ℝ) •
      (S - fun ω ↦ S ω - (2 : ℝ) • partialSum Z n ω) := by
    ext ω
    simp [smul_smul]
  simp only [← partialSum_apply Z n]
  rw [heq, eLpNorm_const_smul]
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
        simpa only [← partialSum_apply Z n] using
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
