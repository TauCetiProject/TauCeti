/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Sign
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.IndependentSeries.ExtendedMoment
import TauCeti.Probability.IndependentSeries.TightConvergence

/-!
# Deleting terms from independent symmetric sums

Deleting sign-symmetric terms from a finite independent sum or a convergent independent
series costs at most the quasi-triangle constant `ENNReal.LpAddConst p`. This is one for
`1 ≤ p ≤ ∞` and `2 ^ (1 / p - 1)` for `0 < p < 1`. The retained terms may have arbitrary
laws. Both the series and its subseries need only converge in probability, and neither
limit needs to have finite moments.

Let `S` be an a.e. strongly measurable random vector. Suppose that for every continuous
real linear functional `L`, the scalar partial sums converge in probability to `L ∘ S`.
Then any finite subsum whose omitted terms are symmetric has moment norm at most
`ENNReal.LpAddConst p` times that of `S` at every exponent. If all terms are symmetric,
the vector partial sums converge in probability to `S`, and `1 ≤ p ≤ ∞`, the norm of `S`
equals the supremum of the finite subsum norms. No completeness or separability is required.

The series estimates use
`ProbabilityTheory.iIndepFun.tendsto_eLpNorm_partialSum_of_tendstoInMeasure` to pass the
finite bound to the limit without a second loss in the constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 5–10, and proof of Theorem 6.4.5.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- Deleting independent sign-symmetric terms costs at most the quasi-triangle constant
at any exponent. The retained terms may have arbitrary laws. -/
theorem eLpNorm_finsetSum_le_LpAddConst_mul_of_subset {Z : ι → Ω → E} {s t : Finset ι}
    (hi : iIndepFun (t.restrict Z) μ)
    (hZ : ∀ i ∈ t, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i ∈ t, i ∉ s → (μ.map (Z i)).IsNegInvariant)
    (hst : s ⊆ t) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤
      ENNReal.LpAddConst p * eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ := by
  classical
  obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
  · simp
  let ε : t → ℤˣ := fun i ↦ if (i : ι) ∈ s then 1 else -1
  have href : eLpNorm (fun ω ↦ ∑ i ∈ t, if i ∈ s then Z i ω else -Z i ω) p μ =
      eLpNorm (fun ω ↦ ∑ i ∈ t, Z i ω) p μ := by
    simpa only [ε, ite_smul, one_smul, Units.neg_smul, Finset.restrict_def,
      ← Finset.sum_coe_sort t] using
      hi.eLpNorm_sum_units_smul_eq_of_isNegInvariant_of_ne
        (fun i ↦ hZ i i.property) ⟨j, hst hj⟩ ε
        (fun i hi ↦ hs i i.property (by intro his; simp [ε, his, hj] at hi)) p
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
  refine (mul_le_mul_right (eLpNorm_add_le' p) _).trans_eq ?_
  rw [href, ← two_mul, mul_left_comm, ← mul_assoc ‖(2⁻¹ : ℝ)‖ₑ]
  norm_num [Real.eNorm_eq_ofReal, ENNReal.ofReal_div_of_pos, ENNReal.inv_mul_cancel]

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
  simpa only [ENNReal.LpAddConst_of_one_le hp, one_mul] using
    hi.eLpNorm_finsetSum_le_LpAddConst_mul_of_subset hZ hs hst p

/-- A convergent subseries of an independent series has extended moment norm at most
`ENNReal.LpAddConst p` times that of the full limit, at every exponent. Only the omitted
terms need symmetric laws. Both limits are specified in probability. -/
theorem eLpNorm_le_LpAddConst_mul_of_tendstoInMeasure_indicator {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    {A : Set ℕ} (hs : ∀ i ∉ A, (μ.map (Z i)).IsNegInvariant)
    {S T : Ω → E} (hc : TendstoInMeasure μ (partialSum Z) atTop S)
    (ht : TendstoInMeasure μ (partialSum (A.indicator Z)) atTop T) (p : ℝ≥0∞) :
    eLpNorm T p μ ≤ ENNReal.LpAddConst p * eLpNorm S p μ := by
  classical
  have hm (i : ℕ) : AEStronglyMeasurable (A.indicator Z i) μ := by
    by_cases h : i ∈ A
    · simpa only [Set.indicator_of_mem h] using hZ i
    · rw [Set.indicator_of_notMem h]
      exact aestronglyMeasurable_const
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.LpAddConst p)
    (hi.tendsto_eLpNorm_partialSum_of_tendstoInMeasure hZ hc p)
    (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
  refine ht.eLpNorm_le_of_tendsto
    (.of_forall fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hm i))
    (.of_forall fun n ↦ ?_) hlim
  have h := (hi.restrict (Finset.range n)).eLpNorm_finsetSum_le_LpAddConst_mul_of_subset
    (fun i _ ↦ hZ i) (s := (Finset.range n).filter (· ∈ A))
    (fun i hi hn ↦ hs i fun ha ↦ hn (Finset.mem_filter.mpr ⟨hi, ha⟩))
    (Finset.filter_subset _ _) p
  rw [funext (partialSum_apply (A.indicator Z) n), funext (partialSum_apply Z n)]
  simpa only [Finset.sum_filter, Set.indicator, ite_apply, Pi.zero_apply] using h

/-- Every finite subsum of an independent series is controlled by its limit in probability,
with the quasi-triangle factor. This factor is sharp in general for `p ≠ 0`.
Symmetry is needed only outside the subsum. -/
theorem eLpNorm_finsetSum_le_LpAddConst_mul_of_tendstoInMeasure {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    {s : Finset ℕ} (hs : ∀ i ∉ s, (μ.map (Z i)).IsNegInvariant)
    {S : Ω → E} (hc : TendstoInMeasure μ (partialSum Z) atTop S) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ ENNReal.LpAddConst p * eLpNorm S p μ := by
  refine hi.eLpNorm_le_LpAddConst_mul_of_tendstoInMeasure_indicator hZ
    (A := ↑s) hs hc ((tendstoInMeasure_const _).congr' ?_ .rfl) p
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with n hn
  exact .of_forall fun ω ↦ by
    simp [partialSum_apply, Set.indicator, ite_apply, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hn]

/-- If the partial sums of an independent series converge in measure to `S` after applying
each continuous real linear functional, a finite subsum has moment norm at most
`ENNReal.LpAddConst p` times that of `S` at every exponent, provided the omitted terms
have symmetric laws. -/
theorem eLpNorm_finsetSum_le_LpAddConst_mul_of_tendstoInMeasure_dual {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    {s : Finset ℕ} (hs : ∀ i ∉ s, (μ.map (Z i)).IsNegInvariant)
    {S : Ω → E} (hS : AEStronglyMeasurable S μ)
    (hc : ∀ L : StrongDual ℝ E,
      TendstoInMeasure μ (fun k ω ↦ L (partialSum Z k ω)) atTop (L ∘ S))
    (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, Z i ω) p μ ≤ ENNReal.LpAddConst p * eLpNorm S p μ := by
  let T := fun ω ↦ ∑ i ∈ s, Z i ω
  let Y := fun i ω ↦ if i ∉ s then Z i ω else 0
  have hY : iIndepFun Y μ :=
    hi.comp (fun i z ↦ if i ∉ s then z else 0) fun i ↦ by
      by_cases h : i ∈ s <;> simp [h, measurable_id', measurable_const]
  have hm (i : ℕ) : AEStronglyMeasurable (Y i) μ := by
    by_cases h : i ∈ s
    · simpa [Y, h] using (aestronglyMeasurable_const (b := (0 : E)) (μ := μ))
    · simpa [Y, h] using hZ i
  have hsymm (i : ℕ) : IdentDistrib (fun ω ↦ -Y i ω) (Y i) μ μ := by
    by_cases h : i ∈ s
    · simpa [Y, h] using IdentDistrib.refl (hm i).aemeasurable
    · simpa [Y, h] using
        (TauCeti.symmetricLaw_iff.mp
          (TauCeti.symmetricLaw_real_iff.2 ⟨(hZ i).aemeasurable, hs i h⟩)) (-1) (by simp)
  have heq : ∀ᶠ n in atTop, ∀ ω, partialSum Y n ω = partialSum Z n ω - T ω := by
    filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with n hn ω
    simp only [partialSum_apply, Y, T, ← Finset.sum_filter, Finset.filter_notMem_eq_sdiff,
      Finset.sum_sdiff_eq_sub hn]
  have hT : AEStronglyMeasurable T μ := s.aestronglyMeasurable_fun_sum fun i _ ↦ hZ i
  have ht : TendstoInMeasure μ (partialSum Y) atTop (S - T) := by
    refine hY.tendstoInMeasure_partialSum_of_dual hm hsymm (hS.sub hT) fun L ↦ ?_
    refine ((hc L).sub (tendstoInMeasure_const (L ∘ T))).congr' ?_ ?_
    · filter_upwards [heq] with n hn
      exact .of_forall fun ω ↦ by simp [hn]
    · exact .of_forall fun ω ↦ by simp
  refine hi.eLpNorm_finsetSum_le_LpAddConst_mul_of_tendstoInMeasure hZ hs ?_ p
  refine (ht.add (tendstoInMeasure_const T)).congr' ?_ ?_
  · filter_upwards [heq] with n hn
    exact .of_forall fun ω ↦ by simp [hn]
  · exact .of_forall fun ω ↦ by simp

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
  · refine iSup_le fun s ↦ ?_
    simpa only [ENNReal.LpAddConst_of_one_le hp, one_mul] using
      hi.eLpNorm_finsetSum_le_LpAddConst_mul_of_tendstoInMeasure hZ
        (s := s) (fun i _ ↦ hs i) hc p

end ProbabilityTheory.iIndepFun
