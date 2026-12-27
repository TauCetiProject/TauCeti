/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Integral.OuterIntegral.LIntegral
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.MeasureTheory.Measure.Regular.SetAlgebra
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.JumpSum
import TauCeti.Probability.Martingale.SquareIntegrable.DoleansMeasure
import TauCeti.Probability.Process.Predictable.Basic

/-!
# The weighted Bessel inequality for the jumps of a martingale

Let `M` be a martingale with values in a Hilbert space, indexed by a second countable linear order
with a least element, with right-continuous paths which have left values `M' s ω`. Let `ν` be a
measure on `ι × Ω`, finite on bounded time intervals, which dominates the masses
`E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A`, `A ∈ 𝓕 u`. For every predictable
process `V`,

`E[∑ s, ‖V s‖² ‖M s - M' s‖²] ≤ ∫ ‖V‖² dν`

(`MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le`), and the same holds
for the sum and the integral over a time interval `(⊥, t]`. With `V = 1` this is Bessel's inequality
for the jumps of `M`. If `M` is square integrable and `A` has nondecreasing right-continuous paths
such that `‖M‖² - A` is a martingale, then `ν` can be the Doléans measure of `A` and the right-hand
side is `E[∫ ‖V s‖² dA s]`
(`MeasureTheory.Martingale.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le_stieltjesMeasureOfMono`).
The process `A` can be the predictable quadratic variation of `M`. Hence almost surely
`∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖² < ∞` for every `t` when `E[∫_(⊥, t] ‖V s‖² dA s]` is finite for
every `t`: the predictable integrand `V` may be unbounded.

## Proof

The sum over the jumps runs over uncountably many times and is not assumed to be measurable in `ω`,
so the bounds are first proved for its outer integral `TauCeti.outerLIntegral`
(`MeasureTheory.Martingale.outerLIntegral_tsum_mul_eNorm_sub_sq_le`). For `V = 1_R` with `R`
a predictable rectangle, the inequality is Bessel's inequality for a martingale started at the
left end of `R` and multiplied by an indicator function. The predictable rectangles form a semiring
of sets. A predictable set contained in one of them is covered by countably many disjoint finite
unions of rectangles whose `ν`-masses have a sum close to its own, which gives the inequality for
predictable sets, then for nonnegative predictable functions by monotone convergence.

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. A càdlàg
process has left values by `TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.22 for the case `V = 1`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

namespace TauCeti

/-! ### From a semiring of sets to the measurable functions -/

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : Set ι} {a : ι → Ω → ℝ≥0∞}

/-- The outer integral of `ω ↦ ∑ s ∈ T, f (s, ω) * a s ω` is countably subadditive in the weight
`f`, also when `T` is uncountable. -/
private theorem outerLIntegral_tsum_tsum_mul_le {κ : Type*} [Countable κ]
    (f : κ → ι × Ω → ℝ≥0∞) :
    outerLIntegral P (fun ω ↦ ∑' s : T, (∑' k, f k (s, ω)) * a s ω) ≤
      ∑' k, outerLIntegral P (fun ω ↦ ∑' s : T, f k (s, ω) * a s ω) := by
  simp_rw [← ENNReal.tsum_mul_right]
  exact (outerLIntegral_mono fun ω ↦ tsum_comm.le).trans (outerLIntegral_tsum_le P _)

variable {C : Set (Set (ι × Ω))} [mα : MeasurableSpace (ι × Ω)] {ν : Measure (ι × Ω)}

/-- Domination by `ν` passes to countable disjoint unions. -/
private theorem outerLIntegral_tsum_indicator_iUnion_le {κ : Type*} [Countable κ]
    {Q : κ → Set (ι × Ω)} (hd : Pairwise (Disjoint on Q)) (hQ : ∀ k, MeasurableSet (Q k))
    (h : ∀ k, outerLIntegral P (fun ω ↦ ∑' s : T, (Q k).indicator 1 (s, ω) * a s ω) ≤ ν (Q k)) :
    outerLIntegral P (fun ω ↦ ∑' s : T, (⋃ k, Q k).indicator 1 (s, ω) * a s ω) ≤
      ν (⋃ k, Q k) := by
  rw [measure_iUnion hd hQ]
  refine ((outerLIntegral_mono fun ω ↦ tsum_le_tsum fun s ↦ mul_le_mul_left ?_ _).trans
    (outerLIntegral_tsum_tsum_mul_le fun k ↦ (Q k).indicator 1)).trans (tsum_le_tsum h)
  refine indicator_apply_le' (fun hq ↦ ?_) fun _ ↦ zero_le
  obtain ⟨k, hk⟩ := mem_iUnion.1 hq
  simpa [hk] using le_tsum (fun k ↦ (Q k).indicator (1 : ι × Ω → ℝ≥0∞) (s, ω)) k

/-- Domination by `ν` passes from a semiring of sets to the finite unions of its members. -/
private theorem outerLIntegral_tsum_indicator_le_of_mem_supClosure (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C)
    (h : ∀ R ∈ C, outerLIntegral P (fun ω ↦ ∑' s : T, R.indicator 1 (s, ω) * a s ω) ≤ ν R)
    {Q : Set (ι × Ω)} (hQ : Q ∈ supClosure C) :
    outerLIntegral P (fun ω ↦ ∑' s : T, Q.indicator 1 (s, ω) * a s ω) ≤ ν Q := by
  obtain ⟨I, hI⟩ := hC.mem_supClosure_iff.1 hQ
  have hU : ⋃ R : I.parts, (R : Set (ι × Ω)) = Q :=
    sUnion_eq_iUnion.symm.trans ((Finset.sup_id_set_eq_sUnion _).symm.trans I.sup_parts)
  rw [← hU]
  exact outerLIntegral_tsum_indicator_iUnion_le
    (fun R R' hR ↦ I.disjoint R.property R'.property (Subtype.coe_ne_coe.2 hR))
    (fun R ↦ hgen.ge _ (MeasurableSpace.measurableSet_generateFrom (hI R.property)))
    fun R ↦ h _ (hI R.property)

/-- A measurable subset of a member of finite measure of a generating semiring of sets is dominated
by `ν` if the members of the semiring are. -/
private theorem outerLIntegral_tsum_indicator_le_of_subset (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C)
    (h : ∀ R ∈ C, outerLIntegral P (fun ω ↦ ∑' s : T, R.indicator 1 (s, ω) * a s ω) ≤ ν R)
    {R S : Set (ι × Ω)} (hR : R ∈ C) (hνR : ν R ≠ ∞) (hS : MeasurableSet S) (hSR : S ⊆ R) :
    outerLIntegral P (fun ω ↦ ∑' s : T, S.indicator 1 (s, ω) * a s ω) ≤ ν S := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Q, hQ, hd, hSQ, hle⟩ := hC.exists_subset_iUnion_supClosure_measure_le hgen hR hνR hS hSR
    (ENNReal.coe_ne_zero.2 hε.ne')
  refine ((outerLIntegral_mono fun ω ↦ tsum_le_tsum fun s ↦ mul_le_mul_left ?_ _).trans
    (outerLIntegral_tsum_indicator_iUnion_le hd
      (fun n ↦ hgen.ge _ (measurableSet_generateFrom_of_mem_supClosure (hQ n)))
      fun n ↦ outerLIntegral_tsum_indicator_le_of_mem_supClosure hC hgen h (hQ n))).trans hle
  exact indicator_le_indicator_of_subset hSQ (fun _ ↦ zero_le) _

/-- Domination by `ν` passes from a generating semiring of sets to the measurable sets. -/
private theorem outerLIntegral_tsum_indicator_le (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) (hν : ν.FiniteSpanningSetsIn C)
    (h : ∀ R ∈ C, outerLIntegral P (fun ω ↦ ∑' s : T, R.indicator 1 (s, ω) * a s ω) ≤ ν R)
    {S : Set (ι × Ω)} (hS : MeasurableSet S) :
    outerLIntegral P (fun ω ↦ ∑' s : T, S.indicator 1 (s, ω) * a s ω) ≤ ν S := by
  have hm (n : ℕ) : MeasurableSet (S ∩ disjointed hν.set n) := hS.inter <|
    .disjointed (fun k ↦ hgen.ge _ (MeasurableSpace.measurableSet_generateFrom (hν.set_mem k))) n
  have hU : ⋃ n, S ∩ disjointed hν.set n = S := by
    rw [← inter_iUnion, iUnion_disjointed, hν.spanning, inter_univ]
  rw [← hU]
  exact outerLIntegral_tsum_indicator_iUnion_le (fun m n hmn ↦ (disjoint_disjointed hν.set hmn).mono
    inter_subset_right inter_subset_right) hm fun n ↦
      outerLIntegral_tsum_indicator_le_of_subset hC hgen h (hν.set_mem n) (hν.finite n).ne (hm n)
        (inter_subset_right.trans (disjointed_subset hν.set n))

/-- Domination by `ν` on a generating semiring of sets implies domination for the integrals of the
nonnegative measurable functions. -/
private theorem outerLIntegral_tsum_mul_le_lintegral (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) (hν : ν.FiniteSpanningSetsIn C)
    (h : ∀ R ∈ C, outerLIntegral P (fun ω ↦ ∑' s : T, R.indicator 1 (s, ω) * a s ω) ≤ ν R)
    {f : ι × Ω → ℝ≥0∞} (hf : Measurable f) :
    outerLIntegral P (fun ω ↦ ∑' s : T, f (s, ω) * a s ω) ≤ ∫⁻ q, f q ∂ν := by
  refine hf.ennreal_induction (fun c S hS ↦ ?_) (fun f₁ f₂ _ hf₁ _ h₁ h₂ ↦ ?_)
    fun F _ hFmono h ↦ ?_
  · have hcS (q : ι × Ω) : S.indicator (fun _ ↦ c) q = c * S.indicator 1 q := by
      by_cases hq : q ∈ S <;> simp [hq]
    rw [lintegral_indicator_const hS]
    simp_rw [hcS, mul_assoc, ENNReal.tsum_mul_left]
    rw [outerLIntegral_const_mul]
    gcongr
    exact outerLIntegral_tsum_indicator_le hC hgen hν h hS
  · simp_rw [Pi.add_apply, add_mul, tsum_add]
    rw [lintegral_add_left hf₁]
    exact (outerLIntegral_add_le P _ _).trans (add_le_add h₁ h₂)
  · have hsup (ω : Ω) : ∑' s : T, (⨆ n, F n (s, ω)) * a s ω =
        ⨆ n, ∑' s : T, F n (s, ω) * a s ω := by
      have hmono (s : T) : Monotone fun n ↦ F n (s, ω) * a s ω :=
        fun m n hmn ↦ mul_le_mul_left (hFmono hmn _) _
      simp_rw [ENNReal.iSup_mul, tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone hmono]
      exact iSup_comm
    simp_rw [hsup]
    rw [outerLIntegral_iSup P (f := fun n ω ↦ ∑' s : T, F n (s, ω) * a s ω) fun m n hmn ω ↦
      tsum_le_tsum fun s ↦ mul_le_mul_left (hFmono hmn _) _]
    exact iSup_le fun n ↦ (h n).trans (lintegral_mono fun q ↦ le_iSup (F · q) n)

end TauCeti

namespace MeasureTheory.Martingale

variable {ι Ω H : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H] {M M' : ι → Ω → H}

include 𝕜 in
/-- Bessel's inequality on a predictable rectangle `(u, v] × A`. -/
private theorem outerLIntegral_tsum_indicator_Ioc_prod_le [OrderBot ι] (hM : Martingale M 𝓕 P)
    {u v : ι} (huv : u ≤ v)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioc u v))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc u v, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    {A : Set Ω} (hA : MeasurableSet[𝓕 u] A) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι),
        (Ioc u v ×ˢ A).indicator 1 ((s : ι), ω) * ‖M s ω - M' s ω‖ₑ ^ 2) ≤
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P := by
  -- apply the unweighted inequality to `1_A M`, frozen before the time `u`
  have hmono : Monotone (max u ·) := fun _ _ h ↦ max_le_max_left u h
  let N : ι → Ω → H := fun s ↦ A.indicator (M (max u s))
  have hN : Martingale N (𝓕.comp hmono) P := (hM.comp hmono).indicator fun s ↦ by
    rw [Filtration.comp_apply]
    exact 𝓕.mono (le_max_left u s) A hA
  have hNcont : ∀ᵐ ω ∂P, IsRightContinuousOn (N · ω) (Ioc u v) := by
    filter_upwards [hcont] with ω h s hs
    by_cases hω : ω ∈ A
    · refine (h s hs).congr (fun x hx ↦ ?_) ?_
      · simp [N, hω, max_eq_right hx.1.1.le]
      · simp [N, hω, max_eq_right hs.1.le]
    · simpa [N, hω] using continuousWithinAt_const
  have hN' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc u v,
      Tendsto (fun x : Iio s ↦ N x ω) atTop (𝓝 (A.indicator (M' s) ω)) := by
    filter_upwards [hM'] with ω h s hs
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      refine (h s hs).congr' ?_
      filter_upwards [eventually_ge_atTop (⟨u, hs.1⟩ : Iio s)] with x hx
      simp [N, hω, max_eq_right (show u ≤ x from hx)]
    · simpa [N, hω] using tendsto_const_nhds
  refine (outerLIntegral_mono fun ω ↦ le_of_eq ?_).trans
    ((hN.outerLIntegral_tsum_eNorm_sub_sq_le 𝕜 hNcont hN').trans_eq ?_)
  · rw [tsum_subtype (Ioi ⊥) fun s ↦ (Ioc u v ×ˢ A).indicator (1 : ι × Ω → ℝ≥0∞) (s, ω) *
        ‖M s ω - M' s ω‖ₑ ^ 2,
      tsum_subtype (Ioc u v) fun s ↦ ‖N s ω - A.indicator (M' s) ω‖ₑ ^ 2]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioc u v
    · by_cases h : ω ∈ A <;> simp [N, h, hs, bot_le.trans_lt hs.1, max_eq_right hs.1.le]
    · by_cases hs' : s ∈ Ioi ⊥ <;> simp [hs, hs']
  · rw [← lintegral_indicator (𝓕.le u A hA)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : ω ∈ A <;> simp [N, h, max_eq_right huv]

variable [OrderBot ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {ν : Measure (ι × Ω)}

include 𝕜 in
/-- **The weighted Bessel inequality**, for nonnegative predictable functions. Let `M` be a
Hilbert-valued martingale whose paths are almost surely right-continuous after the initial time with
left values `M' s ω`, and let `ν` be finite on bounded time intervals and dominate the masses
`E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A`. For every predictable `f`, the
outer integral of the sum `∑ s, f (s, ω) ‖M s ω - M' s ω‖²`, which need not be measurable, is at
most `∫ f dν`. -/
theorem outerLIntegral_tsum_mul_eNorm_sub_sq_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι), f (s, ω) * ‖M s ω - M' s ω‖ₑ ^ 2) ≤
      ∫⁻ q, f q ∂ν := by
  -- `ν` may charge the initial time, where there is no jump: remove this part of it
  let ρ : Measure[𝓕.predictable] (ι × Ω) :=
    (ν.restrict (Ioi ⊥ ×ˢ univ)).trim 𝓕.predictable_le_prod
  have hρ {R : Set (ι × Ω)} (hR : R ∈ 𝓕.elementarySets) :
      ρ R = ν (R ∩ Ioi ⊥ ×ˢ univ) := by
    have hR' := 𝓕.measurableSet_predictable_of_mem_elementarySets hR
    rw [trim_measurableSet_eq _ hR', Measure.restrict_apply (𝓕.predictable_le_prod _ hR')]
  have hsub (u v : ι) : Ioc u v ⊆ Ioi ⊥ := fun s hs ↦ bot_le.trans_lt hs.1
  have hρ_fin : ∀ R ∈ 𝓕.elementarySets, ρ R ≠ ∞ := by
    intro R hR
    rw [hρ hR]
    rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, -, rfl⟩ | ⟨u, v, A, -, rfl⟩
    · simp [prod_inter_prod]
    · exact measure_ne_top_of_subset (inter_subset_left.trans
        (prod_mono (Ioc_subset_Ioc_left bot_le) (subset_univ A))) (hν_fin v)
  have hspan : ρ.FiniteSpanningSetsIn 𝓕.elementarySets :=
    let t := 𝓕.isCountablySpanning_elementarySets
    { set := t.choose
      set_mem := t.choose_spec.1
      finite := fun n ↦ (hρ_fin _ (t.choose_spec.1 n)).lt_top
      spanning := t.choose_spec.2 }
  have hrect : ∀ R ∈ 𝓕.elementarySets, outerLIntegral P (fun ω ↦ ∑' s : Ioi (⊥ : ι),
      R.indicator 1 ((s : ι), ω) * ‖M s ω - M' s ω‖ₑ ^ 2) ≤ ρ R := by
    intro R hR
    rw [hρ hR]
    rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, -, rfl⟩ | ⟨u, v, A, hA, rfl⟩
    · have h0 (s : Ioi (⊥ : ι)) (ω : Ω) :
          ({⊥} ×ˢ A).indicator (1 : ι × Ω → ℝ≥0∞) ((s : ι), ω) = 0 := by
        simp [(mem_Ioi.1 s.property).ne']
      simp [h0]
    rcases lt_or_ge v u with hvu | huv
    · simp [Ioc_eq_empty hvu.not_gt]
    rw [inter_eq_left.2 (prod_mono (hsub u v) (subset_univ A))]
    exact (hM.outerLIntegral_tsum_indicator_Ioc_prod_le 𝕜 huv
      (hcont.mono fun ω h ↦ h.mono (hsub u v)) (hM'.mono fun ω h s hs ↦ h s (hsub u v hs))
      hA).trans (hν u v huv A hA)
  refine (outerLIntegral_tsum_mul_le_lintegral (P := P) (T := Ioi ⊥)
    (a := fun s ω ↦ ‖M s ω - M' s ω‖ₑ ^ 2) (mα := 𝓕.predictable)
    𝓕.isSetSemiring_elementarySets 𝓕.predictable_eq_generateFrom_elementarySets hspan hrect
    hf).trans ?_
  rw [lintegral_trim _ hf]
  exact setLIntegral_le_lintegral _ _

variable {E : Type*} [NormedAddCommGroup E] {V : ι → Ω → E}

include 𝕜 in
/-- **The weighted Bessel inequality for the jumps of a martingale**, over all times. Let `M` be a
Hilbert-valued martingale whose paths are almost surely right-continuous after the initial time with
left values `M' s ω`, and let `ν` be finite on bounded time intervals and dominate the masses
`E[1_A ‖M v - M u‖²]` on the predictable rectangles `(u, v] × A`. For every predictable `V`,
`E[∑ s, ‖V s‖² ‖M s - M' s‖²] ≤ ∫ ‖V‖² dν`. -/
theorem lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν :=
  (lintegral_le_outerLIntegral P _).trans
    (hM.outerLIntegral_tsum_mul_eNorm_sub_sq_le 𝕜 hν hν_fin hcont hM'
      (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2))

include 𝕜 in
/-- **The weighted squared jumps of a martingale are summable**, over all times. Under the
hypotheses of `MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le` on `M` and
`ν`, if a predictable process `V` has `∫ ‖V‖² dν < ∞`, then almost surely the sum over all times of
the squared jumps of `M`, weighted by `‖V‖²`, is finite. -/
theorem ae_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_lt_top (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V)
    (hV_fin : ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  obtain ⟨g, hgm, hle, hg⟩ := outerLIntegral_lt_top_iff.1
    ((hM.outerLIntegral_tsum_mul_eNorm_sub_sq_le 𝕜 hν hν_fin hcont hM'
      (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2)).trans_lt hV_fin.lt_top)
  exact (ae_lt_top hgm hg.ne).mono fun ω h ↦ (hle ω).trans_lt h

include 𝕜 in
/-- The bound for the outer integral of the sum over `(⊥, t]`. -/
private theorem outerLIntegral_tsum_Ioc_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    outerLIntegral P (fun ω ↦ ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2) ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  refine (outerLIntegral_mono fun ω ↦ le_of_eq ?_).trans
    ((hM.outerLIntegral_tsum_mul_eNorm_sub_sq_le 𝕜 hν hν_fin hcont hM'
      ((hV.stronglyMeasurable_uncurry.eNorm.pow_const 2).indicator
        (measurableSet_predictable_Ioc_prod ⊥ t .univ))).trans_eq
      (lintegral_indicator (measurableSet_Ioc.prod .univ) _))
  rw [tsum_subtype (Ioc ⊥ t) fun s ↦ ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2,
    tsum_subtype (Ioi ⊥) fun s ↦ (Ioc ⊥ t ×ˢ univ).indicator (fun q ↦ ‖uncurry V q‖ₑ ^ 2) (s, ω) *
      ‖M s ω - M' s ω‖ₑ ^ 2]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ Ioc ⊥ t
  · simp [hs, show ⊥ < s from hs.1]
  · by_cases hs' : s ∈ Ioi ⊥ <;> simp [hs, hs']

include 𝕜 in
/-- **The weighted Bessel inequality for the jumps of a martingale**, over `(⊥, t]`: under the
hypotheses of `MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le`, which is
the inequality over all times, for every predictable `V`,
`E[∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²] ≤ ∫_{(⊥, t] × Ω} ‖V‖² dν`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ ω, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν :=
  (lintegral_le_outerLIntegral P _).trans
    (hM.outerLIntegral_tsum_Ioc_le 𝕜 hν hν_fin hcont hM' hV t)

include 𝕜 in
/-- **The weighted squared jumps of a martingale are summable.** Under the hypotheses of
`MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le` on `M` and `ν`, if the
integral for `ν` of `‖V‖²` over `(⊥, t] × Ω` is finite for every `t`, with `V` predictable, then
almost surely, for every `t`, the sum over `(⊥, t]` of the squared jumps of `M`, weighted by
`‖V‖²`, is finite. -/
theorem ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V)
    (hV_fin : ∀ t, ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h (n : ℕ) : ∀ᵐ ω ∂P,
      ∑' s : Ioc ⊥ (u n), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
    obtain ⟨g, hgm, hle, hg⟩ := outerLIntegral_lt_top_iff.1
      ((hM.outerLIntegral_tsum_Ioc_le 𝕜 hν hν_fin hcont hM' hV (u n)).trans_lt
        (hV_fin (u n)).lt_top)
    exact (ae_lt_top hgm hg.ne).mono fun ω h ↦ (hle ω).trans_lt h
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨n, hn⟩ := (hu.eventually_ge_atTop t).exists
  exact (tsum_mono_subtype (fun s ↦ ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2)
    (Ioc_subset_Ioc_right hn)).trans_lt (hω n)

/-! ### The Doléans measure of a compensator -/

section Doleans

variable {ι Ω E F : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M M' : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- **The weighted Bessel inequality for the jumps of a martingale**, for a compensator. Let `M` be
a Hilbert-valued martingale with square-integrable values, whose paths are almost surely
right-continuous after the initial time with left values `M' s ω`, and let `A` have nondecreasing
right-continuous paths and be such that `‖M‖² - A` is a martingale, for example the predictable
quadratic variation of `M`. For every predictable `V`,
`E[∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²] ≤ E[∫_{(⊥, t]} ‖V s‖² dA s]`. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le_stieltjesMeasureOfMono (hM : Martingale M 𝓕 P)
    (hM₂ : ∀ t, MemLp (M t) 2 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ ω, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  refine le_of_le_of_eq ?_ ((hM.setLIntegral_doleansMeasureOfMono hMA hA_mono hA_rc
    measurableSet_Ioc .univ ((hV.stronglyMeasurable_uncurry.mono
      𝓕.predictable_le_prod).eNorm.pow_const 2)).trans (setLIntegral_univ _))
  exact hM.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le ℝ
    (fun u v huv S hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (fun s ↦ hM.doleansMeasureOfMono_Ioc_prod_univ_ne_top hMA hA_mono hA_rc (hM₂ s)) hcont hM' hV t

/-- **The weighted squared jumps of a martingale are summable**, for a compensator: under the
hypotheses of
`MeasureTheory.Martingale.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le_stieltjesMeasureOfMono`, if
`E[∫_{(⊥, t]} ‖V s‖² dA s]` is finite for every `t`, then almost surely
`∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²` is finite for every `t`. -/
theorem ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top_of_stieltjesMeasureOfMono
    (hM : Martingale M 𝓕 P) (hM₂ : ∀ t, MemLp (M t) 2 P)
    (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (hV_fin : ∀ t,
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ := by
  refine hM.ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top ℝ
    (fun _ v huv _ hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (fun s ↦ hM.doleansMeasureOfMono_Ioc_prod_univ_ne_top hMA hA_mono hA_rc (hM₂ s)) hcont hM' hV
    fun t ↦ ne_of_eq_of_ne ?_ (hV_fin t)
  exact (hM.setLIntegral_doleansMeasureOfMono hMA hA_mono hA_rc measurableSet_Ioc .univ
    ((hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm.pow_const 2)).trans
      (setLIntegral_univ _)

end Doleans

end MeasureTheory.Martingale
