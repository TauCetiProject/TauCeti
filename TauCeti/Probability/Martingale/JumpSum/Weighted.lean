/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.Stieltjes.Doleans
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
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
so all bounds are stated for almost everywhere measurable functions above it. For `V = 1_R` with `R`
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

/-! ### Upper integrals of sums over uncountably many times -/

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : Set ι} {a : ι → Ω → ℝ≥0∞}

/-- The function `ω ↦ ∑ s ∈ T, f (s, ω) * a s ω` has an almost everywhere measurable upper bound
with integral at most `C`. The sum itself need not be measurable. -/
private def HasUpperIntegralLE (P : Measure Ω) (T : Set ι) (a : ι → Ω → ℝ≥0∞) (f : ι × Ω → ℝ≥0∞)
    (C : ℝ≥0∞) : Prop :=
  ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧ (∀ᵐ ω ∂P, ∑' s : T, f (s, ω) * a s ω ≤ g ω) ∧
    ∫⁻ ω, g ω ∂P ≤ C

namespace HasUpperIntegralLE

/-- A smaller function has the same bounds. -/
private theorem mono {f f' : ι × Ω → ℝ≥0∞} {C : ℝ≥0∞} (h : HasUpperIntegralLE P T a f' C)
    (hf : f ≤ f') : HasUpperIntegralLE P T a f C := by
  obtain ⟨g, hgm, hle, hg⟩ := h
  refine ⟨g, hgm, hle.mono fun ω hω ↦ le_trans (tsum_le_tsum fun s ↦ ?_) hω, hg⟩
  exact mul_le_mul_left (hf _) _

/-- The bound for a multiple of `f`. -/
private theorem const_mul {f : ι × Ω → ℝ≥0∞} {C : ℝ≥0∞} (h : HasUpperIntegralLE P T a f C)
    (c : ℝ≥0∞) : HasUpperIntegralLE P T a (fun q ↦ c * f q) (c * C) := by
  obtain ⟨g, hgm, hle, hg⟩ := h
  refine ⟨fun ω ↦ c * g ω, hgm.const_mul c, hle.mono fun ω hω ↦ ?_, ?_⟩
  · simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    gcongr
  · rw [lintegral_const_mul'' c hgm]
    gcongr

/-- Upper integrals are countably subadditive. -/
private theorem tsum {κ : Type*} [Countable κ] {f : κ → ι × Ω → ℝ≥0∞} {C : κ → ℝ≥0∞}
    (h : ∀ k, HasUpperIntegralLE P T a (f k) (C k)) :
    HasUpperIntegralLE P T a (fun q ↦ ∑' k, f k q) (∑' k, C k) := by
  choose g hgm hle hg using h
  refine ⟨fun ω ↦ ∑' k, g k ω, .tsum hgm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hle] with ω hω
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    exact tsum_le_tsum hω
  · rw [lintegral_tsum hgm]
    exact tsum_le_tsum hg

/-- The set of bounds `C` is closed. -/
private theorem of_forall_add {f : ι × Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ ε ≠ 0, HasUpperIntegralLE P T a f (C + ε)) : HasUpperIntegralLE P T a f C := by
  choose g hgm hle hg using fun n : ℕ ↦ h (n + 1 : ℝ≥0∞)⁻¹ (by simp)
  refine ⟨fun ω ↦ ⨅ n, g n ω, .iInf hgm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hle] with ω hω
    exact le_iInf hω
  · have hlim : Tendsto (fun n : ℕ ↦ C + (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 C) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero)
    exact ge_of_tendsto' hlim fun n ↦ (lintegral_mono fun ω ↦ iInf_le _ n).trans (hg n)

/-- Monotone convergence for upper integrals. -/
private theorem iSup {f : ℕ → ι × Ω → ℝ≥0∞} {C : ℝ≥0∞} (hf : Monotone f)
    (h : ∀ n, HasUpperIntegralLE P T a (f n) C) :
    HasUpperIntegralLE P T a (fun q ↦ ⨆ n, f n q) C := by
  choose g hgm hle hg using h
  refine ⟨_, .liminf hgm, ?_, (lintegral_liminf_le' hgm).trans
    ((liminf_le_liminf (.of_forall hg)).trans (liminf_const C).le)⟩
  filter_upwards [ae_all_iff.2 hle] with ω hω
  simp_rw [ENNReal.iSup_mul]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun A ↦ ?_
  rw [ENNReal.finsetSum_iSup_of_monotone (f := fun (s : T) n ↦ f n (s, ω) * a s ω)
    fun s _ _ h ↦ mul_le_mul_left (hf h _) _]
  refine iSup_le fun n ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  refine le_trans (Finset.sum_le_sum fun s _ ↦ ?_)
    ((sum_le_tsum (f := fun s : T ↦ f m (s, ω) * a s ω) A).trans (hω m))
  exact mul_le_mul_left (hf hm _) _

/-! ### From a semiring of sets to the measurable functions -/

variable {C : Set (Set (ι × Ω))} [mα : MeasurableSpace (ι × Ω)] {ν : Measure (ι × Ω)}

/-- Domination by `ν` passes to countable disjoint unions. -/
private theorem iUnion_indicator {κ : Type*} [Countable κ] {Q : κ → Set (ι × Ω)}
    (hd : Pairwise (Disjoint on Q)) (hQ : ∀ k, MeasurableSet (Q k))
    (h : ∀ k, HasUpperIntegralLE P T a ((Q k).indicator 1) (ν (Q k))) :
    HasUpperIntegralLE P T a ((⋃ k, Q k).indicator 1) (ν (⋃ k, Q k)) := by
  rw [measure_iUnion hd hQ]
  refine (HasUpperIntegralLE.tsum h).mono fun q ↦
    indicator_apply_le' (fun hq ↦ ?_) fun _ ↦ zero_le
  obtain ⟨k, hk⟩ := mem_iUnion.1 hq
  simpa [hk] using le_tsum (fun k ↦ (Q k).indicator (1 : ι × Ω → ℝ≥0∞) q) k

/-- Domination by `ν` passes from a semiring of sets to the finite unions of its members. -/
private theorem indicator_of_mem_supClosure (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C)
    (h : ∀ R ∈ C, HasUpperIntegralLE P T a (R.indicator 1) (ν R)) {Q : Set (ι × Ω)}
    (hQ : Q ∈ supClosure C) : HasUpperIntegralLE P T a (Q.indicator 1) (ν Q) := by
  obtain ⟨I, hI⟩ := hC.mem_supClosure_iff.1 hQ
  have hU : ⋃ R : I.parts, (R : Set (ι × Ω)) = Q :=
    sUnion_eq_iUnion.symm.trans ((Finset.sup_id_set_eq_sUnion _).symm.trans I.sup_parts)
  rw [← hU]
  exact iUnion_indicator (fun R R' hR ↦ I.disjoint R.property R'.property (Subtype.coe_ne_coe.2 hR))
    (fun R ↦ hgen.ge _ (MeasurableSpace.measurableSet_generateFrom (hI R.property)))
    fun R ↦ h _ (hI R.property)

/-- A measurable subset `S` of a member `R` of finite measure of a generating semiring of sets is
covered by countably many disjoint finite unions of members of the semiring, with total measure
close to that of `S`. -/
private theorem exists_cover_supClosure (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) {R S : Set (ι × Ω)} (hR : R ∈ C) (hνR : ν R ≠ ∞)
    (hS : MeasurableSet S) (hSR : S ⊆ R) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Q : ℕ → Set (ι × Ω), (∀ n, Q n ∈ supClosure C) ∧ Pairwise (Disjoint on Q) ∧
      S ⊆ ⋃ n, Q n ∧ ν (⋃ n, Q n) ≤ ν S + ε := by
  have hring := hC.isSetRing_supClosure
  have halg : IsSetAlgebra (generateSetAlgebra C) := isSetAlgebra_generateSetAlgebra
  have hgen' := hgen.trans generateFrom_generateSetAlgebra_eq.symm
  -- the trace on `R` of the generated algebra is in the generated ring
  have htrace : ∀ A ∈ generateSetAlgebra C, R ∩ A ∈ supClosure C := by
    intro A hA
    induction hA using generateSetAlgebra_induction with
    | base A hA => exact subset_supClosure (hC.inter_mem R hR A hA)
    | empty => simpa using hring.empty_mem
    | compl A _ hA =>
      rw [← sdiff_eq, ← sdiff_self_inter]
      exact hring.sdiff_mem (subset_supClosure hR) hA
    | union A A' _ _ hA hA' => simpa [inter_union_distrib_left] using hring.union_mem hA hA'
  have : IsFiniteMeasure (ν.restrict R) := ⟨by simpa using hνR.lt_top⟩
  -- fill the complement of `S` by a countable intersection of sets `t n` of the algebra
  obtain ⟨K, hKS, hK, hlt⟩ := (halg.innerRegularWRT_countableInfClosure hgen'
    (ν.restrict R)).exists_subset_lt_add (subset_countableInfClosure halg.empty_mem) hS.compl
      (measure_ne_top _ _) hε
  obtain ⟨t, ht, rfl⟩ := mem_countableInfClosure_iff_iInf.1 hK
  have hU : ⋃ n, disjointed (fun n ↦ R ∩ (t n)ᶜ) n = R \ ⋂ n, t n := by
    rw [iUnion_disjointed, ← inter_iUnion, ← compl_iInter, sdiff_eq]
  refine ⟨_, hring.disjointed_mem fun n ↦ htrace _ (halg.compl_mem (ht n)), disjoint_disjointed _,
    hU ▸ fun x hx ↦ ⟨hSR hx, fun hxK ↦ hKS hxK hx⟩, hU ▸ ?_⟩
  have hKm : MeasurableSet (⋂ n, t n) :=
    .iInter fun n ↦ hgen'.ge _ (MeasurableSpace.measurableSet_generateFrom (ht n))
  rw [iInf_eq_iInter, Measure.restrict_apply hS.compl, Measure.restrict_apply hKm, inter_comm,
    ← sdiff_eq, inter_comm] at hlt
  refine (ENNReal.add_le_add_iff_left (a := ν (R ∩ ⋂ n, t n))
    (measure_ne_top_of_subset inter_subset_left hνR)).1 ?_
  calc ν (R ∩ ⋂ n, t n) + ν (R \ ⋂ n, t n) = ν (R ∩ S) + ν (R \ S) := by
        rw [measure_inter_add_sdiff R hKm, measure_inter_add_sdiff R hS]
    _ ≤ ν S + (ν (R ∩ ⋂ n, t n) + ε) := by
        gcongr
        exact inter_subset_right
    _ = ν (R ∩ ⋂ n, t n) + (ν S + ε) := add_left_comm _ _ _

/-- A measurable subset of a member of finite measure of a generating semiring of sets is dominated
by `ν` if the members of the semiring are. -/
private theorem indicator_of_subset (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C)
    (h : ∀ R ∈ C, HasUpperIntegralLE P T a (R.indicator 1) (ν R)) {R S : Set (ι × Ω)} (hR : R ∈ C)
    (hνR : ν R ≠ ∞) (hS : MeasurableSet S) (hSR : S ⊆ R) :
    HasUpperIntegralLE P T a (S.indicator 1) (ν S) := by
  refine of_forall_add fun ε hε ↦ ?_
  obtain ⟨Q, hQ, hd, hSQ, hle⟩ := exists_cover_supClosure hC hgen hR hνR hS hSR hε
  obtain ⟨g, hgm, hg, hgC⟩ := (iUnion_indicator hd
    (fun n ↦ hgen.ge _ (measurableSet_generateFrom_of_mem_supClosure (hQ n)))
    fun n ↦ indicator_of_mem_supClosure hC hgen h (hQ n)).mono (f := S.indicator 1)
      (indicator_le_indicator_of_subset hSQ fun _ ↦ zero_le)
  exact ⟨g, hgm, hg, hgC.trans hle⟩

/-- Domination by `ν` passes from a generating semiring of sets to the measurable sets. -/
private theorem indicator_of_measurableSet (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) (hν : ν.FiniteSpanningSetsIn C)
    (h : ∀ R ∈ C, HasUpperIntegralLE P T a (R.indicator 1) (ν R)) {S : Set (ι × Ω)}
    (hS : MeasurableSet S) : HasUpperIntegralLE P T a (S.indicator 1) (ν S) := by
  have hm (n : ℕ) : MeasurableSet (S ∩ disjointed hν.set n) := hS.inter <|
    .disjointed (fun k ↦ hgen.ge _ (MeasurableSpace.measurableSet_generateFrom (hν.set_mem k))) n
  have hU : ⋃ n, S ∩ disjointed hν.set n = S := by
    rw [← inter_iUnion, iUnion_disjointed, hν.spanning, inter_univ]
  rw [← hU]
  exact iUnion_indicator (fun m n hmn ↦ (disjoint_disjointed hν.set hmn).mono inter_subset_right
    inter_subset_right) hm fun n ↦ indicator_of_subset hC hgen h (hν.set_mem n) (hν.finite n).ne
      (hm n) (inter_subset_right.trans (disjointed_subset hν.set n))

/-- Domination by `ν` on a generating semiring of sets implies domination for the integrals of the
nonnegative measurable functions. -/
private theorem of_measurable (hC : IsSetSemiring C)
    (hgen : mα = MeasurableSpace.generateFrom C) (hν : ν.FiniteSpanningSetsIn C)
    (h : ∀ R ∈ C, HasUpperIntegralLE P T a (R.indicator 1) (ν R)) {f : ι × Ω → ℝ≥0∞}
    (hf : Measurable f) : HasUpperIntegralLE P T a f (∫⁻ q, f q ∂ν) := by
  refine hf.ennreal_induction (fun c S hS ↦ ?_) (fun f₁ f₂ _ hf₁ _ h₁ h₂ ↦ ?_)
    fun F _ hFmono h ↦ ?_
  · have := (indicator_of_measurableSet hC hgen hν h hS).const_mul c
    rw [lintegral_indicator_const hS]
    refine this.mono fun q ↦ ?_
    by_cases hq : q ∈ S <;> simp [hq]
  · have := HasUpperIntegralLE.tsum (P := P) (T := T) (a := a)
      (f := fun b : Bool ↦ if b then f₁ else f₂)
      (C := fun b ↦ if b then ∫⁻ q, f₁ q ∂ν else ∫⁻ q, f₂ q ∂ν) (by
        rintro (_ | _) <;> simp [h₁, h₂])
    simpa [tsum_fintype, lintegral_add_left hf₁, Pi.add_def] using this
  · exact HasUpperIntegralLE.iSup hFmono fun n ↦
      (h n).imp fun g hg ↦ ⟨hg.1, hg.2.1, hg.2.2.trans (lintegral_mono fun q ↦ le_iSup (F · q) n)⟩

end HasUpperIntegralLE

end TauCeti

namespace MeasureTheory.Martingale

variable {ι Ω H : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H] {M M' : ι → Ω → H}

include 𝕜 in
/-- Bessel's inequality on a predictable rectangle `(u, v] × A`. -/
private theorem hasUpperIntegralLE_Ioc_prod [OrderBot ι] (hM : Martingale M 𝓕 P) {u v : ι}
    (huv : u ≤ v)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioc u v))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioc u v, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    {A : Set Ω} (hA : MeasurableSet[𝓕 u] A) :
    HasUpperIntegralLE P (Ioi ⊥) (fun s ω ↦ ‖M s ω - M' s ω‖ₑ ^ 2) ((Ioc u v ×ˢ A).indicator 1)
      (∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P) := by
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
  obtain ⟨g, hgm, hle, hg⟩ := hN.exists_aemeasurable_tsum_eNorm_sub_sq_le 𝕜 hNcont hN'
  refine ⟨g, hgm, hle.mono fun ω hω ↦ le_of_eq_of_le ?_ hω, hg.trans_eq ?_⟩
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
left values `M' s ω`, and let `ν` dominate the masses `E[1_A ‖M v - M u‖²]` on the predictable
rectangles `(u, v] × A`. For every predictable `f`, the sum `∑ s, f (s, ω) ‖M s ω - M' s ω‖²`, which
need not be measurable, has an almost everywhere measurable upper bound whose integral is at most
`∫ f dν`. -/
theorem exists_aemeasurable_tsum_mul_eNorm_sub_sq_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    {f : ι × Ω → ℝ≥0∞} (hf : Measurable[𝓕.predictable] f) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧
      (∀ᵐ ω ∂P, ∑' s : Ioi (⊥ : ι), f (s, ω) * ‖M s ω - M' s ω‖ₑ ^ 2 ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ∫⁻ q, f q ∂ν := by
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
  have hrect : ∀ R ∈ 𝓕.elementarySets, HasUpperIntegralLE P (Ioi ⊥)
      (fun s ω ↦ ‖M s ω - M' s ω‖ₑ ^ 2) (R.indicator 1) (ρ R) := by
    intro R hR
    rw [hρ hR]
    rcases 𝓕.mem_elementarySets_iff.1 hR with ⟨A, -, rfl⟩ | ⟨u, v, A, hA, rfl⟩
    · refine ⟨0, aemeasurable_const, .of_forall fun ω ↦ (tsum_eq_zero_iff.2 fun s ↦ ?_).le, by simp⟩
      simp [(mem_Ioi.1 s.property).ne']
    rcases lt_or_ge v u with hvu | huv
    · exact ⟨0, aemeasurable_const, by simp [Ioc_eq_empty hvu.not_gt], by simp⟩
    rw [inter_eq_left.2 (prod_mono (hsub u v) (subset_univ A))]
    obtain ⟨g, hgm, hle, hg⟩ := hM.hasUpperIntegralLE_Ioc_prod 𝕜 huv
      (hcont.mono fun ω h ↦ h.mono (hsub u v)) (hM'.mono fun ω h s hs ↦ h s (hsub u v hs)) hA
    exact ⟨g, hgm, hle, hg.trans (hν u v huv A hA)⟩
  obtain ⟨g, hgm, hle, hg⟩ := HasUpperIntegralLE.of_measurable (mα := 𝓕.predictable)
    𝓕.isSetSemiring_elementarySets 𝓕.predictable_eq_generateFrom_elementarySets hspan hrect hf
  refine ⟨g, hgm, hle, hg.trans ?_⟩
  rw [lintegral_trim _ hf]
  exact setLIntegral_le_lintegral _ _

variable {E : Type*} [NormedAddCommGroup E] {V : ι → Ω → E}

include 𝕜 in
/-- **The weighted Bessel inequality for the jumps of a martingale**, over all times. Let `M` be a
Hilbert-valued martingale whose paths are almost surely right-continuous after the initial time with
left values `M' s ω`, and let `ν` dominate the masses `E[1_A ‖M v - M u‖²]` on the predictable
rectangles `(u, v] × A`. For every predictable `V`,
`E[∑ s, ‖V s‖² ‖M s - M' s‖²] ≤ ∫ ‖V‖² dν`. -/
theorem lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) :
    ∫⁻ ω, ∑' s : Ioi (⊥ : ι), ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  obtain ⟨g, -, hle, hg⟩ := hM.exists_aemeasurable_tsum_mul_eNorm_sub_sq_le 𝕜 hν hν_fin hcont hM'
    (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2)
  exact (lintegral_mono_ae hle).trans hg

include 𝕜 in
/-- If a predictable process `V` has `∫ ‖V‖² dν < ∞`, then almost surely the sum over all times of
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
  obtain ⟨g, hgm, hle, hg⟩ := hM.exists_aemeasurable_tsum_mul_eNorm_sub_sq_le 𝕜 hν hν_fin hcont hM'
    (hV.stronglyMeasurable_uncurry.eNorm.pow_const 2)
  filter_upwards [hle, ae_lt_top' hgm (hg.trans_lt hV_fin.lt_top).ne] with ω h h'
  exact h.trans_lt h'

include 𝕜 in
/-- The upper bound for the sum over `(⊥, t]`. -/
private theorem exists_aemeasurable_tsum_Ioc_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧
      (∀ᵐ ω ∂P, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  obtain ⟨g, hgm, hle, hg⟩ := hM.exists_aemeasurable_tsum_mul_eNorm_sub_sq_le 𝕜 hν hν_fin hcont hM'
    ((hV.stronglyMeasurable_uncurry.eNorm.pow_const 2).indicator
      (measurableSet_predictable_Ioc_prod ⊥ t .univ))
  refine ⟨g, hgm, hle.mono fun ω hω ↦ le_of_eq_of_le ?_ hω,
    hg.trans_eq (lintegral_indicator (measurableSet_Ioc.prod .univ) _)⟩
  rw [tsum_subtype (Ioc ⊥ t) fun s ↦ ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2,
    tsum_subtype (Ioi ⊥) fun s ↦ (Ioc ⊥ t ×ˢ univ).indicator (fun q ↦ ‖uncurry V q‖ₑ ^ 2) (s, ω) *
      ‖M s ω - M' s ω‖ₑ ^ 2]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ Ioc ⊥ t
  · simp [hs, show ⊥ < s from hs.1]
  · by_cases hs' : s ∈ Ioi ⊥ <;> simp [hs, hs']

include 𝕜 in
/-- **The weighted Bessel inequality for the jumps of a martingale**, over `(⊥, t]`: for every
predictable `V`, `E[∑ s ∈ (⊥, t], ‖V s‖² ‖M s - M' s‖²] ≤ ∫_{(⊥, t] × Ω} ‖V‖² dν`. See
`MeasureTheory.Martingale.lintegral_tsum_Ioi_eNorm_sq_mul_eNorm_sub_sq_le` for the sum over all
times. -/
theorem lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le (hM : Martingale M 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖M v ω - M u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))
    (hν_fin : ∀ t, ν (Ioc ⊥ t ×ˢ univ) ≠ ∞)
    (hcont : ∀ᵐ ω ∂P, IsRightContinuousOn (M · ω) (Ioi ⊥))
    (hM' : ∀ᵐ ω ∂P, ∀ s ∈ Ioi ⊥, Tendsto (fun x : Iio s ↦ M x ω) atTop (𝓝 (M' s ω)))
    (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ ω, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂ν := by
  obtain ⟨g, -, hle, hg⟩ := hM.exists_aemeasurable_tsum_Ioc_le 𝕜 hν hν_fin hcont hM' hV t
  exact (lintegral_mono_ae hle).trans hg

include 𝕜 in
/-- **The weighted squared jumps of a martingale are summable.** If the integral of `‖V‖²` over
`(⊥, t] × Ω` for `ν` is finite for every `t`, then almost surely, for every `t`, the sum over
`(⊥, t]` of the squared jumps of `M`, weighted by `‖V‖²`, is finite. -/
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
    obtain ⟨g, hgm, hle, hg⟩ :=
      hM.exists_aemeasurable_tsum_Ioc_le 𝕜 hν hν_fin hcont hM' hV (u n)
    filter_upwards [hle, ae_lt_top' hgm (hg.trans_lt (hV_fin (u n)).lt_top).ne] with ω h h'
    exact h.trans_lt h'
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

/-- The Doléans measure of `A` is finite on bounded time intervals. -/
private theorem doleansMeasureOfMono_Ioc_prod_univ_ne_top (hM : Martingale M 𝓕 P)
    (hM₂ : ∀ t, MemLp (M t) 2 P) (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (t : ι) :
    P.doleansMeasureOfMono A (Ioc ⊥ t ×ˢ univ) ≠ ∞ := by
  rw [hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc bot_le (hM₂ t) .univ,
    setLIntegral_univ]
  have h := (hM₂ t).sub (hM₂ ⊥)
  exact (h.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 h).ne

omit [CompleteSpace F] in
/-- The integral for the Doléans measure of `A` over `(⊥, t] × Ω` is an iterated integral. -/
private theorem setLIntegral_doleansMeasureOfMono_eq (hM : Martingale M 𝓕 P)
    (hMA : Martingale (fun t ω ↦ ‖M t ω‖ ^ 2 - A t ω) 𝓕 P) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hV : IsStronglyPredictable 𝓕 V) (t : ι) :
    ∫⁻ q in Ioc ⊥ t ×ˢ univ, ‖V q.1 q.2‖ₑ ^ 2 ∂P.doleansMeasureOfMono A =
      ∫⁻ ω, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (A · ω) ∂P := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hA (t : ι) : Measurable (A t) := (hMA.stronglyMeasurable_of_sub
    (fun t ↦ ((hM.stronglyMeasurable t).norm.pow 2).mono (𝓕.le t)) t).measurable
  have hVm : Measurable fun q : ι × Ω ↦ ‖V q.1 q.2‖ₑ ^ 2 :=
    (hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).eNorm.pow_const 2
  have hS : MeasurableSet (Ioc ⊥ t ×ˢ (univ : Set Ω)) := measurableSet_Ioc.prod .univ
  rw [← lintegral_indicator hS, Measure.lintegral_doleansMeasureOfMono
    (measurable_stieltjesMeasureOfMono hA hA_mono hA_rc) (hVm.indicator hS).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Ioc ⊥ t <;> simp [hs]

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
  rw [← setLIntegral_doleansMeasureOfMono_eq hM hMA hA_mono hA_rc hV t]
  exact hM.lintegral_tsum_eNorm_sq_mul_eNorm_sub_sq_le ℝ
    (fun u v huv S hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (doleansMeasureOfMono_Ioc_prod_univ_ne_top hM hM₂ hMA hA_mono hA_rc) hcont hM' hV t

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
    ∀ᵐ ω ∂P, ∀ t : ι, ∑' s : Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 * ‖M s ω - M' s ω‖ₑ ^ 2 < ∞ :=
  hM.ae_forall_tsum_eNorm_sq_mul_eNorm_sub_sq_lt_top ℝ
    (fun _ v huv _ hS ↦ (hM.doleansMeasureOfMono_Ioc_prod_eq_setLIntegral hMA hA_mono hA_rc huv
      (hM₂ v) hS).ge)
    (doleansMeasureOfMono_Ioc_prod_univ_ne_top hM hM₂ hMA hA_mono hA_rc) hcont hM' hV
    fun t ↦ (setLIntegral_doleansMeasureOfMono_eq hM hMA hA_mono hA_rc hV t).trans_ne (hV_fin t)

end Doleans

end MeasureTheory.Martingale
