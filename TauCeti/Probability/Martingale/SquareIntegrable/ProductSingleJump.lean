/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.ProductSingleJump
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftStep

/-!
# The inner product of `ℳ²` with a single jump

Let `L` be a square-integrable martingale, `S` a stopping time, and `ξ` a square-integrable random
variable known at time `S` such that `ξ 1_{S < ∞}` is centered given the strict past `𝓕_{S−}`. Then
the inner product in `ℳ²` of `L` with the martingale `ξ 1_{[[S, ∞[[}` only sees the jump of `L` at
time `S`:

`⟪L, ξ 1_{[[S, ∞[[}⟫ = E[⟪L_S - L_{S−}, ξ⟫ 1_{S < ∞}]`

(`TauCeti.SquareIntegrable.inner_eq_integral_of_indist_singleJump`). In particular the two
martingales are strongly orthogonal, in the sense that `⟪L, ξ 1_{[[S, ∞[[}⟫` is a martingale, when
`L` almost surely does not jump at `S`
(`TauCeti.SquareIntegrable.martingale_inner_of_indist_singleJump`). Both follow from a statement
about processes: `⟪L, ξ 1_{[[S, ∞[[}⟫ - ⟪L_S - L_{S−}, ξ⟫ 1_{[[S, ∞[[}` is a martingale
(`TauCeti.IsSquareIntegrable.martingale_bilin_singleJump_sub`), which is proved for a general
continuous bilinear map in place of the inner product.

The martingales `Z` such that `⟪X, Z⟫` is a martingale form a closed subset of `ℳ²`
(`TauCeti.SquareIntegrable.isClosed_setOf_martingale_inner`), so both statements pass to convergent
series of single jumps (`TauCeti.SquareIntegrable.hasSum_integral_inner_of_indist_singleJump` and
`TauCeti.SquareIntegrable.martingale_inner_of_hasSum_singleJump`).

The left value `L' s ω` of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when
`s` is not isolated on the left, and the value at the predecessor of `s` when there is one. The
statements thus have content on `ℕ`, where jumps are increments, as well as on `ℝ≥0`. There is no
time before `⊥`, so `L' ⊥` is not determined by `L`. The statement about processes asks for
`L' ⊥ = L ⊥`; the others hold for any `L' ⊥`, since `ξ` vanishes almost surely where `S = ⊥`.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Theorem 6.21.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 17.5.

## Provenance

The statements on the inner product with a single jump and on strong orthogonality are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/MartingaleStructure/PredictableJump.lean` and
`BrownianMotion/MartingaleStructure/PredictableJumpPart.lean` by Rémy Degenne, declarations
`IsSquareIntegrable.integral_inner_limitProcess_singleJump`,
`IsSquareIntegrable.isStronglyOrthogonal_singleJump`, `hasSum_inner_tsum_toSquareIntegrable` and
`isStronglyOrthogonal_tsum_toSquareIntegrable`. The proofs are different: they go through the
product process of `TauCeti.Probability.Martingale.ProductSingleJump`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι}

section LeftValue

omit [IsFiniteMeasure P] in
/-- The left values of a strongly adapted process, completed at `⊥` by a value known at the initial
time, form a strongly predictable process. -/
private theorem isStronglyPredictable_leftValue [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {u v : ι → Ω → E}
    (hu : StronglyAdapted 𝓕 u) (hv : v ⊥ = u ⊥)
    (huv : ∀ ω s, Tendsto (fun x : Iio s ↦ u x ω) atTop (𝓝 (v s ω))) :
    IsStronglyPredictable 𝓕 v := by
  obtain ⟨s, -, hs, hs'⟩ := exists_seq_finset_tendsto_leftStep ι
  refine stronglyMeasurable_of_tendsto atTop
    (fun n ↦ hu.isStronglyPredictable_comp_leftStep (s n)) (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  rcases eq_or_ne t ⊥ with rfl | ht
  · simpa [Function.uncurry, hv] using tendsto_const_nhds
  have hstep : Tendsto (fun n ↦ (⟨(s n).leftStep t, Finset.leftStep_lt ht⟩ : Iio t)) atTop
      atTop := by
    by_cases hcov : ∃ p, p ⋖ t
    · obtain ⟨p, hp⟩ := hcov
      refine tendsto_atTop.2 fun a ↦ ?_
      filter_upwards [hs p t hp] with n hn
      exact Subtype.coe_le_coe.1 (hn ▸ hp.le_of_lt a.property)
    · exact (tendsto_Iio_atTop (not_exists.1 hcov)).2 (hs' t ht (not_exists.1 hcov))
  exact (huv ω t).comp hstep

omit [SecondCountableTopology ι] in
/-- A process with càdlàg paths has left values at all times, equal to the value itself at `⊥`. -/
private theorem exists_leftValue [TopologicalSpace E] {u : ι → Ω → E}
    (hu : ∀ ω, IsCadlag (u · ω)) :
    ∃ v : ι → Ω → E, v ⊥ = u ⊥ ∧ ∀ ω s, Tendsto (fun x : Iio s ↦ u x ω) atTop (𝓝 (v s ω)) := by
  classical
  choose f hf _ using fun ω ↦ (hu ω).exists_forall_tendsto_coe_Iio_atTop
  refine ⟨Function.update (fun s ω ↦ f ω s) ⊥ (u ⊥), Function.update_self .., fun ω s ↦ ?_⟩
  rcases eq_or_ne s ⊥ with rfl | hs
  · have : IsEmpty (Iio (⊥ : ι)) := ⟨fun x ↦ not_lt_bot x.property⟩
    simp [filter_eq_bot_of_isEmpty]
  · simpa [hs] using hf ω s

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- Left values at times `s ≠ ⊥` are unique. -/
private theorem leftValue_unique [TopologicalSpace E] [T2Space E] {f : ι → E} {s : ι}
    (hs : s ≠ ⊥) {a b : E} (ha : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 a))
    (hb : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 b)) : a = b :=
  have : Nonempty (Iio s) := ⟨⟨⊥, bot_lt_iff_ne_bot.2 hs⟩⟩
  tendsto_nhds_unique ha hb

end LeftValue

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- A jump which is centered given the strict past of `S` vanishes where `S` is the initial time. -/
private theorem ae_eq_zero_of_eq_bot [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ξ : Ω → F} (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, S ω = ⊥ → ξ ω = 0 := by
  have hA : MeasurableSet[𝓕 ⊥] {ω | S ω ≤ (⊥ : ι)} := hS ⊥
  have he : {ω | S ω ≤ (⊥ : ι)}.indicator ({ω | S ω < ⊤}.indicator ξ) = singleJump S ξ ⊥ := by
    rw [← singleJump_eq_indicator, singleJump_indicator_lt_top]
  have hm : StronglyMeasurable[𝓕.leftMeasurableSpace S] (singleJump S ξ (⊥ : ι)) :=
    (stronglyAdapted_singleJump hS hξ ⊥).mono (𝓕.bot_le_leftMeasurableSpace S)
  have h := condExp_indicator (m := 𝓕.leftMeasurableSpace S) hint
    (𝓕.bot_le_leftMeasurableSpace S _ hA)
  rw [he, condExp_of_stronglyMeasurable hS.leftMeasurableSpace_le_ambient hm
    (he ▸ hint.indicator (𝓕.le ⊥ _ hA))] at h
  filter_upwards [h, hcond] with ω h1 h2 hω
  have hω' : S ω ≤ (⊥ : ι) := hω.le
  rwa [singleJump_of_le hω', indicator_of_mem (show ω ∈ {ω | S ω ≤ (⊥ : ι)} from hω'), h2] at h1

namespace IsSquareIntegrable

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {L L' : ι → Ω → E} {ξ : Ω → F}

omit [OrderBot ι] in
/-- A random variable bounded by the supremum of a square-integrable martingale is in `L²`. -/
private theorem memLp_two_of_eNorm_le_iSup (hL : IsSquareIntegrable L 𝓕 P)
    {f : Ω → E} (hf : AEStronglyMeasurable f P) (h : ∀ ω, ‖f ω‖ₑ ≤ ⨆ t, ‖L t ω‖ₑ) :
    MemLp f 2 P :=
  hf.memLp_two_iff_lintegral_enorm_sq_lt_top.2 <|
    (lintegral_mono fun ω ↦ pow_le_pow_left (h ω) 2).trans_lt hL.lintegral_iSup_eNorm_sq_lt_top

omit [OrderBot ι] in
/-- The value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is in `L²`. -/
private theorem memLp_two_indicator_stoppedValue [Nonempty ι] (hL : IsSquareIntegrable L 𝓕 P)
    (hS : IsStoppingTime 𝓕 S) : MemLp ({ω | S ω < ⊤}.indicator (stoppedValue L S)) 2 P := by
  borelize ι
  have hprog := hL.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
    fun ω ↦ (hL.isCadlag ω).isRightContinuous
  refine hL.memLp_two_of_eNorm_le_iSup (((hprog.stronglyMeasurable_stoppedValue hS).indicator
    hS.measurableSet_lt_top).mono hS.measurableSpace_le).aestronglyMeasurable
    fun ω ↦ (eNorm_indicator_le_eNorm_self _ _).trans ?_
  exact le_iSup (fun t ↦ ‖L t ω‖ₑ) _

/-- The left value of a square-integrable martingale at a stopping time `S`, on `{S < ∞}`, is known
strictly before `S` and in `L²`. -/
private theorem leftValue_indicator (hL : IsSquareIntegrable L 𝓕 P) (hbot : L' ⊥ = L ⊥)
    (hL' : ∀ ω s, Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L' s ω)))
    (hS : IsStoppingTime 𝓕 S) :
    StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator (stoppedValue L' S)) ∧
      MemLp ({ω | S ω < ⊤}.indicator (stoppedValue L' S)) 2 P := by
  have hpred := isStronglyPredictable_leftValue hL.martingale.stronglyAdapted hbot hL'
  have hm := hpred.stronglyMeasurable_indicator_stoppedValue_left S
  simp only [← lt_top_iff_ne_top] at hm
  refine ⟨hm, hL.memLp_two_of_eNorm_le_iSup
    (hm.mono hS.leftMeasurableSpace_le_ambient).aestronglyMeasurable fun ω ↦
      (eNorm_indicator_le_eNorm_self _ _).trans ?_⟩
  suffices ∀ s, ‖L' s ω‖ₑ ≤ ⨆ t, ‖L t ω‖ₑ from this _
  intro s
  rcases eq_or_ne s ⊥ with rfl | hs
  · rw [hbot]
    exact le_iSup (fun t ↦ ‖L t ω‖ₑ) ⊥
  · have : Nonempty (Iio s) := ⟨⟨⊥, bot_lt_iff_ne_bot.2 hs⟩⟩
    exact le_of_tendsto (hL' ω s).eNorm (.of_forall fun x ↦ le_iSup (fun t ↦ ‖L t ω‖ₑ) x)

/-- **Product of a square-integrable martingale with a centered jump.** Let `L` be a
square-integrable martingale with left values `L'`, `S` a stopping time, and `ξ` known at time `S`
with `ξ 1_{S < ∞}` in `L²` and centered given the strict past of `S`. Then
`B (L, ξ 1_{[[S, ∞[[}) - B (L_S - L'_S, ξ) 1_{[[S, ∞[[}` is a martingale. There is no left value at
the initial time, where `L'` is taken equal to `L`. -/
theorem martingale_bilin_singleJump_sub (hL : IsSquareIntegrable L 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (hbot : L' ⊥ = L ⊥)
    (hL' : ∀ ω s, Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω) -
      singleJump S (fun ω ↦ B (stoppedValue L S ω - stoppedValue L' S ω) (ξ ω)) t ω) 𝓕 P := by
  borelize ι
  have hrc (ω : Ω) := (hL.isCadlag ω).isRightContinuous
  have h := hL.leftValue_indicator hbot hL' hS
  exact hL.martingale.bilin_singleJump_sub B
    (hL.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc)
    (.of_forall hrc) hL.memLp_two hS hξ hξ2 hcond h.1 h.2

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [CompleteSpace E]
  [CompleteSpace G] in
/-- Two processes of left values give almost surely the same product with a centered jump. -/
private theorem ae_bilin_sub_leftValue_eq {L'' : ι → Ω → E} (B : E →L[ℝ] F →L[ℝ] G)
    (hL' : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L' s ω)))
    (hL'' : ∀ ω s, Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L'' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, S ω < ⊤ → B (stoppedValue L S ω - stoppedValue L'' S ω) (ξ ω) =
      B (stoppedValue L S ω - stoppedValue L' S ω) (ξ ω) := by
  filter_upwards [hL', ae_eq_zero_of_eq_bot hS hξ (hξ2.integrable one_le_two) hcond] with ω h1 h2 h3
  by_cases hbot : S ω = ⊥
  · simp [h2 hbot]
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h3.ne
    have hs0 : s ≠ ⊥ := by
      rintro rfl
      exact hbot hs.symm
    rw [stoppedValue_of_eq (u := L'') hs.symm, stoppedValue_of_eq (u := L') hs.symm,
      leftValue_unique (f := (L · ω)) hs0 (hL'' ω s) (h1 s)]

/-- **Expected product with a centered jump**, at a fixed time: if `L'` are the left values of the
square-integrable martingale `L` and `ξ 1_{S < ∞}` is in `L²` and centered given the strict past of
`S`, then `E[B (L_t, ξ 1_{S ≤ t})] = E[B (L_S - L'_S, ξ) 1_{S ≤ t}]`. The value of `L'` at the
initial time plays no role. -/
theorem integral_bilin_singleJump (hL : IsSquareIntegrable L 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hL' : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) (t : ι) :
    ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂P =
      ∫ ω, singleJump S (fun ω ↦ B (stoppedValue L S ω - stoppedValue L' S ω) (ξ ω)) t ω ∂P := by
  borelize ι
  have hrc (ω : Ω) := (hL.isCadlag ω).isRightContinuous
  obtain ⟨L'', hbot, hL''⟩ := exists_leftValue hL.isCadlag
  have h := hL.leftValue_indicator hbot hL'' hS
  rw [hL.martingale.integral_bilin_singleJump B
    (hL.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc)
    (.of_forall hrc) hL.memLp_two hS hξ hξ2 hcond h.1 h.2 t]
  refine integral_congr_ae ?_
  filter_upwards [ae_bilin_sub_leftValue_eq B hL' hL'' hS hξ hξ2 hcond] with ω hω
  by_cases hSt : S ω ≤ t
  · simpa only [singleJump_of_le hSt] using hω (hSt.trans_lt (WithTop.coe_lt_top t))
  · simp only [singleJump_of_not_le hSt]

/-- **Expected product with a centered jump**, at infinity: the expectations
`E[B (L_t, ξ 1_{S ≤ t})]` of `TauCeti.IsSquareIntegrable.integral_bilin_singleJump` converge to
`E[B (L_S - L'_S, ξ) 1_{S < ∞}]` as `t → ∞`. -/
theorem tendsto_integral_bilin_singleJump (hL : IsSquareIntegrable L 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hL' : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    Tendsto (fun t ↦ ∫ ω, B (L t ω) (singleJump S ξ t ω) ∂P) atTop
      (𝓝 (∫ ω, {ω | S ω < ⊤}.indicator
        (fun ω ↦ B (stoppedValue L S ω - stoppedValue L' S ω) (ξ ω)) ω ∂P)) := by
  simp only [hL.integral_bilin_singleJump B hL' hS hξ hξ2 hcond]
  obtain ⟨L'', hbot, hL''⟩ := exists_leftValue hL.isCadlag
  have h := hL.leftValue_indicator hbot hL'' hS
  set f : Ω → G := fun ω ↦ B (stoppedValue L S ω - stoppedValue L' S ω) (ξ ω) with hf
  have hint : Integrable ({ω | S ω < ⊤}.indicator f) P := by
    refine (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1
      ((hL.memLp_two_indicator_stoppedValue hS).sub h.2) hξ2)).congr ?_
    filter_upwards [ae_bilin_sub_leftValue_eq B hL' hL'' hS hξ hξ2 hcond] with ω hω
    by_cases hSω : S ω < ⊤
    · simpa [hSω, hf] using hω hSω
    · simp [hSω]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ ‖{ω | S ω < ⊤}.indicator f ω‖) (.of_forall fun t ↦ ?_)
    (.of_forall fun t ↦ .of_forall fun ω ↦ ?_) hint.norm
    (.of_forall fun ω ↦ tendsto_singleJump_atTop S f ω)
  · simpa only [singleJump_indicator_lt_top] using
      (hS.integrable_singleJump hint t).aestronglyMeasurable
  · simpa only [singleJump_indicator_lt_top] using
      norm_singleJump_le S ({ω | S ω < ⊤}.indicator f) t ω

/-- If the square-integrable martingale `L` almost surely does not jump at the stopping time `S`,
and `ξ 1_{S < ∞}` is in `L²` and centered given the strict past of `S`, then the product
`B (L, ξ 1_{[[S, ∞[[})` is a martingale. The absence of a jump at time `s` is the convergence of
`L` to `L s` along the times strictly before `s`; it is no condition at the initial time. -/
theorem martingale_bilin_singleJump (hL : IsSquareIntegrable L 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hjump : ∀ᵐ ω ∂P, ∀ s : ι, S ω = s → Tendsto (fun x : Iio s ↦ L x ω) atTop (𝓝 (L s ω))) :
    Martingale (fun t ω ↦ B (L t ω) (singleJump S ξ t ω)) 𝓕 P := by
  borelize ι
  have hrc (ω : Ω) := (hL.isCadlag ω).isRightContinuous
  obtain ⟨L', hbot, hL'⟩ := exists_leftValue hL.isCadlag
  have h := hL.leftValue_indicator hbot hL' hS
  refine hL.martingale.bilin_singleJump B
    (hL.martingale.stronglyAdapted.isStronglyProgressive_of_isRightContinuous hrc)
    (.of_forall hrc) hL.memLp_two hS hξ hξ2 hcond (h.1.aestronglyMeasurable.congr ?_)
    (hL.memLp_two_indicator_stoppedValue hS)
  filter_upwards [hjump] with ω hω
  by_cases hSω : S ω < ⊤
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hSω.ne
    rw [indicator_of_mem (by exact hSω), indicator_of_mem (by exact hSω),
      stoppedValue_of_eq hs.symm, stoppedValue_of_eq hs.symm]
    rcases eq_or_ne s ⊥ with rfl | hs0
    · rw [hbot]
    · exact leftValue_unique (f := (L · ω)) hs0 (hL' ω s) (hω s hs.symm)
  · simp [hSω]

end IsSquareIntegrable

namespace SquareIntegrable

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X' : ι → Ω → E}

/-- **Inner product with a single jump** (He–Wang–Yan 6.21). Let `X ∈ ℳ²` have left values `X'`,
let `S` be a stopping time, and let `Z ∈ ℳ²` be the single jump `ξ 1_{[[S, ∞[[}`, where `ξ` is known
at time `S` and `ξ 1_{S < ∞}` is in `L²` and centered given the strict past of `S`. Then
`⟪X, Z⟫ = E[⟪X_S - X'_S, ξ⟫ 1_{S < ∞}]`. -/
theorem inner_eq_integral_of_indist_singleJump (X : SquareIntegrable E P 𝓕)
    {Z : SquareIntegrable E P 𝓕} {ξ : Ω → E}
    (hX' : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hZ : Z ≡ᵐ[P] singleJump S ξ) :
    ⟪X, Z⟫ = ∫ ω, {ω | S ω < ⊤}.indicator
      (fun ω ↦ ⟪stoppedValue X S ω - stoppedValue X' S ω, ξ ω⟫) ω ∂P := by
  refine tendsto_nhds_unique (X.tendsto_integral_inner Z) ?_
  refine (X.isSquareIntegrable.tendsto_integral_bilin_singleJump (innerSL ℝ) hX' hS hξ hξ2
    hcond).congr fun t ↦ integral_congr_ae ?_
  filter_upwards [hZ.ae_eq_eval t] with ω hω
  rw [hω, innerSL_apply_apply]

/-- **A martingale is strongly orthogonal to the centered jumps at times where it does not jump**
(Métivier 17.5). If `X ∈ ℳ²` almost surely does not jump at the stopping time `S`, and `Z ∈ ℳ²` is
the single jump `ξ 1_{[[S, ∞[[}` with `ξ 1_{S < ∞}` centered given the strict past of `S`, then
`⟪X, Z⟫` is a martingale. -/
theorem martingale_inner_of_indist_singleJump (X : SquareIntegrable E P 𝓕)
    {Z : SquareIntegrable E P 𝓕} {ξ : Ω → E}
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (hcond : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0)
    (hZ : Z ≡ᵐ[P] singleJump S ξ)
    (hjump : ∀ᵐ ω ∂P, ∀ s : ι, S ω = s → Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X s ω))) :
    Martingale (fun t ω ↦ ⟪X t ω, Z t ω⟫) 𝓕 P := by
  refine (X.isSquareIntegrable.martingale_bilin_singleJump (innerSL ℝ) hS hξ hξ2 hcond
    hjump).congr (fun t ↦ (X.isSquareIntegrable.martingale.stronglyAdapted t).inner
      (Z.isSquareIntegrable.martingale.stronglyAdapted t)) fun t ↦ ?_
  filter_upwards [hZ.ae_eq_eval t] with ω hω
  rw [hω, innerSL_apply_apply]

omit [OrderBot ι] in
/-- The elements `Z` of `ℳ²` which are strongly orthogonal to `X`, in the sense that `⟪X, Z⟫` is a
martingale, form a closed set. -/
theorem isClosed_setOf_martingale_inner (X : SquareIntegrable E P 𝓕) :
    IsClosed {Z : SquareIntegrable E P 𝓕 | Martingale (fun t ω ↦ ⟪X t ω, Z t ω⟫) 𝓕 P} := by
  refine IsSeqClosed.isClosed fun Z w hZ hw ↦ martingale_of_tendsto_eLpNorm_one hZ
    (fun t ↦ (X.isSquareIntegrable.martingale.stronglyAdapted t).inner
      (w.isSquareIntegrable.martingale.stronglyAdapted t)) fun t ↦ ?_
  -- By Hölder's inequality `E|⟪X_t, Z_t - w_t⟫|` is at most a multiple of `‖X_t‖₂ ‖Z - w‖`.
  have hlim : Tendsto (fun n ↦ ‖innerSL ℝ (E := E)‖ₑ * eLpNorm (X t) 2 P * ‖Z n - w‖ₑ) atTop
      (𝓝 0) := by
    have h : Tendsto (fun n ↦ ‖Z n - w‖ₑ) atTop (𝓝 0) := by
      simpa using (tendsto_sub_nhds_zero_iff.2 hw).eNorm
    simpa using ENNReal.Tendsto.const_mul h
      (.inr (ENNReal.mul_ne_top eNorm_ne_top (X.isSquareIntegrable.memLp_two t).eLpNorm_lt_top.ne))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hae : (fun ω ↦ ⟪X t ω, Z n t ω⟫) - (fun ω ↦ ⟪X t ω, w t ω⟫) =ᵐ[P]
      fun ω ↦ innerSL ℝ (X t ω) ((Z n - w : SquareIntegrable E P 𝓕) t ω) := by
    filter_upwards [(coeFn_sub (Z n) w).ae_eq_eval t] with ω hω
    rw [hω, innerSL_apply_apply]
    simp [inner_sub_right]
  refine (eLpNorm_congr_ae hae).trans_le <| (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := 2)
    (q := 2) (innerSL ℝ) (X.isSquareIntegrable.memLp_two t).aestronglyMeasurable
    ((Z n - w).isSquareIntegrable.memLp_two t).aestronglyMeasurable).trans ?_
  gcongr
  exact eLpNorm_apply_le _ t

omit [OrderBot ι] in
/-- If `⟪X, Z k⟫` is a martingale for every term of a convergent series `w = ∑ k, Z k` in `ℳ²`, then
`⟪X, w⟫` is a martingale. -/
theorem martingale_inner_of_hasSum {κ : Type*} (X : SquareIntegrable E P 𝓕)
    {Z : κ → SquareIntegrable E P 𝓕} {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w)
    (hZ : ∀ k, Martingale (fun t ω ↦ ⟪X t ω, Z k t ω⟫) 𝓕 P) :
    Martingale (fun t ω ↦ ⟪X t ω, w t ω⟫) 𝓕 P := by
  classical
  have hadp (Y : SquareIntegrable E P 𝓕) : StronglyAdapted 𝓕 fun t ω ↦ ⟪X t ω, Y t ω⟫ := fun t ↦
    (X.isSquareIntegrable.martingale.stronglyAdapted t).inner
      (Y.isSquareIntegrable.martingale.stronglyAdapted t)
  refine X.isClosed_setOf_martingale_inner.mem_of_tendsto hw (.of_forall fun s ↦ ?_)
  change Martingale (fun t ω ↦ ⟪X t ω, (∑ k ∈ s, Z k) t ω⟫) 𝓕 P
  induction s using Finset.induction_on with
  | empty =>
    refine (martingale_zero ℝ 𝓕 P).congr (hadp _) fun t ↦ ?_
    filter_upwards [(coeFn_zero (E := E) (P := P) (𝓕 := 𝓕)).ae_eq_eval t] with ω hω
    simp [hω]
  | insert k s hk ih =>
    refine ((hZ k).add ih).congr (hadp _) fun t ↦ ?_
    rw [Finset.sum_insert hk]
    filter_upwards [(coeFn_add (Z k) (∑ k ∈ s, Z k)).ae_eq_eval t] with ω hω
    simp [hω, inner_add_right]

/-- **Inner product with a series of single jumps.** If `w ∈ ℳ²` is the sum of the centered single
jumps `ξ k 1_{[[S k, ∞[[}`, and `X ∈ ℳ²` has left values `X'`, then `⟪X, w⟫` is the sum of the
series of the `E[⟪X_{S k} - X'_{S k}, ξ k⟫ 1_{S k < ∞}]`. The graphs of the times `S k` need not be
disjoint. -/
theorem hasSum_integral_inner_of_indist_singleJump {κ : Type*} (X : SquareIntegrable E P 𝓕)
    {S : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {Z : κ → SquareIntegrable E P 𝓕}
    {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w)
    (hX' : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hS : ∀ k, IsStoppingTime 𝓕 (S k))
    (hξ : ∀ k, StronglyMeasurable[(hS k).measurableSpace] (ξ k))
    (hξ2 : ∀ k, MemLp ({ω | S k ω < ⊤}.indicator (ξ k)) 2 P)
    (hcond : ∀ k, P[{ω | S k ω < ⊤}.indicator (ξ k) | 𝓕.leftMeasurableSpace (S k)] =ᵐ[P] 0)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (S k) (ξ k)) :
    HasSum (fun k ↦ ∫ ω, {ω | S k ω < ⊤}.indicator
      (fun ω ↦ ⟪stoppedValue X (S k) ω - stoppedValue X' (S k) ω, ξ k ω⟫) ω ∂P) ⟪X, w⟫ := by
  simpa only [innerSL_apply_apply, X.inner_eq_integral_of_indist_singleJump hX' (hS _) (hξ _)
    (hξ2 _) (hcond _) (hZ _)] using hw.mapL (innerSL ℝ X)

/-- **Strong orthogonality to a series of single jumps.** If `w ∈ ℳ²` is the sum of the centered
single jumps `ξ k 1_{[[S k, ∞[[}`, and `X ∈ ℳ²` almost surely does not jump at any of the times
`S k`, then `⟪X, w⟫` is a martingale. -/
theorem martingale_inner_of_hasSum_singleJump {κ : Type*} (X : SquareIntegrable E P 𝓕)
    {S : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {Z : κ → SquareIntegrable E P 𝓕}
    {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w) (hS : ∀ k, IsStoppingTime 𝓕 (S k))
    (hξ : ∀ k, StronglyMeasurable[(hS k).measurableSpace] (ξ k))
    (hξ2 : ∀ k, MemLp ({ω | S k ω < ⊤}.indicator (ξ k)) 2 P)
    (hcond : ∀ k, P[{ω | S k ω < ⊤}.indicator (ξ k) | 𝓕.leftMeasurableSpace (S k)] =ᵐ[P] 0)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (S k) (ξ k))
    (hjump : ∀ k, ∀ᵐ ω ∂P, ∀ s : ι, S k ω = s →
      Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X s ω))) :
    Martingale (fun t ω ↦ ⟪X t ω, w t ω⟫) 𝓕 P :=
  X.martingale_inner_of_hasSum hw fun k ↦
    X.martingale_inner_of_indist_singleJump (hS k) (hξ k) (hξ2 k) (hcond k) (hZ k) (hjump k)

end SquareIntegrable

end TauCeti
