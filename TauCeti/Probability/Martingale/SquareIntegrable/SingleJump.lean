/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LimitProcess
public import TauCeti.Probability.Martingale.SquareIntegrable.TerminalValue
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Martingale.SingleJump
import TauCeti.Probability.Martingale.SquareIntegrable.Complete

/-!
# Square-integrable martingales with a single jump

Let `S` be a stopping time and `ξ ∈ L²` a random variable known at time `S`. The process
`singleJump S ξ = ξ 1_{[[S, ∞[[}` is a square-integrable martingale as soon as its jump is centered
given the strict past of `S`, that is `E[ξ 1_{S < ∞} | 𝓕_{S−}] = 0`. Such a pair `(S, ξ)` is a
*centered jump*. Its class in the space `ℳ²(E)` has terminal value `ξ 1_{S < ∞}` and norm
`‖ξ 1_{S < ∞}‖_{L²}`.

For values in a Hilbert space, two centered jumps at stopping times with disjoint graphs are
orthogonal in `ℳ²(E)`: on `{S < T}` the first jump is known strictly before `T`, when the second one
is still centered, and symmetrically on `{T < S}`. Hence a series of centered jumps at times with
pairwise disjoint graphs converges in `ℳ²(E)` if and only if the sum of the second moments
`E‖ξ_n 1_{S_n < ∞}‖²` is finite. Summing in this way the jumps of a square-integrable martingale at
predictable times gives its pure jump-martingale part at predictable times.

## Main definitions

* `TauCeti.IsCenteredJump S ξ 𝓕 P`: `S` is a stopping time, `ξ ∈ L²(P)` is `𝓕_S`-measurable, and
  `ξ 1_{S < ∞}` has zero integral over every event of `𝓕_{S−}`.
* `TauCeti.IsCenteredJump.toSquareIntegrable`: the class of `ξ 1_{[[S, ∞[[}` in `ℳ²(E)`.

## Main statements

* `TauCeti.isSquareIntegrable_singleJump`: a single jump in `L²` which cannot be anticipated in mean
  is a square-integrable martingale. In particular this holds for a centered jump
  (`TauCeti.IsCenteredJump.isSquareIntegrable_singleJump`).
* `TauCeti.isCenteredJump_const_iff_of_covBy`: at a deterministic time `r` with a predecessor `q`,
  the centering condition is `E[ξ | 𝓕_q] = 0`.
* `TauCeti.IsCenteredJump.ae_eq_zero_of_eq_bot`: a centered jump vanishes on `{S = ⊥}`.
* `TauCeti.IsCenteredJump.toL2_toSquareIntegrable`,
  `TauCeti.IsCenteredJump.norm_toSquareIntegrable_sq`: the terminal value and the norm.
* `TauCeti.IsCenteredJump.inner_toSquareIntegrable_eq_zero`: centered jumps at stopping times with
  disjoint graphs are orthogonal.
* `TauCeti.summable_toSquareIntegrable_iff`: convergence of a series of centered jumps at stopping
  times with pairwise disjoint graphs.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16, 19.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/PredictableJumpPart.lean` by Rémy Degenne, for the definition of
`IsCenteredJump`, its `toSquareIntegrable` and the statements about them. The proof of orthogonality
is different: there it goes through the inner product of a martingale with a single jump.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E]

section Banach

variable [NormedSpace ℝ E]

section IsSquareIntegrable

variable [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι] {𝓕 : Filtration ι mΩ}
  {S : Ω → WithTop ι} {ξ : Ω → E}

/-- **A single jump which cannot be anticipated in mean is a square-integrable martingale.** Let `S`
be a stopping time and `ξ` a random variable known at time `S` such that `ξ 1_{S < ∞} ∈ L²`. If
`ξ 1_{S < ∞}` has zero integral over every event `A ∩ {s < S}` with `A ∈ 𝓕_s`, then
`ξ 1_{[[S, ∞[[}` is a square-integrable martingale. -/
theorem isSquareIntegrable_singleJump [CompleteSpace E] (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
    (h : ∀ s A, MeasurableSet[𝓕 s] A →
      ∫ ω in A ∩ {ω | s < S ω}, {ω | S ω < ⊤}.indicator ξ ω ∂P = 0) :
    IsSquareIntegrable (singleJump S ξ) 𝓕 P :=
  (martingale_singleJump_of_forall_setIntegral_eq_zero hS hξ (hξ2.integrable one_le_two)
    h).isSquareIntegrable_of_eLpNorm_le (isCadlag_singleJump S ξ) hξ2.eLpNorm_ne_top fun t ↦ by
      simpa only [singleJump_indicator_lt_top] using
        hS.eLpNorm_singleJump_le ({ω | S ω < ⊤}.indicator ξ) 2 t

end IsSquareIntegrable

section OrderBot

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι} {ξ : Ω → E}

/-- A **centered jump** `ξ` at the stopping time `S`: a square-integrable random variable known at
time `S` such that `ξ 1_{S < ∞}` has zero integral over every event of the strict past `𝓕_{S−}`. -/
structure IsCenteredJump (S : Ω → WithTop ι) (ξ : Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    Prop where
  /-- The time of the jump is a stopping time. -/
  isStoppingTime : IsStoppingTime 𝓕 S
  /-- The jump is known at time `S`. -/
  stronglyMeasurable : StronglyMeasurable[isStoppingTime.measurableSpace] ξ
  /-- The jump is square integrable. -/
  memLp_two : MemLp ξ 2 P
  /-- The jump has zero integral over the events of the strict past. -/
  setIntegral_eq_zero : ∀ B, MeasurableSet[𝓕.leftMeasurableSpace S] B →
    ∫ ω in B, {ω | S ω < ⊤}.indicator ξ ω ∂P = 0

section CountableCofinality

variable [(atTop : Filter ι).IsCountablyGenerated]

namespace IsCenteredJump

omit [IsFiniteMeasure P] in
/-- The terminal value `ξ 1_{S < ∞}` of a centered jump is square integrable. -/
theorem memLp_two_indicator (h : IsCenteredJump S ξ 𝓕 P) :
    MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P :=
  h.memLp_two.indicator
    (h.isStoppingTime.measurableSpace_le _ h.isStoppingTime.measurableSet_lt_top).nullMeasurableSet

/-- The terminal value `ξ 1_{S < ∞}` of a centered jump is integrable. -/
theorem integrable_indicator (h : IsCenteredJump S ξ 𝓕 P) :
    Integrable ({ω | S ω < ⊤}.indicator ξ) P :=
  h.memLp_two_indicator.integrable one_le_two

omit [IsFiniteMeasure P] in
/-- The limit at infinity of the martingale `ξ 1_{[[S, ∞[[}` is `ξ 1_{S < ∞}`. -/
theorem limitProcess_singleJump (h : IsCenteredJump S ξ 𝓕 P) :
    𝓕.limitProcess (singleJump S ξ) P =ᵐ[P] {ω | S ω < ⊤}.indicator ξ :=
  Filtration.limitProcess_ae_eq
    ((h.stronglyMeasurable.indicator h.isStoppingTime.measurableSet_lt_top).mono
      h.isStoppingTime.measurableSpace_le')
    (.of_forall (tendsto_singleJump_atTop S ξ))

/-- A square-integrable jump with zero conditional expectation given the strict past is a centered
jump. -/
theorem of_condExp_eq_zero [CompleteSpace E] (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) (hξ2 : MemLp ξ 2 P)
    (h : P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0) :
    IsCenteredJump S ξ 𝓕 P where
  isStoppingTime := hS
  stronglyMeasurable := hξ
  memLp_two := hξ2
  setIntegral_eq_zero B hB := by
    have hint : Integrable ({ω | S ω < ⊤}.indicator ξ) P := (hξ2.integrable one_le_two).indicator
      (hS.measurableSpace_le _ hS.measurableSet_lt_top)
    rw [← setIntegral_condExp hS.leftMeasurableSpace_le_ambient hint hB,
      integral_eq_zero_of_ae (ae_restrict_of_ae h)]

/-- A centered jump `ξ 1_{S < ∞}` has zero conditional expectation given the strict past
`𝓕_{S−}`. -/
theorem condExp_eq_zero [CompleteSpace E] (h : IsCenteredJump S ξ 𝓕 P) :
    P[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[P] 0 :=
  (ae_eq_condExp_of_forall_setIntegral_eq h.isStoppingTime.leftMeasurableSpace_le_ambient
    h.integrable_indicator (fun _ _ _ ↦ integrableOn_zero)
    (fun B hB _ ↦ by simp [h.setIntegral_eq_zero B hB]) aestronglyMeasurable_zero).symm

/-- A centered jump vanishes almost surely on the event `{S = ⊥}`: there it is known at the initial
time, which belongs to the strict past. -/
theorem ae_eq_zero_of_eq_bot [CompleteSpace E] (h : IsCenteredJump S ξ 𝓕 P) :
    ∀ᵐ ω ∂P, S ω = ⊥ → ξ ω = 0 := by
  have hbot := 𝓕.bot_le_leftMeasurableSpace S
  have hB := hbot _ (h.isStoppingTime.measurableSet_le ⊥)
  have hB_ind : {ω | S ω ≤ (⊥ : ι)}.indicator ({ω | S ω < ⊤}.indicator ξ) =
      {ω | S ω ≤ (⊥ : ι)}.indicator ξ := by
    rw [indicator_indicator, inter_eq_left.2]
    exact fun ω (hω : S ω ≤ (⊥ : ι)) ↦ hω.trans_lt (WithTop.coe_lt_top ⊥)
  have hcond := condExp_indicator h.integrable_indicator hB
  rw [hB_ind, condExp_of_stronglyMeasurable h.isStoppingTime.leftMeasurableSpace_le_ambient
    ((h.isStoppingTime.stronglyMeasurable_indicator_le h.stronglyMeasurable ⊥).mono hbot)
    ((h.memLp_two.integrable one_le_two).indicator
      (h.isStoppingTime.leftMeasurableSpace_le_ambient _ hB))] at hcond
  filter_upwards [hcond, h.condExp_eq_zero] with ω h₁ h₂ hω
  have hmem : ω ∈ {ω | S ω ≤ (⊥ : ι)} := by simp [hω]
  rwa [indicator_of_mem hmem, indicator_of_mem hmem, h₂] at h₁

end IsCenteredJump

/-- **Centered jumps at a deterministic time.** Let `r` be a time with an immediate predecessor `q`.
Then `ξ` is a centered jump at `r` if and only if it is a square-integrable random variable known at
time `r` with `E[ξ | 𝓕_q] = 0`. In discrete time, a jump at time `n + 1` is centered given
`𝓕_n`. -/
theorem isCenteredJump_const_iff_of_covBy [CompleteSpace E] {q r : ι} (hqr : q ⋖ r) :
    IsCenteredJump (fun _ ↦ (r : WithTop ι)) ξ 𝓕 P ↔
      StronglyMeasurable[𝓕 r] ξ ∧ MemLp ξ 2 P ∧ P[ξ | 𝓕 q] =ᵐ[P] 0 := by
  have hind : {_ω : Ω | (r : WithTop ι) < ⊤}.indicator ξ = ξ := by simp
  constructor
  · intro h
    refine ⟨?_, h.memLp_two, ?_⟩
    · have hξ := h.stronglyMeasurable
      rwa [IsStoppingTime.measurableSpace_const] at hξ
    · simpa only [hind, Filtration.leftMeasurableSpace_const_of_covBy hqr] using h.condExp_eq_zero
  · rintro ⟨hξ, hξ2, h⟩
    refine .of_condExp_eq_zero (isStoppingTime_const 𝓕 r)
      (by rwa [IsStoppingTime.measurableSpace_const]) hξ2 ?_
    rwa [hind, Filtration.leftMeasurableSpace_const_of_covBy hqr]

namespace IsCenteredJump

variable [CompleteSpace E] [TopologicalSpace ι]

/-- **A centered single jump is a square-integrable martingale.** -/
theorem isSquareIntegrable_singleJump [OrderClosedTopology ι] (h : IsCenteredJump S ξ 𝓕 P) :
    IsSquareIntegrable (singleJump S ξ) 𝓕 P :=
  TauCeti.isSquareIntegrable_singleJump h.isStoppingTime h.stronglyMeasurable h.memLp_two_indicator
    fun _ _ hA ↦
      h.setIntegral_eq_zero _ (Filtration.measurableSet_leftMeasurableSpace_inter_const_lt hA)

/-- The class in `ℳ²(E)` of the martingale `ξ 1_{[[S, ∞[[}` with a single centered jump. -/
def toSquareIntegrable [OrderClosedTopology ι] (h : IsCenteredJump S ξ 𝓕 P) :
    SquareIntegrable E P 𝓕 :=
  .mk (singleJump S ξ) h.isSquareIntegrable_singleJump.isAESquareIntegrable

/-- The class in `ℳ²(E)` of a centered jump is represented by its single-jump process. -/
theorem coeFn_toSquareIntegrable [OrderClosedTopology ι] (h : IsCenteredJump S ξ 𝓕 P) :
    h.toSquareIntegrable ≡ᵐ[P] singleJump S ξ :=
  SquareIntegrable.coeFn_mk _ _

end IsCenteredJump

end CountableCofinality

namespace IsCenteredJump

variable [CompleteSpace E] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- The norm in `ℳ²(E)` of a centered jump is the `L²` norm of `ξ 1_{S < ∞}`. -/
theorem eNorm_toSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) :
    ‖h.toSquareIntegrable‖ₑ = eLpNorm ({ω | S ω < ⊤}.indicator ξ) 2 P := by
  rw [toSquareIntegrable, SquareIntegrable.eNorm_mk]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · simpa only [singleJump_indicator_lt_top] using
      h.isStoppingTime.eLpNorm_singleJump_le ({ω | S ω < ⊤}.indicator ξ) 2 t
  · -- The process converges to `ξ 1_{S < ∞}` along a cofinal sequence of times: use Fatou's lemma.
    obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦
      (h.isStoppingTime.memLp_singleJump h.memLp_two (u n)).aestronglyMeasurable) _
      h.memLp_two_indicator.aestronglyMeasurable
      (.of_forall fun ω ↦ (tendsto_singleJump_atTop S ξ ω).comp hu)).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      let ⟨n, hn⟩ := hb.exists
      hn.trans (le_iSup (fun t ↦ eLpNorm (singleJump S ξ t) 2 P) (u n))

/-- The squared norm in `ℳ²(E)` of a centered jump is `E‖ξ 1_{S < ∞}‖²`. -/
theorem norm_toSquareIntegrable_sq (h : IsCenteredJump S ξ 𝓕 P) :
    ‖h.toSquareIntegrable‖ ^ 2 = ∫ ω, ‖{ω | S ω < ⊤}.indicator ξ ω‖ ^ 2 ∂P := by
  rw [← toReal_eNorm, h.eNorm_toSquareIntegrable,
    integral_norm_sq_eq_toReal_eLpNorm_sq h.memLp_two_indicator.aestronglyMeasurable]

end IsCenteredJump

end OrderBot

end Banach

section Hilbert

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [InnerProductSpace ℝ E] [CompleteSpace E]
  {𝓕 : Filtration ι mΩ} {S T : Ω → WithTop ι} {ξ η : Ω → E}

namespace IsCenteredJump

/-- The terminal value of the class in `ℳ²(E)` of a centered jump is `ξ 1_{S < ∞}`. -/
theorem toL2_toSquareIntegrable (h : IsCenteredJump S ξ 𝓕 P) :
    SquareIntegrable.toL2 E P 𝓕 h.toSquareIntegrable =ᵐ[P] {ω | S ω < ⊤}.indicator ξ :=
  SquareIntegrable.toL2_ae_eq_of_ae_tendsto _ <| h.coeFn_toSquareIntegrable.mono fun ω hω ↦
    (tendsto_singleJump_atTop S ξ ω).congr fun t ↦ (hω t).symm

/-- A random variable known at a stopping time `S`, restricted to `{S < T}`, is orthogonal in mean
to a centered jump at `T`. -/
private theorem integral_inner_indicator_lt (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ) (h : IsCenteredJump T η 𝓕 P) :
    ∫ ω, ⟪{ω | S ω < T ω}.indicator ξ ω, {ω | T ω < ⊤}.indicator η ω⟫_ℝ ∂P = 0 := by
  rw [← MeasureTheory.integral_inner_sub_condExp h.isStoppingTime.leftMeasurableSpace_le_ambient
    (hS.stronglyMeasurable_leftMeasurableSpace_indicator_lt h.isStoppingTime
      hξ).aestronglyMeasurable h.integrable_indicator]
  refine integral_congr_ae ?_
  filter_upwards [h.condExp_eq_zero] with ω hω
  simp [hω]

/-- **Centered jumps at different times are uncorrelated**: if the stopping times `S` and `T` are
almost surely different where they are finite, then `E⟪ξ 1_{S < ∞}, η 1_{T < ∞}⟫ = 0`. -/
theorem integral_inner_indicator_eq_zero (h : IsCenteredJump S ξ 𝓕 P)
    (h' : IsCenteredJump T η 𝓕 P) (hST : ∀ᵐ ω ∂P, S ω = T ω → T ω = ⊤) :
    ∫ ω, ⟪{ω | S ω < ⊤}.indicator ξ ω, {ω | T ω < ⊤}.indicator η ω⟫_ℝ ∂P = 0 := by
  have hm (U V : Ω → WithTop ι) (hU : IsStoppingTime 𝓕 U) (hV : IsStoppingTime 𝓕 V) :
      MeasurableSet {ω | U ω < V ω} := measurableSet_lt hU.measurable' hV.measurable'
  have hint₁ : Integrable (fun ω ↦
      ⟪{ω | S ω < T ω}.indicator ξ ω, {ω | T ω < ⊤}.indicator η ω⟫_ℝ) P :=
    MemLp.integrable_inner (h.memLp_two.indicator
      (hm S T h.isStoppingTime h'.isStoppingTime).nullMeasurableSet) h'.memLp_two_indicator
  have hint₂ : Integrable (fun ω ↦
      ⟪{ω | T ω < S ω}.indicator η ω, {ω | S ω < ⊤}.indicator ξ ω⟫_ℝ) P :=
    MemLp.integrable_inner (h'.memLp_two.indicator
      (hm T S h'.isStoppingTime h.isStoppingTime).nullMeasurableSet) h.memLp_two_indicator
  have hsum := integral_add hint₁ hint₂
  rw [integral_inner_indicator_lt h.isStoppingTime h.stronglyMeasurable h',
    integral_inner_indicator_lt h'.isStoppingTime h'.stronglyMeasurable h, add_zero] at hsum
  rw [← hsum]
  refine integral_congr_ae ?_
  filter_upwards [hST] with ω hω
  rcases lt_trichotomy (S ω) (T ω) with hlt | heq | hlt
  · simp [indicator, hlt, hlt.not_gt, hlt.trans_le le_top]
  · simp [indicator, heq, hω heq]
  · simp [indicator, hlt, hlt.not_gt, hlt.trans_le le_top, real_inner_comm]

/-- **Single jumps at different times are orthogonal** in `ℳ²(E)`: this holds for centered jumps at
stopping times with disjoint graphs. -/
theorem inner_toSquareIntegrable_eq_zero (h : IsCenteredJump S ξ 𝓕 P)
    (h' : IsCenteredJump T η 𝓕 P) (hST : Disjoint (stochGraph S) (stochGraph T)) :
    ⟪h.toSquareIntegrable, h'.toSquareIntegrable⟫_ℝ = 0 := by
  rw [SquareIntegrable.inner_eq_integral_inner_toL2,
    ← h.integral_inner_indicator_eq_zero h' (.of_forall (disjoint_stochGraph_iff.1 hST))]
  refine integral_congr_ae ?_
  filter_upwards [h.toL2_toSquareIntegrable, h'.toL2_toSquareIntegrable] with ω h₁ h₂
  rw [h₁, h₂]

end IsCenteredJump

/-- **Series of single jumps.** For centered jumps at stopping times with pairwise disjoint graphs
and a complete filtration, the series of the martingales `ξ_n 1_{[[S_n, ∞[[}` converges in `ℳ²(E)`
if and only if the sum of the second moments `E‖ξ_n 1_{S_n < ∞}‖²` is finite. -/
theorem summable_toSquareIntegrable_iff [𝓕.IsComplete P] {κ : Type*} {S : κ → Ω → WithTop ι}
    {ξ : κ → Ω → E} (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m))) :
    Summable (fun n ↦ (h n).toSquareIntegrable) ↔
      Summable fun n ↦ ∫ ω, ‖{ω | S n ω < ⊤}.indicator (ξ n) ω‖ ^ 2 ∂P := by
  simp_rw [← (h _).norm_toSquareIntegrable_sq]
  exact summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    fun n m hnm ↦ (h n).inner_toSquareIntegrable_eq_zero (h m) (hS hnm)

end Hilbert

end TauCeti
