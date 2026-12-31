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
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Convergence.UniformIntegrable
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
is still centered, and symmetrically on `{T < S}`. Hence, if the filtration is complete, so that
`ℳ²(E)` is a Hilbert space, a series of centered jumps at times with pairwise disjoint graphs
converges in `ℳ²(E)` if and only if the sum of the second moments `E‖ξ_n 1_{S_n < ∞}‖²` is finite.
Summing in this way the jumps of a square-integrable martingale at predictable times gives its pure
jump-martingale part at predictable times.

## Main definitions

* `TauCeti.IsCenteredJump S ξ 𝓕 P`: `S` is a stopping time, `ξ ∈ L²(P)` is `𝓕_S`-measurable, and
  `ξ 1_{S < ∞}` has zero integral over every event of `𝓕_{S−}`.
* `TauCeti.IsCenteredJump.toSquareIntegrable`: the class of `ξ 1_{[[S, ∞[[}` in `ℳ²(E)`.

## Main statements

* `MeasureTheory.IsStoppingTime.isSquareIntegrable_singleJump_of_forall_setIntegral_eq_zero`: a
  single jump in `L²` which cannot be anticipated in mean is a square-integrable martingale. In
  particular this holds for a centered jump
  (`TauCeti.IsCenteredJump.isSquareIntegrable_singleJump`).
* `TauCeti.isCenteredJump_const_iff_of_covBy`: at a deterministic time `r` with a predecessor `q`,
  the centering condition is `E[ξ | 𝓕_q] = 0`.
* `MeasureTheory.Martingale.isCenteredJump_sub_of_covBy`: the increment `M_r - M_q` of a martingale
  over a jump of time `q ⋖ r` is a centered jump at `r`, if it is in `L²`.
* `TauCeti.IsCenteredJump.ae_eq_zero_of_eq_bot`: a centered jump vanishes on `{S = ⊥}`.
* `TauCeti.IsCenteredJump.toL2_toSquareIntegrable`,
  `TauCeti.IsCenteredJump.norm_toSquareIntegrable_sq`: the terminal value and the norm.
* `TauCeti.SquareIntegrable.ae_eq_of_lt_of_hasSum_toSquareIntegrable`: two series of centered jumps
  at the same times coincide strictly before `τ` if their jumps do.
* `TauCeti.IsCenteredJump.inner_toSquareIntegrable_eq_zero`: centered jumps at stopping times with
  disjoint graphs, up to a null set, are orthogonal.
* `TauCeti.IsCenteredJump.inner_mk_const_eq_zero`: centered jumps are orthogonal to the martingales
  constant in time.
* `TauCeti.summable_toSquareIntegrable_iff`: for a complete filtration, convergence of a series of
  centered jumps at stopping times with pairwise disjoint graphs, up to null sets.
* `TauCeti.SquareIntegrable.eNorm_sq_le_tsum_of_hasSum_toSquareIntegrable`: a bound on the norm of
  such a series, from bounds on its terms.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §§16, 19.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/PredictableJumpPart.lean` by Rémy Degenne, for the definition of
`IsCenteredJump`, its `toSquareIntegrable` and the statements about them. The proof of orthogonality
is different: there it goes through the inner product of a martingale with a single jump. The
comparison of two series strictly before a random time is adapted from the declaration
`ae_coe_tsum_toSquareIntegrable_eq_of_lt` of the file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, at the same commit.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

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
theorem
    _root_.MeasureTheory.IsStoppingTime.isSquareIntegrable_singleJump_of_forall_setIntegral_eq_zero
    [CompleteSpace E] (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hξ2 : MemLp ({ω | S ω < ⊤}.indicator ξ) 2 P)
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

/-- A centered jump vanishes almost surely on the event `{S = ⊥}`: there it is known at the initial
time, which belongs to the strict past. -/
theorem IsCenteredJump.ae_eq_zero_of_eq_bot [CompleteSpace E] (h : IsCenteredJump S ξ 𝓕 P) :
    ∀ᵐ ω ∂P, S ω = ⊥ → ξ ω = 0 := by
  have hB : MeasurableSet[𝓕 ⊥] {ω | S ω ≤ (⊥ : ι)} := h.isStoppingTime.measurableSet_le ⊥
  have hint : Integrable ({ω | S ω ≤ (⊥ : ι)}.indicator ξ) P :=
    (h.memLp_two.integrable one_le_two).indicator (𝓕.le ⊥ _ hB)
  have hzero : {ω | S ω ≤ (⊥ : ι)}.indicator ξ =ᵐ[P] 0 := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (𝓕.le ⊥) (fun _ _ _ ↦ hint.integrableOn)
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      (h.isStoppingTime.stronglyMeasurable_indicator_le
        h.stronglyMeasurable ⊥).aestronglyMeasurable aestronglyMeasurable_zero
    have hAB := h.setIntegral_eq_zero _ (𝓕.bot_le_leftMeasurableSpace S _ (hA.inter hB))
    rw [setIntegral_indicator (𝓕.le ⊥ _ hB), Pi.zero_def, integral_zero, ← hAB]
    refine setIntegral_congr_fun (𝓕.le ⊥ _ (hA.inter hB)) fun ω hω ↦ (indicator_of_mem ?_ ξ).symm
    exact (show S ω ≤ (⊥ : ι) from hω.2).trans_lt (WithTop.coe_lt_top ⊥)
  filter_upwards [hzero] with ω h₁ hω
  rwa [indicator_of_mem (by simp [hω])] at h₁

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
    have hξ := h.stronglyMeasurable
    rw [IsStoppingTime.measurableSpace_const] at hξ
    refine ⟨hξ, h.memLp_two, (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le q)
      (h.memLp_two.integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun B hB _ ↦ ?_)
      aestronglyMeasurable_zero).symm⟩
    have hB0 := h.setIntegral_eq_zero B (by rwa [Filtration.leftMeasurableSpace_const_of_covBy hqr])
    rw [hind] at hB0
    simp [hB0]
  · rintro ⟨hξ, hξ2, h⟩
    refine ⟨isStoppingTime_const 𝓕 r, by rwa [IsStoppingTime.measurableSpace_const], hξ2,
      fun B hB ↦ ?_⟩
    rw [Filtration.leftMeasurableSpace_const_of_covBy hqr] at hB
    rw [hind, ← setIntegral_condExp (𝓕.le q) (hξ2.integrable one_le_two) hB,
      integral_eq_zero_of_ae (ae_restrict_of_ae h)]

omit [IsFiniteMeasure P] in
/-- **The increments of a martingale over a jump of time are centered jumps.** Let `r` be a time
with an immediate predecessor `q`, and `M` a martingale with `M_r - M_q` in `L²`. Then `M_r - M_q`
is a centered jump at the deterministic time `r`. In discrete time, every one-step increment
`M_{n+1} - M_n` in `L²` is a centered jump at time `n + 1`. -/
theorem _root_.MeasureTheory.Martingale.isCenteredJump_sub_of_covBy [CompleteSpace E]
    [SigmaFiniteFiltration P 𝓕] {M : ι → Ω → E} (hM : Martingale M 𝓕 P) {q r : ι} (hqr : q ⋖ r)
    (h2 : MemLp (M r - M q) 2 P) :
    IsCenteredJump (fun _ ↦ (r : WithTop ι)) (M r - M q) 𝓕 P := by
  refine ⟨isStoppingTime_const 𝓕 r, ?_, h2, fun B hB ↦ ?_⟩
  · rw [IsStoppingTime.measurableSpace_const]
    exact (hM.stronglyAdapted r).sub ((hM.stronglyAdapted q).mono (𝓕.mono hqr.le))
  · rw [Filtration.leftMeasurableSpace_const_of_covBy hqr] at hB
    simp only [WithTop.coe_lt_top, ofPred_true, indicator_univ, Pi.sub_apply]
    rw [integral_sub (hM.integrable r).integrableOn (hM.integrable q).integrableOn,
      hM.setIntegral_eq hqr.le hB, sub_self]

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

variable [CompleteSpace E] [TopologicalSpace ι]

/-- **A centered single jump is a square-integrable martingale.** -/
theorem isSquareIntegrable_singleJump [OrderClosedTopology ι] (h : IsCenteredJump S ξ 𝓕 P) :
    IsSquareIntegrable (singleJump S ξ) 𝓕 P :=
  h.isStoppingTime.isSquareIntegrable_singleJump_of_forall_setIntegral_eq_zero
    h.stronglyMeasurable h.memLp_two_indicator fun _ _ hA ↦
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
  have hM := h.isSquareIntegrable_singleJump
  rw [toSquareIntegrable, SquareIntegrable.eNorm_mk,
    hM.martingale.iSup_eLpNorm_eq_eLpNorm_limitProcess_of_ae_eq_condExp
      (.of_forall fun ω ↦ (hM.isCadlag ω).isRightContinuous)
      (hM.martingale.singleJump_ae_eq_condExp h.integrable_indicator) one_le_two]
  exact eLpNorm_congr_ae h.limitProcess_singleJump

/-- The squared norm in `ℳ²(E)` of a centered jump is `E‖ξ 1_{S < ∞}‖²`. -/
theorem norm_toSquareIntegrable_sq (h : IsCenteredJump S ξ 𝓕 P) :
    ‖h.toSquareIntegrable‖ ^ 2 = ∫ ω, ‖{ω | S ω < ⊤}.indicator ξ ω‖ ^ 2 ∂P := by
  rw [← toReal_eNorm, h.eNorm_toSquareIntegrable,
    integral_norm_sq_eq_toReal_eLpNorm_sq h.memLp_two_indicator.aestronglyMeasurable]

end IsCenteredJump

/-- Let `w` and `w'` be the sums in `ℳ²(E)` of two series of centered jumps at the same times `S n`.
If the jumps almost surely coincide on `{S n < τ}`, then almost surely `w` and `w'`
coincide strictly before `τ`. -/
theorem SquareIntegrable.ae_eq_of_lt_of_hasSum_toSquareIntegrable [CompleteSpace E]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {κ : Type*} [Countable κ]
    {S : κ → Ω → WithTop ι} {ξ ξ' : κ → Ω → E} {τ : Ω → WithTop ι}
    {w w' : SquareIntegrable E P 𝓕} (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (h' : ∀ n, IsCenteredJump (S n) (ξ' n) 𝓕 P) (hw : HasSum (fun n ↦ (h n).toSquareIntegrable) w)
    (hw' : HasSum (fun n ↦ (h' n).toSquareIntegrable) w')
    (heq : ∀ n, ∀ᵐ ω ∂P, S n ω < τ ω → ξ' n ω = ξ n ω) :
    ∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → w' t ω = w t ω := by
  filter_upwards [hw'.ae_apply_eq_of_forall_eq hw, ae_all_iff.2 heq,
    ae_all_iff.2 fun n ↦ (h n).coeFn_toSquareIntegrable,
    ae_all_iff.2 fun n ↦ (h' n).coeFn_toSquareIntegrable] with ω hω heqω h₁ h₂ t ht
  refine hω t fun n ↦ ?_
  rw [h₁ n t, h₂ n t]
  rcases le_or_gt (S n ω) t with hn | hn
  · rw [singleJump_of_le hn, singleJump_of_le hn, heqω n (hn.trans_lt ht)]
  · rw [singleJump_of_lt hn, singleJump_of_lt hn]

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

/-- **Centered jumps at different times are uncorrelated**: if the stopping times `S` and `T` are
almost surely different where they are finite, then `E⟪ξ 1_{S < ∞}, η 1_{T < ∞}⟫ = 0`. -/
theorem integral_inner_indicator_eq_zero (h : IsCenteredJump S ξ 𝓕 P)
    (h' : IsCenteredJump T η 𝓕 P) (hST : ∀ᵐ ω ∂P, S ω = T ω → T ω = ⊤) :
    ∫ ω, ⟪{ω | S ω < ⊤}.indicator ξ ω, {ω | T ω < ⊤}.indicator η ω⟫_ℝ ∂P = 0 := by
  -- On `{U < V}` the jump at `U` belongs to the strict past of `V`.
  have key {U V : Ω → WithTop ι} {ζ θ : Ω → E} (hU : IsCenteredJump U ζ 𝓕 P)
      (hV : IsCenteredJump V θ 𝓕 P) :
      Integrable (fun ω ↦ ⟪{ω | V ω < ⊤}.indicator θ ω, {ω | U ω < V ω}.indicator ζ ω⟫_ℝ) P ∧
        ∫ ω, ⟪{ω | V ω < ⊤}.indicator θ ω, {ω | U ω < V ω}.indicator ζ ω⟫_ℝ ∂P = 0 := by
    have hle := hV.isStoppingTime.leftMeasurableSpace_le_ambient
    have hζ : MemLp ({ω | U ω < V ω}.indicator ζ) 2 P := hU.memLp_two.indicator
      (hle _ (hU.isStoppingTime.measurableSet_leftMeasurableSpace_lt V)).nullMeasurableSet
    exact ⟨hV.memLp_two_indicator.integrable_inner hζ,
      integral_inner_eq_zero_of_condExp_eq_zero hle
        (hU.isStoppingTime.stronglyMeasurable_leftMeasurableSpace_indicator_lt
          hU.stronglyMeasurable V).aestronglyMeasurable
        hζ hV.integrable_indicator hV.memLp_two_indicator hV.condExp_eq_zero⟩
  have hsum := integral_add (key h h').1 (key h' h).1
  rw [(key h h').2, (key h' h).2, add_zero] at hsum
  rw [← hsum]
  refine integral_congr_ae ?_
  filter_upwards [hST] with ω hω
  rcases lt_trichotomy (S ω) (T ω) with hlt | heq | hlt
  · simp [indicator, hlt, hlt.not_gt, hlt.trans_le le_top, real_inner_comm]
  · simp [indicator, heq, hω heq]
  · simp [indicator, hlt, hlt.not_gt, hlt.trans_le le_top]

/-- **Single jumps at different times are orthogonal** in `ℳ²(E)`: this holds for centered jumps at
stopping times which are almost surely different where they are finite, for instance at stopping
times with disjoint graphs (`MeasureTheory.disjoint_stochGraph_iff`). -/
theorem inner_toSquareIntegrable_eq_zero (h : IsCenteredJump S ξ 𝓕 P)
    (h' : IsCenteredJump T η 𝓕 P) (hST : ∀ᵐ ω ∂P, S ω = T ω → T ω = ⊤) :
    ⟪h.toSquareIntegrable, h'.toSquareIntegrable⟫_ℝ = 0 := by
  rw [SquareIntegrable.inner_eq_integral_inner_toL2,
    ← h.integral_inner_indicator_eq_zero h' hST]
  refine integral_congr_ae ?_
  filter_upwards [h.toL2_toSquareIntegrable, h'.toL2_toSquareIntegrable] with ω h₁ h₂
  rw [h₁, h₂]

/-- **Centered jumps are orthogonal to the martingales constant in time** in `ℳ²(E)`: a centered
jump vanishes at the initial time. -/
@[simp]
theorem inner_mk_const_eq_zero (h : IsCenteredJump S ξ 𝓕 P)
    (hη : IsAESquareIntegrable (fun _ : ι ↦ η) 𝓕 P) :
    ⟪SquareIntegrable.mk _ hη, h.toSquareIntegrable⟫_ℝ = 0 := by
  rw [real_inner_comm, SquareIntegrable.inner_mk_const _ hη ⊥]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.coeFn_toSquareIntegrable, h.ae_eq_zero_of_eq_bot] with ω hω hbot
  have hzero : singleJump S ξ ⊥ ω = 0 := by
    rcases eq_or_ne (S ω) ⊥ with hS | hS
    · rw [singleJump_of_le (hS.trans_le bot_le), hbot hS]
    · exact singleJump_of_lt (bot_lt_iff_ne_bot.2 hS)
  rw [hω ⊥, hzero, inner_zero_left, Pi.zero_apply]

end IsCenteredJump

/-- **Series of single jumps.** For a complete filtration and centered jumps at stopping times `S_n`
such that, for each pair of distinct indices `n` and `m`, almost surely `S_n` and `S_m` do not
coincide at a finite time, the series of the martingales `ξ_n 1_{[[S_n, ∞[[}` converges in `ℳ²(E)`
if and only if the sum of the second moments `E‖ξ_n 1_{S_n < ∞}‖²` is finite. -/
theorem summable_toSquareIntegrable_iff [𝓕.IsComplete P] {κ : Type*} {S : κ → Ω → WithTop ι}
    {ξ : κ → Ω → E} (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ ∀ᵐ ω ∂P, S n ω = S m ω → S m ω = ⊤) :
    Summable (fun n ↦ (h n).toSquareIntegrable) ↔
      Summable fun n ↦ ∫ ω, ‖{ω | S n ω < ⊤}.indicator (ξ n) ω‖ ^ 2 ∂P := by
  simp_rw [← (h _).norm_toSquareIntegrable_sq]
  exact summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    fun n m hnm ↦ (h n).inner_toSquareIntegrable_eq_zero (h m) (hS hnm)

/-- Let `w` be the sum in `ℳ²(E)` of a series of centered jumps at stopping times `S_n` such
that, for each pair of distinct indices `n` and `m`, almost surely `S_n` and `S_m` do not coincide
at a finite time. If `E‖ξ_n 1_{S_n < ∞}‖² ≤ b n` for every `n`, then `‖w‖² ≤ ∑ n, b n`. -/
theorem SquareIntegrable.eNorm_sq_le_tsum_of_hasSum_toSquareIntegrable
    {κ : Type*} {S : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {w : SquareIntegrable E P 𝓕}
    (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ ∀ᵐ ω ∂P, S n ω = S m ω → S m ω = ⊤)
    (hw : HasSum (fun n ↦ (h n).toSquareIntegrable) w) {b : κ → ℝ≥0∞}
    (hb : ∀ n, eLpNorm ({ω | S n ω < ⊤}.indicator (ξ n)) 2 P ^ 2 ≤ b n) :
    ‖w‖ₑ ^ 2 ≤ ∑' n, b n := by
  have hsum := hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    (fun n m hnm ↦ (h n).inner_toSquareIntegrable_eq_zero (h m) (hS hnm)) hw
  have hsq (X : SquareIntegrable E P 𝓕) : ENNReal.ofReal (‖X‖ ^ 2) = ‖X‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← hsq, ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  exact tsum_le_tsum fun n ↦ by
    simpa only [hsq, (h n).eNorm_toSquareIntegrable] using hb n

end Hilbert

end TauCeti
