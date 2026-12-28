/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.Predictable.StrictPast
public import TauCeti.Probability.Process.SingleJump.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# When a process with a single jump is a martingale

Let `S` be a stopping time and `ξ` a random variable known at time `S` such that `ξ 1_{S < ∞}` is
integrable. If the time index has a countable cofinal family, the process
`singleJump S ξ = ξ 1_{[[S, ∞[[}` is a martingale exactly when its jump cannot be anticipated in
mean from the information available strictly before `S`:

`∫_{A ∩ {s < S}} ξ 1_{S < ∞} = 0` for every time `s` and every event `A ∈ 𝓕_s`

(`MeasureTheory.martingale_singleJump_iff`). That this condition is sufficient holds for every
linearly ordered time index (`MeasureTheory.martingale_singleJump_of_forall_setIntegral_eq_zero`);
the countable cofinal family is used for the converse, to pass to the limit at infinity.

The events `A ∩ {s < S}` are those which are decided at a time when the jump has not yet happened.
Together with the events of the initial σ-algebra they generate the σ-algebra `𝓕_{S−}` of the strict
past of `S`, so a jump `ξ 1_{S < ∞}` centered given `𝓕_{S−}` gives a martingale. The criterion is
slightly weaker than this: where `S` is the initial time the process is constant in time, and it
puts no restriction on `ξ` there, whereas a jump centered given `𝓕_{S−}` vanishes almost surely
where `S` is the initial time
(`MeasureTheory.IsStoppingTime.ae_eq_zero_of_eq_bot_of_condExp_eq_zero`).

The proof identifies the process with the martingale closed by its terminal value: at a time `t` the
difference `ξ 1_{S < ∞} - ξ 1_{S ≤ t}` is `ξ 1_{t < S < ∞}`, whose integrals over the events of
`𝓕_t` are exactly the ones that the criterion requires to vanish. Hence
`ξ 1_{S ≤ t} = E[ξ 1_{S < ∞} | 𝓕_t]` (`MeasureTheory.singleJump_ae_eq_condExp`). Conversely, when
the time index has a countable cofinal family, every single-jump martingale with integrable terminal
value satisfies this identity (`MeasureTheory.Martingale.singleJump_ae_eq_condExp`).

In practice the criterion is used through a σ-algebra `m` containing all the events `A ∩ {s < S}`
and given which `ξ 1_{S < ∞}` is centered
(`MeasureTheory.martingale_singleJump_of_condExp_eq_zero`). At a deterministic time `r` it becomes
`E[ξ | 𝓕_s] = 0` for all `s < r` (`MeasureTheory.martingale_singleJump_const_iff`), and only the
predecessor of `r` matters when there is one
(`MeasureTheory.martingale_singleJump_const_iff_of_covBy`): in discrete time, a jump at time `n + 1`
must be centered given `𝓕_n`.

Multiplying a centered jump `ξ` by a random variable `η` known strictly before `S`, through a
continuous bilinear map `B`, gives a jump `B (η, ξ)` which is again centered given the strict past.
If `B (η, ξ) 1_{S ≤ t}` is integrable for every time `t`, the process `B (η, ξ) 1_{[[S, ∞[[}` is
therefore a martingale (`MeasureTheory.martingale_singleJump_bilin`). Its terminal value
`B (η, ξ) 1_{S < ∞}` need not be integrable.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, 1992.

## Provenance

The statement that a jump centered on the strict past gives a martingale follows brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: files
`BrownianMotion/GeneralTheory/MartingalePredictable.lean` and
`BrownianMotion/MartingaleStructure/PredictableJump.lean` by Rémy Degenne. No code was copied; the
proofs are written from the mathematics.
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓕 : Filtration ι mΩ} {S : Ω → WithTop ι} {ξ : Ω → E}

/-- A single-jump martingale is closed by its terminal value `ξ 1_{S < ∞}`, for every random time
`S`, as soon as this terminal value is integrable and the time index has a countable cofinal
family. -/
theorem Martingale.singleJump_ae_eq_condExp [CompleteSpace E]
    [(atTop : Filter ι).IsCountablyGenerated] (hM : Martingale (singleJump S ξ) 𝓕 μ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ) (t : ι) :
    singleJump S ξ t =ᵐ[μ] μ[{ω | S ω < ⊤}.indicator ξ | 𝓕 t] := by
  have : Nonempty ι := ⟨t⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
  -- Along the cofinal sequence `max t (u n)` the process converges to its terminal value, and its
  -- conditional expectation given `𝓕 t` does not depend on `n`.
  have hv : Tendsto (fun n ↦ max t (u n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right t (u n)) hu
  refine (hM.condExp_ae_eq le_rfl).symm.trans (tendsto_condExp_unique
    (fun _ ↦ singleJump S ξ t) (fun n ↦ singleJump S ξ (max t (u n))) _ _
    (fun _ ↦ hM.integrable t) (fun n ↦ hM.integrable _) (.of_forall fun _ ↦ tendsto_const_nhds)
    (.of_forall fun ω ↦ (tendsto_singleJump_atTop S ξ ω).comp hv)
    (fun ω ↦ ‖singleJump S ξ t ω‖) (hM.integrable t).norm
    (fun ω ↦ ‖{ω | S ω < ⊤}.indicator ξ ω‖) hint.norm (fun _ ↦ .of_forall fun _ ↦ le_rfl)
    (fun n ↦ .of_forall fun ω ↦ ?_)
    fun n ↦ (hM.condExp_ae_eq le_rfl).trans (hM.condExp_ae_eq (le_max_left t (u n))).symm)
  simpa only [singleJump_indicator_lt_top] using
    norm_singleJump_le S ({ω | S ω < ⊤}.indicator ξ) (max t (u n)) ω

section Criterion

variable [CompleteSpace E]

/-- If the jump `ξ` has zero integral over the events `A ∩ {t < S < ∞}` with `A ∈ 𝓕_t`, then the
value at time `t` of the single-jump process is the conditional expectation given `𝓕_t` of its
terminal value `ξ 1_{S < ∞}`. -/
theorem singleJump_ae_eq_condExp {t : ι} [SigmaFinite (μ.trim (𝓕.le t))] (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (h : ∀ A, MeasurableSet[𝓕 t] A →
      ∫ ω in A ∩ {ω | t < S ω}, {ω | S ω < ⊤}.indicator ξ ω ∂μ = 0) :
    singleJump S ξ t =ᵐ[μ] μ[{ω | S ω < ⊤}.indicator ξ | 𝓕 t] := by
  have hintS : Integrable (singleJump S ξ t) μ := by
    simpa only [singleJump_indicator_lt_top] using hS.integrable_singleJump hint t
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hint
    (fun _ _ _ ↦ hintS.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyAdapted_singleJump hS hξ t).aestronglyMeasurable
  rw [eq_comm, ← sub_eq_zero,
    hS.setIntegral_indicator_lt_top_sub_singleJump hint.integrableOn t, h A hA]

variable [SigmaFiniteFiltration μ 𝓕]

/-- **Sufficient condition for a single jump to be a martingale.** Let `S` be a stopping time and
`ξ` a random variable known at time `S` such that `ξ 1_{S < ∞}` is integrable. If `ξ 1_{S < ∞}` has
zero integral over every event `A ∩ {s < S}` with `A ∈ 𝓕_s`, then `ξ 1_{[[S, ∞[[}` is a martingale.
The time index is any linear order. See `martingale_singleJump_iff` for the converse. -/
theorem martingale_singleJump_of_forall_setIntegral_eq_zero (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (h : ∀ s A, MeasurableSet[𝓕 s] A →
      ∫ ω in A ∩ {ω | s < S ω}, {ω | S ω < ⊤}.indicator ξ ω ∂μ = 0) :
    Martingale (singleJump S ξ) 𝓕 μ :=
  (martingale_condExp _ 𝓕 μ).congr (stronglyAdapted_singleJump hS hξ) fun s ↦
    (singleJump_ae_eq_condExp hS hξ hint (h s)).symm

/-- **A single jump with zero conditional mean is a martingale.** Let `S` be a stopping time and `ξ`
a random variable known at time `S` such that `ξ 1_{S < ∞}` is integrable. If `ξ 1_{S < ∞}` has zero
conditional expectation given a σ-algebra `m` that contains the events `A ∩ {s < S}` with
`A ∈ 𝓕_s`, then `ξ 1_{[[S, ∞[[}` is a martingale. The smallest interesting `m` is the strict past
of `S`. -/
theorem martingale_singleJump_of_condExp_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)] (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hpast : ∀ s A, MeasurableSet[𝓕 s] A → MeasurableSet[m] (A ∩ {ω | s < S ω}))
    (h : μ[{ω | S ω < ⊤}.indicator ξ | m] =ᵐ[μ] 0) : Martingale (singleJump S ξ) 𝓕 μ := by
  refine martingale_singleJump_of_forall_setIntegral_eq_zero hS hξ hint fun s A hA ↦ ?_
  rw [← setIntegral_condExp hm hint (hpast s A hA), integral_eq_zero_of_ae (ae_restrict_of_ae h)]

variable [(atTop : Filter ι).IsCountablyGenerated]

/-- **Martingale criterion for a single jump.** Suppose that the time index has a countable cofinal
family. Let `S` be a stopping time and `ξ` a random variable known at time `S` such that
`ξ 1_{S < ∞}` is integrable. The process `ξ 1_{[[S, ∞[[}` is a martingale if and only if
`ξ 1_{S < ∞}` has zero integral over every event `A ∩ {s < S}` with `A ∈ 𝓕_s`. -/
theorem martingale_singleJump_iff (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ) :
    Martingale (singleJump S ξ) 𝓕 μ ↔ ∀ s A, MeasurableSet[𝓕 s] A →
      ∫ ω in A ∩ {ω | s < S ω}, {ω | S ω < ⊤}.indicator ξ ω ∂μ = 0 := by
  refine ⟨fun hM s A hA ↦ ?_, martingale_singleJump_of_forall_setIntegral_eq_zero hS hξ hint⟩
  rw [← hS.setIntegral_indicator_lt_top_sub_singleJump hint.integrableOn s, sub_eq_zero,
    ← setIntegral_condExp (𝓕.le s) hint hA]
  exact integral_congr_ae (ae_restrict_of_ae (hM.singleJump_ae_eq_condExp hint s).symm)

end Criterion

/-- **A centered jump vanishes at the initial time.** Let `ξ` be known at the stopping time `S`,
with `ξ 1_{S < ∞}` integrable and centered given the strict past of `S`. Then `ξ = 0` almost surely
on `{S = ⊥}`: there `ξ` is known at the initial time, which belongs to the strict past. -/
theorem IsStoppingTime.ae_eq_zero_of_eq_bot_of_condExp_eq_zero [OrderBot ι] [CompleteSpace E]
    [SigmaFinite (μ.trim (𝓕.le ⊥))] (hS : IsStoppingTime 𝓕 S)
    (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, S ω = ⊥ → ξ ω = 0 := by
  have := sigmaFiniteTrim_mono (μ := μ) hS.leftMeasurableSpace_le_ambient
    (𝓕.bot_le_leftMeasurableSpace S)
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

/-- **Transform of a centered jump.** Let `S` be a stopping time and `ξ` a random variable known at
time `S`, with `ξ 1_{S < ∞}` integrable and centered given the strict past of `S`. If `η 1_{S < ∞}`
is known strictly before `S`, then `B (η, ξ) 1_{[[S, ∞[[}` is a martingale, provided its value
`B (η, ξ) 1_{S ≤ t}` at every time `t` is integrable; the terminal value `B (η, ξ) 1_{S < ∞}` need
not be. For example `η` can be the value at `S` of a predictable process
(`MeasureTheory.IsStronglyPredictable.stronglyMeasurable_indicator_stoppedValue_left`). -/
theorem martingale_singleJump_bilin [OrderBot ι] [SigmaFiniteFiltration μ 𝓕] [CompleteSpace E]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {η : Ω → F} (B : F →L[ℝ] E →L[ℝ] G)
    (hS : IsStoppingTime 𝓕 S) (hξ : StronglyMeasurable[hS.measurableSpace] ξ)
    (hη : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω < ⊤}.indicator η))
    (hξint : Integrable ({ω | S ω < ⊤}.indicator ξ) μ)
    (hint : ∀ t, Integrable (singleJump S (fun ω ↦ B (η ω) (ξ ω)) t) μ)
    (hcond : μ[{ω | S ω < ⊤}.indicator ξ | 𝓕.leftMeasurableSpace S] =ᵐ[μ] 0) :
    Martingale (singleJump S fun ω ↦ B (η ω) (ξ ω)) 𝓕 μ := by
  have := sigmaFiniteTrim_mono (μ := μ) hS.leftMeasurableSpace_le_ambient
    (𝓕.bot_le_leftMeasurableSpace S)
  -- Up to time `t` the process does not change if `η` is replaced by `η 1_{S ≤ t}`, which is still
  -- known strictly before `S`, and for which the terminal value is integrable.
  have he {s t : ι} (hst : s ≤ t) :
      singleJump S (fun ω ↦ B ({ω | S ω ≤ t}.indicator η ω) (ξ ω)) s =
        singleJump S (fun ω ↦ B (η ω) (ξ ω)) s := by
    ext ω
    by_cases h : S ω ≤ s
    · simp [h, h.trans (WithTop.coe_le_coe.2 hst)]
    · simp [h]
  have hM (t : ι) :
      Martingale (singleJump S fun ω ↦ B ({ω | S ω ≤ t}.indicator η ω) (ξ ω)) 𝓕 μ := by
    have hsub : {ω | S ω ≤ t} ⊆ {ω | S ω < ⊤} := fun ω hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top t)
    have hηt : StronglyMeasurable[𝓕.leftMeasurableSpace S] ({ω | S ω ≤ t}.indicator η) := by
      have hm : MeasurableSet[𝓕.leftMeasurableSpace S] {ω | S ω ≤ t} := by
        simpa only [compl_ofPred, not_lt] using
          (𝓕.measurableSet_leftMeasurableSpace_const_lt S t).compl
      simpa only [indicator_indicator, inter_eq_left.2 hsub] using hη.indicator hm
    have hi : ({ω | S ω < ⊤}.indicator fun ω ↦ B ({ω | S ω ≤ t}.indicator η ω) (ξ ω)) =
        singleJump S (fun ω ↦ B (η ω) (ξ ω)) t := by
      ext ω
      by_cases h : S ω ≤ t
      · simp [h, h.trans_lt (WithTop.coe_lt_top t)]
      · simp [h]
    have hintt := hi ▸ hint t
    refine martingale_singleJump_of_condExp_eq_zero hS.leftMeasurableSpace_le_ambient hS
      (B.continuous₂.comp_stronglyMeasurable ((hηt.mono hS.leftMeasurableSpace_le).prodMk hξ))
      hintt (fun s A hA ↦ Filtration.measurableSet_leftMeasurableSpace_inter_const_lt hA) ?_
    refine TauCeti.MeasureTheory.condExp_indicator_bilin_eq_zero_of_condExp_eq_zero B
      ?_ hintt hξint hcond
    rw [indicator_indicator, inter_eq_right.2 hsub]
    exact hηt.aestronglyMeasurable
  refine ⟨fun t ↦ he le_rfl ▸ (hM t).stronglyAdapted t, fun {s t} hst ↦ ?_⟩
  simpa only [he le_rfl, he hst] using (hM t).condExp_ae_eq hst

section Deterministic

variable {r : ι} [SigmaFinite (μ.trim (𝓕.le r))]

/-- **A single jump at a deterministic time.** For an integrable `ξ` known at time `r`, the process
which jumps from `0` to `ξ` at time `r` is a martingale if and only if `ξ` has zero conditional
expectation given `𝓕_s` for every `s < r`. -/
theorem martingale_singleJump_const_iff (hξ : StronglyMeasurable[𝓕 r] ξ) (hint : Integrable ξ μ) :
    Martingale (singleJump (fun _ ↦ (r : WithTop ι)) ξ) 𝓕 μ ↔ ∀ s < r, μ[ξ | 𝓕 s] =ᵐ[μ] 0 := by
  have hr : IsStoppingTime 𝓕 fun _ ↦ (r : WithTop ι) := isStoppingTime_const 𝓕 r
  have hge {t : ι} (ht : r ≤ t) : singleJump (fun _ ↦ (r : WithTop ι)) ξ t = ξ :=
    funext fun _ ↦ singleJump_of_le (WithTop.coe_le_coe.2 ht)
  have hlt {t : ι} (ht : t < r) : singleJump (fun _ ↦ (r : WithTop ι)) ξ t = 0 :=
    funext fun _ ↦ singleJump_of_lt (WithTop.coe_lt_coe.2 ht)
  refine ⟨fun hM s hs ↦ ?_, fun h ↦
    ⟨stronglyAdapted_singleJump hr (by rwa [IsStoppingTime.measurableSpace_const]),
      fun {s t} hst ↦ ?_⟩⟩
  · simpa only [hge le_rfl, hlt hs] using hM.condExp_ae_eq hs.le
  · rcases lt_or_ge t r with ht | ht
    · rw [hlt ht, hlt (hst.trans_lt ht), condExp_zero]
    · rcases lt_or_ge s r with hs | hs
      · simpa only [hge ht, hlt hs] using h s hs
      · have := sigmaFiniteTrim_mono (μ := μ) (𝓕.le s) (𝓕.mono hs)
        rw [hge ht, hge hs,
          condExp_of_stronglyMeasurable (𝓕.le s) (hξ.mono (𝓕.mono hs)) hint]

/-- Let `r` be a deterministic time with an immediate predecessor `q`. For an integrable `ξ` known
at time `r`, the process which jumps from `0` to `ξ` at time `r` is a martingale if and only if `ξ`
has zero conditional expectation given `𝓕_q`. In discrete time, a jump at time `n + 1` has to be
centered given `𝓕_n`. -/
theorem martingale_singleJump_const_iff_of_covBy [CompleteSpace E] {q : ι} (hqr : q ⋖ r)
    (hξ : StronglyMeasurable[𝓕 r] ξ) (hint : Integrable ξ μ) :
    Martingale (singleJump (fun _ ↦ (r : WithTop ι)) ξ) 𝓕 μ ↔ μ[ξ | 𝓕 q] =ᵐ[μ] 0 := by
  rw [martingale_singleJump_const_iff hξ hint]
  refine ⟨fun h ↦ h q hqr.lt, fun h s hs ↦ ?_⟩
  have hsq : s ≤ q := hqr.le_of_lt hs
  by_cases hσ : SigmaFinite (μ.trim (𝓕.le s))
  swap; · rw [condExp_of_not_sigmaFinite _ hσ]
  have := sigmaFiniteTrim_mono (μ := μ) (𝓕.le q) (𝓕.mono hsq)
  calc μ[ξ | 𝓕 s] =ᵐ[μ] μ[μ[ξ | 𝓕 q] | 𝓕 s] :=
        (condExp_condExp_of_le (𝓕.mono hsq) (𝓕.le q)).symm
    _ =ᵐ[μ] μ[(0 : Ω → E) | 𝓕 s] := condExp_congr_ae h
    _ = 0 := condExp_zero

end Deterministic

end MeasureTheory
