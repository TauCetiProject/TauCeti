/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Convergence
-- Non-public: `AntitoneLimit` supplies the a.e.-limit-existence lemma, and the generic
-- `AEStronglyMeasurable` / `ConditionalExpectation` helpers the `⨅`-measurability and L¹-continuity
-- steps, `DominatedConvergence` the cut-off step on a σ-finite tail, `AtTopBot.Group` the passage
-- from `ℤ` to `ℕ` time, and `Filtration.RightCont` and `Order.LeftRight` the sequences of times
-- decreasing to a given time, and `L1Space.Integrable` and `Bochner.Fatou` the `L¹` bound and the
-- integrable limit of a nonnegative supermartingale — all used only in proofs, so they are not
-- re-exported through the flagship path.
import TauCeti.Probability.Martingale.AntitoneLimit
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Order.Filter.AtTopBot.MonotoneSeq
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Topology.Order.LeftRight
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Martingale convergence theorems

Lévy's downward theorem for conditional expectations along a decreasing filtration, the `Lᵖ`
forms of Lévy's upward and downward theorems for functions with values in a real Banach space, and
the almost everywhere form of Lévy's upward theorem for such functions on filtrations on whose
levels the measure is σ-finite. A nonnegative supermartingale on a finite measure space converges
almost everywhere to an integrable limit.

This is the flagship of the reverse-martingale infrastructure: the finite-horizon reversal
(`Martingale/Reverse.lean`), the pathwise crossing adapters (`Martingale/Crossings/`), the
reverse-martingale upcrossing bound (`Crossings/Bounds.lean`), and the antitone-limit existence
result (`Martingale/AntitoneLimit.lean`) all feed into `tendsto_ae_condExp_iInf`.

## Main results

- `tendsto_ae_condExp_iInf`: Lévy's downward theorem — for antitone `𝔽` such that `μ` is
  σ-finite on the tail σ-algebra `⨅ n, 𝔽 n`, the sequence `μ[f | 𝔽 n]` converges a.e. to
  `μ[f | ⨅ n, 𝔽 n]` (the reverse-martingale limit), spelled in the Mathlib convergence-API
  grammar (conclusion-first). The measure itself may be infinite.
- `tendsto_eLpNorm_condExp_iInf`: the L¹ form of the same theorem — the convergence also holds in
  `L¹`, i.e. `eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ → 0`, the form most downstream
  analytic uses want; it mirrors Mathlib's upward `MeasureTheory.tendsto_eLpNorm_condExp`.
- `MemLp.tendsto_eLpNorm_condExp_iInf`: the `Lᵖ` form — for `f ∈ Lᵖ` with values in a real
  Banach space and `1 ≤ p < ∞`, the convergence holds in `Lᵖ`, again under σ-finiteness of the
  tail σ-algebra only.
- `MemLp.exists_seq_tendsto_eLpNorm_condExp_rightCont`: let `T` be a set of times accumulating at
  `t` from the right, such that the neighbourhoods of `t` from the right along `T` are countably
  generated (e.g. `T` countable). If `μ` is σ-finite on the right-continuation at `t` of the
  filtration, then along some strictly decreasing sequence of times of `T` tending to `t`, the
  conditional expectations of `f ∈ Lᵖ` with values in a real Banach space, `1 ≤ p < ∞`, converge in
  `Lᵖ` to its conditional expectation on this right-continuation.
- `Martingale.ae_tendsto_condExp_iInf` and `Martingale.tendsto_eLpNorm_sub_condExp_iInf`: the
  backward convergence of a martingale indexed by `ℤ` as time tends to `-∞`, almost everywhere for
  real martingales and in `Lᵖ`, `1 ≤ p < ∞`, for martingales with values in a real Banach space.
  The limit is the conditional expectation of any level on the tail σ-algebra `⨅ j, F j`.
- `MemLp.tendsto_eLpNorm_condExp`: Lévy's upward theorem in `Lᵖ` — on a finite measure space, for a
  filtration `ℱ` indexed by a preorder on which `atTop` is countably generated and `f ∈ Lᵖ` with
  values in a real Banach space and `p < ∞`, `μ[f | ℱ i]` converges in `Lᵖ` to `μ[f | ⨆ i, ℱ i]`,
  upgrading Mathlib's real `L¹` form `MeasureTheory.tendsto_eLpNorm_condExp`, which is indexed by
  `ℕ`.
  Both `Lᵖ` forms reduce to the real `L¹` forms by approximating `f` with simple functions.
- `tendsto_ae_condExp_iSup`: Lévy's upward theorem almost everywhere — for a filtration `ℱ` on
  whose levels `μ` is σ-finite and every `f` with values in a real Banach space, `μ[f | ℱ n]`
  converges almost everywhere to `μ[f | ⨆ n, ℱ n]`, upgrading Mathlib's real, finite-measure
  `MeasureTheory.tendsto_ae_condExp`.
- `tendsto_ae_condExp_of_tendsto`: the almost everywhere analogue of the reduction below — if
  `μ[g | 𝔽 n] → μ[g | m]` almost everywhere for every real `g`, then the same holds for every `f`
  with values in a real Banach space. Conditional Jensen bounds the error of a simple
  approximation `g` by `μ[‖f - g‖ | 𝔽 n]`, to which the real hypothesis applies.
- `MemLp.tendsto_eLpNorm_condExp_of_tendsto`: this common reduction, for any sequence of
  sub-σ-algebras `𝔽 n` and limit `m` — if `μ[g | 𝔽 n] → μ[g | m]` in `L¹` for every real `g`,
  then `μ[f | 𝔽 n] → μ[f | m]` in `Lᵖ` for every `f ∈ Lᵖ` with values in a real Banach space and
  `p < ∞`. An indicator `𝟙_s c` reduces to the real indicator of `s`, and its bounded step
  `tendsto_eLpNorm_condExp_of_ae_bdd` upgrades `L¹` convergence to `Lᵖ` convergence, for `p < ∞`,
  for an essentially bounded real function.
- `tendsto_ae_condExp_iSup_int`: the almost everywhere form of Lévy's upward theorem for a
  filtration `ℱ` indexed by `ℤ`, as `j → +∞`.
- `exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf`: asymptotic
  independence along a decreasing filtration with `μ`-trivial intersection — for a measurable
  `A` and `ε > 0`, some `n` has `|μ (A ∩ B) - μ A * μ B| ≤ ε` for every `𝔽 n`-measurable `B`.
- `measure_inter_eq_mul_of_forall_zero_or_one_iInf`: factorization along a decreasing filtration
  with `μ`-trivial intersection — if `B' n` is `𝔽 n`-measurable with `μ (B' n)` and `μ (A ∩ B' n)`
  independent of `n`, then `μ (A ∩ B) = μ A * μ B`.
- `condExp_inter_ae_eq_mul_iInf`: the conditional form of this factorization, for an arbitrary
  tail — if the tail-conditional expectations of the indicators of `B' n` and `A ∩ B' n` do not
  depend on `n`, then the corresponding conditional expectations for `A` and `B` factorize.
- `Supermartingale.exists_integrable_ae_tendsto_of_nonneg`: on a finite measure space, a real
  supermartingale `f` indexed by `ℕ` with almost everywhere nonnegative values converges almost
  everywhere to an integrable function of integral at most `∫ f 0`.

## References

* Kallenberg, *Probabilistic Symmetries and Invariance Principles* (2005), Section 1
* Durrett, *Probability: Theory and Examples* (2019), Section 5.5
* Williams, *Probability with Martingales* (1991), Theorem 12.12
* Hytönen, van Neerven, Veraar, Weis, *Analysis in Banach Spaces, Volume I* (2016), Section 3.3

The downward theorems are adapted from `cameronfreer/exchangeability`
(`Probability/Martingale/Convergence.lean`, pin `e0532e59ceff23edab44dda9ab0655debbc9cc22`). The
filtration factorization adapts the private Lévy-downward factorization step of
`Graphon/RelRestrictionIndependence.lean` in `cameronfreer/graphon` (Apache 2.0) at commit
`175911f9d2e053f2a33d966658dfce0e4ae2811d`.
-/

public section

noncomputable section

open MeasureTheory Filter

open scoped Topology ENNReal ProbabilityTheory

open TauCeti.MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- **Identification of the reverse-martingale limit.** If `μ[f | 𝔽 n]` converges to `Xlim` both
almost everywhere and in `L¹`, along an antitone filtration, then `Xlim` is the conditional
expectation of `f` on the tail σ-algebra `⨅ n, 𝔽 n`.

The proof uses the a.e. convergence to make `Xlim` measurable for `⨅ n, 𝔽 n`, and the `L¹`
convergence to transport the tower property `μ[μ[f | 𝔽 n] | ⨅ n, 𝔽 n] =ᵐ μ[f | ⨅ n, 𝔽 n]` to the
limit. -/
private lemma condExp_iInf_ae_eq_of_tendsto_ae_of_tendsto_eLpNorm
    [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω} {f Xlim : Ω → ℝ} (h_filtration : Antitone 𝔽)
    (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω)) (hXlimint : Integrable Xlim μ)
    (h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (Xlim ω)))
    (hL1_conv : Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - Xlim) 1 μ) atTop (𝓝 0)) :
    μ[f | ⨅ n, 𝔽 n] =ᵐ[μ] Xlim := by
  -- Antitonicity upgrades measurability at index `0` to every index.
  have h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω) :=
    fun n => (h_filtration (Nat.zero_le n)).trans h_le0
  -- `Xlim` is `AEStronglyMeasurable[⨅ n, 𝔽 n]` (a.e. limit of `𝔽 n`-strongly-measurable functions).
  have hXlim_iInf_meas : AEStronglyMeasurable[⨅ n, 𝔽 n] Xlim μ :=
    aestronglyMeasurable_iInf_of_tendsto_ae_antitone h_filtration
      (fun n => stronglyMeasurable_condExp.aestronglyMeasurable) h_tendsto
  -- We work with the raw `⨅ n, 𝔽 n` rather than a `set` alias: a local of type
  -- `MeasurableSpace Ω` shadows the ambient σ-algebra during the instance synthesis triggered by
  -- the L¹-continuity call below.
  have h_tower : ∀ n, μ[μ[f | 𝔽 n] | ⨅ n, 𝔽 n] =ᵐ[μ] μ[f | ⨅ n, 𝔽 n] :=
    fun n => condExp_condExp_of_le (iInf_le 𝔽 n) (h_le n)
  have hiInf_le : (⨅ n, 𝔽 n) ≤ (inferInstance : MeasurableSpace Ω) :=
    le_trans (iInf_le 𝔽 0) (h_le 0)
  have hL1_conv' : Tendsto (fun n => eLpNorm (Xlim - μ[f | 𝔽 n]) 1 μ) atTop (𝓝 0) := by
    simpa [eLpNorm_sub_comm] using hL1_conv
  -- L¹-continuity of conditional expectation carries the tower property to the limit.
  have hCE_eqY : μ[Xlim | ⨅ n, 𝔽 n] =ᵐ[μ] μ[f | ⨅ n, 𝔽 n] :=
    condExp_ae_eq_of_forall_condExp_ae_eq_of_tendsto_eLpNorm hXlimint
      (fun _ => integrable_condExp) h_tower hL1_conv'
  have hXlim_condExp_self : μ[Xlim | ⨅ n, 𝔽 n] =ᵐ[μ] Xlim :=
    condExp_of_aestronglyMeasurable' hiInf_le hXlim_iInf_meas hXlimint
  exact hCE_eqY.symm.trans hXlim_condExp_self

/-- Lévy's downward theorem, proving the almost-everywhere and `L¹` forms together.

The `L¹` convergence is not an afterthought of the a.e. convergence: the Vitali step that upgrades
a.e. convergence of the uniformly integrable family `μ[f | 𝔽ₙ]` to `L¹` convergence is what
identifies the a.e. limit as `μ[f | ⨅ₙ 𝔽ₙ]` in the first place. Proving the two conclusions in one
pass avoids running that step twice. This is the finite-measure case; the public
`tendsto_ae_condExp_iInf` and `tendsto_eLpNorm_condExp_iInf` extend its two conclusions to a
measure that is σ-finite on the tail σ-algebra by restricting to tail sets of finite measure. -/
private theorem tendsto_ae_and_eLpNorm_condExp_iInf [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω)) (f : Ω → ℝ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω)
        atTop
        (𝓝 (μ[f | ⨅ n, 𝔽 n] ω))) ∧
      Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ) atTop (𝓝 0) := by
  classical
  -- No integrability hypothesis is needed: `condExp` vanishes on non-integrable arguments, so
  -- every term of both sequences is `0` and both conclusions are trivial there.
  by_cases h_f_int : Integrable f μ
  swap
  · simp [condExp_of_not_integrable h_f_int]
  -- Only `𝔽 0 ≤ m₀` is assumed; antitonicity upgrades it to `𝔽 n ≤ m₀` for every `n`.
  have h_le : ∀ n, 𝔽 n ≤ (inferInstance : MeasurableSpace Ω) :=
    fun n => (h_filtration (Nat.zero_le n)).trans h_le0
  -- We follow the upcrossing-inequality route rather than reindexing by `ℕᵒᵈ`: for antitone `𝔽`,
  -- `⨆ i : ℕᵒᵈ, 𝔽 i.ofDual = 𝔽 0`, so dualising and applying Lévy's *upward* theorem would converge
  -- to the wrong limit `μ[f | 𝔽 0]` instead of `μ[f | ⨅ n, 𝔽 n]`.
  -- 1) A.s. limit `Xlim` exists (upcrossing bounds on the time-reversed martingales).
  obtain ⟨Xlim, hXlimint, h_tendsto⟩ :=
    exists_integrable_tendsto_ae_condExp_of_antitone (μ := μ) h_filtration h_le f h_f_int
  -- 2) Uniform integrability upgrades a.e. convergence to `L¹` convergence (Vitali).
  have hUI : UniformIntegrable (fun n => μ[f | 𝔽 n]) 1 μ := h_f_int.uniformIntegrable_condExp h_le
  have hL1_conv : Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - Xlim) 1 μ) atTop (𝓝 0) := by
    apply tendsto_Lp_finite_of_tendsto_ae (hp := le_refl 1) (hp' := ENNReal.one_ne_top)
    · intro n; exact integrable_condExp.aestronglyMeasurable
    · exact memLp_one_iff_integrable.2 hXlimint
    · exact hUI.unifIntegrable
    · exact h_tendsto
  -- 3) Identify the a.e. limit as the conditional expectation on the tail σ-algebra.
  have hXlim_eq : μ[f | ⨅ n, 𝔽 n] =ᵐ[μ] Xlim :=
    condExp_iInf_ae_eq_of_tendsto_ae_of_tendsto_eLpNorm h_filtration h_le0 hXlimint
      h_tendsto hL1_conv
  refine ⟨?_, ?_⟩
  · -- Combine `h_tendsto : μ[f | 𝔽 n] → Xlim` with `hXlim_eq : μ[f | ⨅ n, 𝔽 n] =ᵐ Xlim`.
    filter_upwards [h_tendsto, hXlim_eq] with ω h_tend h_eq
    rw [h_eq]
    exact h_tend
  · -- Transport the L¹ convergence `μ[f | 𝔽 n] → Xlim` along `hXlim_eq`.
    have h_eLp : ∀ n, eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ
        = eLpNorm (μ[f | 𝔽 n] - Xlim) 1 μ := fun n =>
      eLpNorm_congr_ae (by filter_upwards [hXlim_eq] with ω h_eq using by simp [h_eq])
    simpa only [h_eLp] using hL1_conv

/-- **Localization to a tail set.** On a set `s` of the tail σ-algebra `⨅ₙ 𝔽ₙ` of a decreasing
filtration on which `μ` is σ-finite, the conditional expectations for `μ` on every level `𝔽ₙ` and
on the tail agree almost everywhere on `s` with those for the restriction `μ.restrict s`. -/
private lemma condExp_restrict_ae_eq_restrict_of_antitone {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}
    (hfi : Integrable f μ) {s : Set Ω} (hs : MeasurableSet[⨅ n, 𝔽 n] s) :
    (∀ n, (μ.restrict s)[f | 𝔽 n] =ᵐ[μ.restrict s] μ[f | 𝔽 n]) ∧
      (μ.restrict s)[f | ⨅ n, 𝔽 n] =ᵐ[μ.restrict s] μ[f | ⨅ n, 𝔽 n] := by
  have h_le (n : ℕ) : 𝔽 n ≤ mΩ := (h_filtration (Nat.zero_le n)).trans h_le0
  have (n : ℕ) : SigmaFinite (μ.trim (h_le n)) := sigmaFiniteTrim_mono (h_le n) (iInf_le 𝔽 n)
  exact ⟨fun n => condExp_restrict_ae_eq_restrict (h_le n) (iInf_le 𝔽 n _ hs) hfi,
    condExp_restrict_ae_eq_restrict _ hs hfi⟩

/-- **Conditional expectation converges along a decreasing filtration (Lévy's downward theorem).**

For a decreasing filtration `𝔽ₙ` such that `μ` is σ-finite on the tail σ-algebra `⨅ₙ 𝔽ₙ`, the
sequence `μ[f | 𝔽ₙ]` converges almost everywhere to `μ[f | ⨅ₙ 𝔽ₙ]` — the reverse-martingale
(Lévy downward) limit. The measure `μ` itself may be infinite; a finite measure is σ-finite on
every sub-σ-algebra. As in Mathlib's upward `MeasureTheory.tendsto_ae_condExp`, no integrability
hypothesis is needed: `condExp` vanishes on non-integrable arguments, so the statement is trivial
there. -/
theorem tendsto_ae_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω} (h_filtration : Antitone 𝔽)
    (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))] (f : Ω → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => μ[f | 𝔽 n] ω)
      atTop
      (𝓝 (μ[f | ⨅ n, 𝔽 n] ω)) := by
  by_cases hfi : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hfi]
    exact ae_of_all _ fun _ => tendsto_const_nhds
  have hle : ⨅ n, 𝔽 n ≤ mΩ := (iInf_le 𝔽 0).trans h_le0
  -- Cover the space by tail sets of finite measure. On each of them, the conditional expectations
  -- for `μ` are those for the finite restriction of `μ`, to which the finite case applies.
  set S := spanningSets (μ.trim hle)
  have hS (i : ℕ) : MeasurableSet[⨅ n, 𝔽 n] (S i) := measurableSet_spanningSets _ i
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ i, S i),
      Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (μ[f | ⨅ n, 𝔽 n] ω)) by
    rwa [iUnion_spanningSets, Measure.restrict_univ] at h
  refine (ae_restrict_iUnion_iff _ _).2 fun i => ?_
  obtain ⟨hn, hlim⟩ := condExp_restrict_ae_eq_restrict_of_antitone h_filtration h_le0 hfi (hS i)
  filter_upwards [(tendsto_ae_and_eLpNorm_condExp_iInf (μ := μ.restrict (S i)) h_filtration
      h_le0 f).1, ae_all_iff.2 hn, hlim] with ω hω hn hlim
  simpa only [← hn, ← hlim] using hω

/-- `Lᵖ` convergence of the conditional expectations of an essentially bounded function, for
`p < ∞`, given their convergence in `L¹`. -/
theorem tendsto_eLpNorm_condExp_of_ae_bdd [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω} {p : ℝ≥0∞} (hp' : p ≠ ∞)
    {g : Ω → ℝ} {R : ℝ} (hR : ∀ᵐ ω ∂μ, |g ω| ≤ R)
    (h_L1 : Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  rcases le_total p 1 with hp1 | hp
  · exact MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le hp1 h_L1
  -- The conditional expectations of `g` inherit its essential bound, so they are uniformly
  -- integrable in `Lᵖ`, and Vitali's theorem upgrades the convergence in measure, which follows
  -- from the `L¹` convergence, to `Lᵖ` convergence.
  refine tendsto_Lp_finite_of_tendstoInMeasure hp hp'
    (fun _ => integrable_condExp.aestronglyMeasurable)
    (MemLp.of_bound integrable_condExp.aestronglyMeasurable R ?_) ?_
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h_L1)
  · simpa only [Real.norm_eq_abs] using ae_bdd_abs_condExp_of_ae_bdd_abs hR
  -- Above the level `R + 1` every `μ[g | 𝔽 n]` vanishes a.e., which is uniform integrability.
  refine unifIntegrable_of hp hp' (fun _ => integrable_condExp.aestronglyMeasurable)
    fun ε _ => ⟨R.toNNReal + 1, fun n => ?_⟩
  have h_zero : {ω | R.toNNReal + 1 ≤ ‖(μ[g | 𝔽 n]) ω‖₊}.indicator (μ[g | 𝔽 n]) =ᵐ[μ] 0 := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := 𝔽 n) hR] with ω hω
    refine Set.indicator_of_notMem (fun h => ?_) _
    have h' : (R.toNNReal : ℝ) + 1 ≤ |(μ[g | 𝔽 n]) ω| := by
      simpa [← NNReal.coe_le_coe, Real.norm_eq_abs] using h
    linarith [Real.le_coe_toNNReal R]
  simp [eLpNorm_congr_ae h_zero]

/-- `Lᵖ` convergence of the conditional expectations of a simple function with values in a real
Banach space, for `1 ≤ p < ∞`, given the `L¹` convergence of those of every real function. -/
private theorem tendsto_eLpNorm_condExp_simpleFunc_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (g : @SimpleFunc Ω mΩ E) :
    Tendsto (fun n => eLpNorm (μ[⇑g | 𝔽 n] - μ[⇑g | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    -- The indicator of `s` with value `c` is the real indicator of `s` times `c`, and conditional
    -- expectation commutes with the bounded linear map `a ↦ a • c`. The real indicator is
    -- bounded, so its conditional expectations converge in `Lᵖ`.
    set φ : Ω → ℝ := s.indicator fun _ => 1
    set T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
    have hφ : Integrable φ μ := (integrable_const 1).indicator hs
    have hφ_bdd : ∀ᵐ ω ∂μ, |φ ω| ≤ 1 := ae_of_all _ fun ω => by
      by_cases hω : ω ∈ s <;> simp [φ, hω]
    have hTφ : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) =
        T ∘ φ := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [φ, T, hω]
    have hlim := ENNReal.Tendsto.const_mul (a := (‖c‖₊ : ℝ≥0∞))
      (tendsto_eLpNorm_condExp_of_ae_bdd hp hφ_bdd (h_L1 φ)) (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [hTφ]
    refine (eLpNorm_congr_ae ((T.comp_condExp_comm (m := 𝔽 n) hφ).symm.sub
      (T.comp_condExp_comm (m := m) hφ).symm)).le.trans ?_
    have hm : AEStronglyMeasurable (T ∘ μ[φ | 𝔽 n] - T ∘ μ[φ | m]) μ :=
      (T.continuous.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable).sub
        (T.continuous.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun ω => ?_) p).trans_eq
      (ENNReal.smul_def _ _)
    simp [T, ← sub_smul, nnNorm_smul, mul_comm]
  | @add f g _ hf hg =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf.add hg) (fun _ => zero_le) fun n => ?_
    have hfi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) f
    have hgi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) g
    have h_split : μ[⇑(f + g) | 𝔽 n] - μ[⇑(f + g) | m] =ᵐ[μ]
        (μ[⇑f | 𝔽 n] - μ[⇑f | m]) + (μ[⇑g | 𝔽 n] - μ[⇑g | m]) := by
      rw [FunLike.coe_add]
      filter_upwards [condExp_add hfi hgi (𝔽 n), condExp_add hfi hgi m] with ω h₁ h₂
      simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
      abel
    rw [eLpNorm_congr_ae h_split]
    exact eLpNorm_add_le hp1

/-- The case `1 ≤ p` of `MemLp.tendsto_eLpNorm_condExp_of_tendsto`. -/
private theorem tendsto_eLpNorm_condExp_of_tendsto_of_one_le [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- Approximate `f` by a simple function `g` up to `ε / 3`. The simple case handles `g`, and
  -- `μ[· | m]` contracts the `Lᵖ` seminorm, so `f - g` contributes at most `ε / 3` at each of the
  -- two levels.
  have hfi : Integrable f μ := hf.integrable hp1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, -⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp hε3.ne'
  have hgi : Integrable g μ := SimpleFunc.integrable_of_isFiniteMeasure g
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_condExp_simpleFunc_of_tendsto h_L1 hp1 hp g) (ε / 3) hε3] with n hn
  have h_split : μ[f | 𝔽 n] - μ[f | m] =ᵐ[μ]
      (μ[⇑g | 𝔽 n] - μ[⇑g | m]) + (μ[f - ⇑g | 𝔽 n] - μ[f - ⇑g | m]) := by
    filter_upwards [condExp_sub hfi hgi (𝔽 n), condExp_sub hfi hgi m] with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
    abel
  have h_fg : ∀ m' : MeasurableSpace Ω, eLpNorm (μ[f - ⇑g | m']) p μ ≤ ε / 3 := fun m' =>
    (eLpNorm_condExp_le_eLpNorm _ hp1).trans hfg.le
  calc eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ
      ≤ eLpNorm (μ[⇑g | 𝔽 n] - μ[⇑g | m]) p μ
          + (eLpNorm (μ[f - ⇑g | 𝔽 n]) p μ + eLpNorm (μ[f - ⇑g | m]) p μ) := by
        rw [eLpNorm_congr_ae h_split]
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_sub_le hp1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_fg
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- `Lᵖ` convergence of conditional expectations from their convergence in `L¹`: if, for every
real function `g`, `μ[g | 𝔽 n]` converges to `μ[g | m]` in `L¹`, then for a finite exponent `p`
and every `f ∈ Lᵖ` with values in a real Banach space the convergence holds in `Lᵖ`. This is the
common step of Lévy's upward and downward theorems in `Lᵖ`. -/
theorem MemLp.tendsto_eLpNorm_condExp_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ) atTop (𝓝 0) := by
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp [condExp_of_not_integrable hfi]
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- For `p ≤ 1` the `L¹` convergence suffices.
  rcases le_total p 1 with hp1 | hp1
  · exact MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le hp1
      (tendsto_eLpNorm_condExp_of_tendsto_of_one_le h_L1 le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 hfi))
  · exact tendsto_eLpNorm_condExp_of_tendsto_of_one_le h_L1 hp1 hp hf

/-- The `Lᵖ` form of Lévy's downward theorem on a tail set `s` of finite measure: there the
conditional expectations for `μ` agree with those for the finite measure `μ.restrict s`. -/
private theorem tendsto_eLpNorm_indicator_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) (hfi : Integrable f μ) {s : Set Ω}
    (hs : MeasurableSet[⨅ n, 𝔽 n] s) (hμs : μ s ≠ ∞) :
    Tendsto (fun n => eLpNorm (s.indicator (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n])) p μ) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  obtain ⟨hn, hlim⟩ := condExp_restrict_ae_eq_restrict_of_antitone h_filtration h_le0 hfi hs
  refine ((hf.restrict s).tendsto_eLpNorm_condExp_of_tendsto (fun g =>
    (tendsto_ae_and_eLpNorm_condExp_iInf (μ := μ.restrict s) h_filtration h_le0 g).2)
    hp).congr fun n => ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
    (((iInf_le 𝔽 0).trans h_le0) _ hs).nullMeasurableSet]
  exact eLpNorm_congr_ae ((hn n).sub hlim)

/-- **Conditional expectation converges in `Lᵖ` along a decreasing filtration (Lévy's downward
theorem, `Lᵖ` form).**

For a decreasing filtration `𝔽ₙ` such that `μ` is σ-finite on the tail σ-algebra `⨅ₙ 𝔽ₙ`, an
exponent `1 ≤ p < ∞` and `f ∈ Lᵖ` with values in a real Banach space, the sequence `μ[f | 𝔽ₙ]`
converges in `Lᵖ` to `μ[f | ⨅ₙ 𝔽ₙ]`. The measure `μ` itself may be infinite. For a real `f` and
`p = 1` the integrability hypothesis is superfluous; see `tendsto_eLpNorm_condExp_iInf`. For a
finite measure and `p < 1`, the `L¹` convergence gives the `Lᵖ` convergence through
`MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le`. -/
theorem MemLp.tendsto_eLpNorm_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) p μ) atTop (𝓝 0) := by
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp [condExp_of_not_integrable hfi]
  have hle : ⨅ n, 𝔽 n ≤ mΩ := (iInf_le 𝔽 0).trans h_le0
  -- Cover the space by an increasing sequence of tail sets `S i` of finite measure.
  set S := spanningSets (μ.trim hle)
  have hS (i : ℕ) : MeasurableSet[⨅ n, 𝔽 n] (S i) := measurableSet_spanningSets _ i
  have hSn (i n : ℕ) : MeasurableSet[𝔽 n] (S i) := iInf_le 𝔽 n _ (hS i)
  -- Off `S i`, conditional expectation commutes with the cut-off to the tail set `(S i)ᶜ` and
  -- contracts the `Lᵖ` seminorm, and the cut-offs of `f` tend to zero by dominated convergence.
  have htail : Tendsto (fun i => eLpNorm ((S i)ᶜ.indicator f) p μ) atTop (𝓝 0) :=
    (TauCeti.tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp hf (s := fun i => (S i)ᶜ)
      (.of_forall fun i => (hle _ (hS i)).compl.nullMeasurableSet)
      (ae_of_all _ fun ω => (eventually_mem_spanningSets (μ.trim hle) ω).mono
        fun _ h => not_not.2 h)).congr
      fun i => (eLpNorm_indicator_eq_eLpNorm_restrict (hle _ (hS i)).compl.nullMeasurableSet).symm
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨i, hi⟩ := (ENNReal.tendsto_nhds_zero.1 htail (ε / 3) hε3).exists
  -- On `S i` the finite-measure theorem applies.
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_indicator_condExp_iInf h_filtration
    h_le0 hp hf hfi (hS i) (measure_spanningSets_trim_lt_top hle μ i).ne) (ε / 3) hε3] with n hn
  have h_split : μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n] =ᵐ[μ]
      (S i).indicator (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) +
        (μ[(S i)ᶜ.indicator f | 𝔽 n] - μ[(S i)ᶜ.indicator f | ⨅ n, 𝔽 n]) := by
    filter_upwards [condExp_indicator hfi (hSn i n).compl,
      condExp_indicator hfi (hS i).compl] with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
    by_cases hω : ω ∈ S i <;> simp [hω]
  have h_compl (m' : MeasurableSpace Ω) : eLpNorm (μ[(S i)ᶜ.indicator f | m']) p μ ≤ ε / 3 :=
    (eLpNorm_condExp_le_eLpNorm _ hp1).trans hi
  calc eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) p μ
      ≤ eLpNorm ((S i).indicator (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n])) p μ
          + (eLpNorm (μ[(S i)ᶜ.indicator f | 𝔽 n]) p μ
            + eLpNorm (μ[(S i)ᶜ.indicator f | ⨅ n, 𝔽 n]) p μ) := by
        rw [eLpNorm_congr_ae h_split]
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_sub_le hp1
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_compl
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

/-- **Conditional expectation converges in `L¹` along a decreasing filtration (Lévy's downward
theorem, `L¹` form).**

For a decreasing filtration `𝔽ₙ` such that `μ` is σ-finite on the tail σ-algebra `⨅ₙ 𝔽ₙ`, the
sequence `μ[f | 𝔽ₙ]` converges in `L¹` to `μ[f | ⨅ₙ 𝔽ₙ]`. This upgrades the almost-everywhere
statement `tendsto_ae_condExp_iInf`. As in Mathlib's upward `MeasureTheory.tendsto_eLpNorm_condExp`,
which this is the downward analogue of, no integrability hypothesis is needed: `condExp` vanishes
on non-integrable arguments, so the statement is trivial there. -/
theorem tendsto_eLpNorm_condExp_iInf {𝔽 : ℕ → MeasurableSpace Ω} (h_filtration : Antitone 𝔽)
    (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h_le0))] (f : Ω → ℝ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ) atTop (𝓝 0) := by
  by_cases hfi : Integrable f μ
  · exact (memLp_one_iff_integrable.2 hfi).tendsto_eLpNorm_condExp_iInf h_filtration h_le0
      le_rfl ENNReal.one_ne_top
  · simp [condExp_of_not_integrable hfi]

/-- **Lévy's downward theorem along times decreasing to `t`.** Let `ℱ` be a filtration indexed by a
linear order and let `T` be a set of times which accumulates at `t` from the right, with countably
generated neighbourhoods of `t` from the right along `T`; this holds if `T` is countable. Let `μ` be
σ-finite on `ℱ.rightCont t`. For `f ∈ Lᵖ` with values in a real Banach space, `1 ≤ p < ∞` and
`u > t`, there are times `w n` of `T` between `t` and `u`, strictly decreasing to `t`, such that
`μ[f | ℱ (w n)]` converges in `Lᵖ` to `μ[f | ℱ.rightCont t]`. -/
theorem MemLp.exists_seq_tendsto_eLpNorm_condExp_rightCont {ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] {ℱ : Filtration ι mΩ} {T : Set ι} {t u : ι}
    [ht : (𝓝[T ∩ Set.Ioi t] t).NeBot] [(𝓝[T ∩ Set.Ioi t] t).IsCountablyGenerated]
    [SigmaFinite (μ.trim (ℱ.rightCont.le t))] (htu : t < u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    ∃ w : ℕ → ι, StrictAnti w ∧ (∀ n, w n ∈ T ∩ Set.Ioo t u) ∧ Tendsto w atTop (𝓝 t) ∧
      Tendsto (fun n => eLpNorm (μ[f | ℱ (w n)] - μ[f | ℱ.rightCont t]) p μ) atTop (𝓝 0) := by
  have hle : 𝓝[T ∩ Set.Ioi t] t ≤ 𝓝[>] t := nhdsWithin_mono t Set.inter_subset_right
  have hmem : ∀ᶠ s in 𝓝[T ∩ Set.Ioi t] t, s ∈ T ∩ Set.Ioo t u := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htu)]
      with s hs hsu using ⟨hs.1, hs.2, hsu⟩
  obtain ⟨w, hanti, hw, hwT⟩ := TauCeti.exists_seq_strictAnti_tendsto_of_le_nhdsGT hle hmem
  have hlim : Tendsto w atTop (𝓝 t) := hw.mono_right nhdsWithin_le_nhds
  -- The σ-algebras at the times `w n` decrease to the right-continuation at `t`.
  have hinf : ⨅ n, ℱ (w n) = ℱ.rightCont t := by
    refine le_antisymm ?_ (le_iInf fun n => ℱ.rightCont_le_of_lt (hwT n).2.1)
    have : (𝓝[>] t).NeBot := ht.mono hle
    rw [ℱ.rightCont_eq_of_neBot_nhdsGT]
    refine le_iInf₂ fun v hv => ?_
    obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hv)).exists
    exact (iInf_le _ n).trans (ℱ.mono (Set.mem_Iio.1 hn).le)
  have hσ {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (h : m = ℱ.rightCont t) :
      SigmaFinite (μ.trim hm) := by
    subst h
    infer_instance
  have := hσ ((iInf_le (fun n => ℱ (w n)) 0).trans (ℱ.le (w 0))) hinf
  refine ⟨w, hanti, hwT, hlim, ?_⟩
  simpa only [hinf] using hf.tendsto_eLpNorm_condExp_iInf
    (fun _ _ h => ℱ.mono (hanti.antitone h)) (ℱ.le (w 0)) hp1 hp

/-- Running the time of a filtration `F` indexed by `ℤ` backwards from `n`, the levels `F (n - i)`
decrease in `i : ℕ` to the same tail `⨅ j, F j`, so `μ` stays σ-finite on their tail. -/
lemma Filtration.antitone_sub_natCast_iInf (F : Filtration ℤ mΩ)
    [SigmaFinite (μ.trim (iInf_le_of_le 0 (F.le 0)))] (n : ℤ) :
    Antitone (fun i : ℕ => F (n - i)) ∧ ⨅ i : ℕ, F (n - i) = ⨅ j, F j ∧
      SigmaFinite (μ.trim ((iInf_le (fun i : ℕ => F (n - i)) 0).trans (F.le _))) := by
  have h_iInf : ⨅ i : ℕ, F (n - i) = ⨅ j, F j :=
    Monotone.iInf_comp_tendsto_atBot (fun _ _ h => F.mono h)
      (TauCeti.map_sub_natCast_atTop_eq n).le
  exact ⟨fun _ _ h => F.mono (by omega), h_iInf,
    sigmaFiniteTrim_mono ((iInf_le (fun i : ℕ => F (n - i)) 0).trans (F.le _)) h_iInf.ge⟩

/-- **Backward convergence of a martingale, almost everywhere.** A real martingale `f` indexed by
`ℤ`, for a filtration `F` such that `μ` is σ-finite on the tail σ-algebra `⨅ j, F j`, converges
almost everywhere as `j → -∞`. The limit is the tail conditional expectation `μ[f n | ⨅ j, F j]`
of any level `f n`. -/
theorem Martingale.ae_tendsto_condExp_iInf {F : Filtration ℤ mΩ}
    [SigmaFinite (μ.trim (iInf_le_of_le 0 (F.le 0)))] {f : ℤ → Ω → ℝ} (hf : Martingale f F μ)
    (n : ℤ) : ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atBot (𝓝 (μ[f n | ⨅ j, F j] ω)) := by
  -- Run time backwards from `n`: the levels `F (n - i)` decrease in `i : ℕ` to the same tail.
  obtain ⟨h_anti, h_iInf, _⟩ := F.antitone_sub_natCast_iInf (μ := μ) n
  have h := tendsto_ae_condExp_iInf (μ := μ) h_anti (F.le _) (f n)
  rw [h_iInf] at h
  filter_upwards [h, ae_all_iff.2 fun i : ℕ =>
    hf.condExp_ae_eq (sub_le_self n (Nat.cast_nonneg i))] with ω hω hi
  rw [← TauCeti.map_sub_natCast_atTop_eq n, tendsto_map'_iff]
  exact hω.congr hi

/-- **Backward convergence of a martingale in `Lᵖ`.** A martingale `f` indexed by `ℤ` with values
in a real Banach space, for a filtration `F` such that `μ` is σ-finite on the tail σ-algebra
`⨅ j, F j`, converges in `Lᵖ`, `1 ≤ p < ∞`, as `j → -∞`, as soon as one level `f n` lies in `Lᵖ`.
The limit is the tail conditional expectation `μ[f n | ⨅ j, F j]`. -/
theorem Martingale.tendsto_eLpNorm_sub_condExp_iInf {F : Filtration ℤ mΩ}
    [SigmaFinite (μ.trim (iInf_le_of_le 0 (F.le 0)))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℤ → Ω → E}
    (hf : Martingale f F μ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {n : ℤ}
    (hfn : MemLp (f n) p μ) :
    Tendsto (fun j => eLpNorm (f j - μ[f n | ⨅ j, F j]) p μ) atBot (𝓝 0) := by
  -- Run time backwards from `n`: the levels `F (n - i)` decrease in `i : ℕ` to the same tail.
  obtain ⟨h_anti, h_iInf, _⟩ := F.antitone_sub_natCast_iInf (μ := μ) n
  have h := hfn.tendsto_eLpNorm_condExp_iInf h_anti (F.le _) hp1 hp
  rw [h_iInf] at h
  rw [← TauCeti.map_sub_natCast_atTop_eq n, tendsto_map'_iff]
  exact h.congr fun i => eLpNorm_congr_ae
    ((hf.condExp_ae_eq (sub_le_self n (Nat.cast_nonneg i))).sub EventuallyEq.rfl)

/-- **Conditional expectation converges in `Lᵖ` along a filtration (Lévy's upward theorem, `Lᵖ`
form).**

On a finite measure space, for a filtration `ℱ` indexed by a preorder on which `atTop` is countably
generated (for instance `ℕ`, `ℤ` or `ℝ≥0`), a finite exponent `p` and `f ∈ Lᵖ` with values in a real
Banach space, `μ[f | ℱ i]` converges in `Lᵖ` to `μ[f | ⨆ i, ℱ i]`. This upgrades Mathlib's real
`L¹` form `MeasureTheory.tendsto_eLpNorm_condExp`, where no integrability hypothesis is needed. -/
theorem MemLp.tendsto_eLpNorm_condExp [IsFiniteMeasure μ] {ι : Type*} [Preorder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {ℱ : Filtration ι mΩ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun i => eLpNorm (μ[f | ℱ i] - μ[f | ⨆ i, ℱ i]) p μ) atTop (𝓝 0) := by
  -- Sample `ℱ` along monotone sequences tending to infinity, which keep its supremum.
  refine TauCeti.tendsto_of_forall_monotone_seq fun u hu hu_top => ?_
  have hlim := hf.tendsto_eLpNorm_condExp_of_tendsto
    (fun g => MeasureTheory.tendsto_eLpNorm_condExp (ℱ := ℱ.comp hu) g) hp
  rw [ℱ.iSup_comp_of_tendsto_atTop hu hu_top] at hlim
  simpa only [Function.comp_def, Filtration.comp_apply] using hlim

/-- Almost everywhere convergence of the conditional expectations of a simple function with values
in a real Banach space, given that of the conditional expectations of every real function. -/
private theorem tendsto_ae_condExp_simpleFunc_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_ae : ∀ g : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | 𝔽 n] ω) atTop (𝓝 (μ[g | m] ω)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : @SimpleFunc Ω mΩ E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[⇑g | 𝔽 n] ω) atTop (𝓝 (μ[⇑g | m] ω)) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    -- The indicator of `s` with value `c` is the real indicator of `s` followed by the bounded
    -- linear map `a ↦ a • c`, which commutes with conditional expectation.
    set φ : Ω → ℝ := s.indicator fun _ => 1
    set T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
    have hφ : Integrable φ μ := (integrable_const 1).indicator hs
    have hTφ : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) =
        T ∘ φ := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [φ, T, hω]
    rw [hTφ]
    filter_upwards [h_ae φ, ae_all_iff.2 fun n => T.comp_condExp_comm (m := 𝔽 n) hφ,
      T.comp_condExp_comm (m := m) hφ] with ω hω hn hm
    simp only [Function.comp_apply] at hn hm
    simp only [← hn, ← hm]
    exact (T.continuous.tendsto _).comp hω
  | @add f g _ hf hg =>
    have hfi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) f
    have hgi := SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) g
    rw [FunLike.coe_add]
    filter_upwards [hf, hg, ae_all_iff.2 fun n => condExp_add hfi hgi (𝔽 n),
      condExp_add hfi hgi m] with ω hfω hgω hn hm
    simp only [hn, hm, Pi.add_apply]
    exact hfω.add hgω

/-- **Almost everywhere convergence of conditional expectations from the real case.** If, for every
real function `g`, `μ[g | 𝔽 n]` converges almost everywhere to `μ[g | m]`, then the same holds for
every function `f` with values in a real Banach space. This is the almost everywhere counterpart
of `MeasureTheory.MemLp.tendsto_eLpNorm_condExp_of_tendsto`. -/
theorem tendsto_ae_condExp_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_ae : ∀ g : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | 𝔽 n] ω) atTop (𝓝 (μ[g | m] ω)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | 𝔽 n] ω) atTop (𝓝 (μ[f | m] ω)) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hfi]
    exact ae_of_all _ fun _ => tendsto_const_nhds
  have hg (k : ℕ) : ∃ g : @SimpleFunc Ω mΩ E, eLpNorm (f - ⇑g) 1 μ < (k : ℝ≥0∞)⁻¹ :=
    have ⟨g, hg, _⟩ := (memLp_one_iff_integrable.2 hfi).exists_simpleFunc_eLpNorm_sub_lt
      ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
    ⟨g, hg⟩
  -- Approximate `f` in `L¹` by simple functions `g k`. Conditional Jensen bounds
  -- `‖μ[f | 𝔽 n] - μ[g k | 𝔽 n]‖` by `μ[‖f - g k‖ | 𝔽 n]`, which converges almost everywhere to
  -- `μ[‖f - g k‖ | m]`; the latter tends to zero in `L¹`, hence almost everywhere along a
  -- subsequence of the approximations.
  choose g hg using hg
  have hgi (k : ℕ) : Integrable (g k) μ := SimpleFunc.integrable_of_isFiniteMeasure _
  set d : ℕ → Ω → ℝ := fun k ω => ‖f ω - g k ω‖
  have hd : Tendsto (fun k => eLpNorm (μ[d k | m] - 0) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) fun k => ?_
    rw [sub_zero]
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
    exact (eLpNorm_norm (f - ⇑(g k))
      (hfi.aestronglyMeasurable.sub (hgi k).aestronglyMeasurable)).le.trans (hg k).le
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hd).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun k => tendsto_ae_condExp_simpleFunc_of_tendsto h_ae (g k),
    ae_all_iff.2 fun k => h_ae (d k),
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => condExp_sub hfi (hgi k) (𝔽 n),
    ae_all_iff.2 fun k => condExp_sub hfi (hgi k) m,
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => norm_condExp_le (μ := μ) (m := 𝔽 n) (f - ⇑(g k)),
    ae_all_iff.2 fun k => norm_condExp_le (μ := μ) (m := m) (f - ⇑(g k))]
    with ω h0 hgk hdk hsubn hsub hnormn hnorm
  simp only [Pi.zero_apply] at h0
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hgk (ns j)) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hdk (ns j)) (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h₁ := hN₁ n (le_of_max_le_left hn)
  have h₂ := abs_lt.1 (Real.dist_eq _ _ ▸ hN₂ n (le_of_max_le_right hn))
  -- Conditional Jensen bounds the distances to the conditional expectations of `g (ns j)`.
  have h₃ : dist (μ[f | 𝔽 n] ω) (μ[⇑(g (ns j)) | 𝔽 n] ω) ≤ μ[d (ns j) | 𝔽 n] ω := by
    rw [dist_eq_norm, ← Pi.sub_apply, ← hsubn]
    exact hnormn (ns j) n
  have h₄ : dist (μ[⇑(g (ns j)) | m] ω) (μ[f | m] ω) ≤ μ[d (ns j) | m] ω := by
    rw [dist_comm, dist_eq_norm, ← Pi.sub_apply, ← hsub]
    exact hnorm (ns j)
  calc dist (μ[f | 𝔽 n] ω) (μ[f | m] ω)
      ≤ dist (μ[f | 𝔽 n] ω) (μ[⇑(g (ns j)) | 𝔽 n] ω)
        + dist (μ[⇑(g (ns j)) | 𝔽 n] ω) (μ[⇑(g (ns j)) | m] ω)
        + dist (μ[⇑(g (ns j)) | m] ω) (μ[f | m] ω) := dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- **Lévy's upward theorem for Banach-valued functions, almost everywhere.** For a filtration `ℱ`
on whose levels the measure is σ-finite and every function `f` with values in a real Banach space,
`μ[f | ℱ n]` converges almost everywhere to `μ[f | ⨆ n, ℱ n]`. This upgrades Mathlib's
`MeasureTheory.tendsto_ae_condExp` for real functions and finite measures. -/
theorem tendsto_ae_condExp_iSup {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (μ[f | ⨆ n, ℱ n] ω)) := by
  by_cases hfi : Integrable f μ
  swap
  · simp only [condExp_of_not_integrable hfi]
    exact ae_of_all _ fun _ => tendsto_const_nhds
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le ℱ.le
  have : SigmaFinite (μ.trim hle) := sigmaFiniteTrim_mono hle (le_iSup ℱ 0)
  -- Cover the space by `ℱ 0`-measurable sets of finite measure. On each of them, the conditional
  -- expectations for `μ` are those for the finite restriction of `μ`.
  set S := spanningSets (μ.trim (ℱ.le 0))
  have hS (i : ℕ) : MeasurableSet[ℱ 0] (S i) := measurableSet_spanningSets _ i
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ i, S i),
      Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (μ[f | ⨆ n, ℱ n] ω)) by
    rwa [iUnion_spanningSets, Measure.restrict_univ] at h
  refine (ae_restrict_iUnion_iff _ _).2 fun i => ?_
  have : IsFiniteMeasure (μ.restrict (S i)) := by
    rw [isFiniteMeasure_restrict, ← trim_measurableSet_eq (ℱ.le 0) (hS i)]
    exact (measure_spanningSets_lt_top _ i).ne
  filter_upwards [tendsto_ae_condExp_of_tendsto
      (fun g => MeasureTheory.tendsto_ae_condExp (μ := μ.restrict (S i)) (ℱ := ℱ) g) f,
    ae_all_iff.2 fun n =>
      condExp_restrict_ae_eq_restrict (ℱ.le n) (ℱ.mono (Nat.zero_le n) _ (hS i)) hfi,
    condExp_restrict_ae_eq_restrict hle (le_iSup ℱ 0 _ (hS i)) hfi] with ω hω hn hlim
  simpa only [← hn, ← hlim] using hω

/-! ### Filtrations indexed by `ℤ`

Along a filtration `ℱ` indexed by `ℤ`, the conditional expectations `μ[f | ℱ j]` converge almost
everywhere to `μ[f | ⨆ j, ℱ j]` as `j → +∞` (Lévy's upward theorem); this follows from the theorem
for filtrations indexed by `ℕ`, applied to a sampled filtration `k ↦ ℱ (k + n)`, and only needs `μ`
to be σ-finite on one level `ℱ n`. Convergence in `Lᵖ` along `ℤ` is a special case of
`MemLp.tendsto_eLpNorm_condExp`. -/

/-- **Lévy's upward theorem along a filtration indexed by `ℤ`.** For a filtration `ℱ` indexed by
`ℤ` such that `μ` is σ-finite on some level `ℱ n`, and a function `f` with values in a real Banach
space, `μ[f | ℱ j]` converges almost everywhere to `μ[f | ⨆ j, ℱ j]` as `j → +∞`. No
integrability hypothesis is needed. -/
theorem tendsto_ae_condExp_iSup_int {ℱ : Filtration ℤ mΩ} (n : ℤ) [SigmaFinite (μ.trim (ℱ.le n))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => μ[f | ℱ j] ω) atTop (𝓝 (μ[f | ⨆ j, ℱ j] ω)) := by
  -- Sample `ℱ` at the times `k + n` for `k : ℕ`, which are cofinal in `ℤ` and lie above `n`.
  have hτ : Monotone (fun k : ℕ => (k : ℤ) + n) := Nat.mono_cast.add_const n
  have := ℱ.sigmaFiniteFiltration_comp_of_le (μ := μ) hτ
    fun k => le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hlim := tendsto_ae_condExp_iSup (ℱ := ℱ.comp hτ) (μ := μ) f
  rw [ℱ.iSup_comp_of_tendsto_atTop hτ
    (tendsto_atTop_add_const_right _ n tendsto_natCast_atTop_atTop)] at hlim
  filter_upwards [hlim] with ω hω
  simp only [Filtration.comp_apply] at hω
  exact (TauCeti.tendsto_natCast_add_atTop_iff n).1 hω

/-- **Asymptotic independence along a decreasing filtration with trivial tail.** If the
intersection of an antitone sequence of sub-σ-algebras `𝔽 n` is `μ`-trivial, then every measurable
event `A` is asymptotically independent of the `𝔽 n`: for every `ε > 0` some `n` has
`|μ (A ∩ B) - μ A * μ B| ≤ ε` for every `𝔽 n`-measurable `B`. -/
theorem exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽 : 𝔽 0 ≤ ‹MeasurableSpace Ω›)
    (htriv : ∀ s, MeasurableSet[⨅ n, 𝔽 n] s → μ s = 0 ∨ μ s = 1)
    {A : Set Ω} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ B, MeasurableSet[𝔽 n] B → |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ ε := by
  have : IsZeroOrProbabilityMeasure μ := ⟨htriv Set.univ MeasurableSet.univ⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact ⟨0, fun B _ => by simpa using hε.le⟩
  have h𝔽' : ∀ n, 𝔽 n ≤ ‹MeasurableSpace Ω› := fun n => (hanti (Nat.zero_le n)).trans h𝔽
  have hinf : (⨅ n, 𝔽 n) ≤ ‹MeasurableSpace Ω› := (iInf_le 𝔽 0).trans h𝔽
  set f₀ : Ω → ℝ := A.indicator fun _ => 1 with hf₀def
  have hf₀ : Integrable f₀ μ := (integrable_const 1).indicator hA
  -- Given the trivial intersection, the conditional expectation of `1_A` is the constant `μ A`.
  have hconst : μ[f₀|⨅ n, 𝔽 n] =ᵐ[μ] fun _ => μ.real A := by
    refine (condExp_ae_eq_integral_of_forall_zero_or_one hinf htriv f₀).trans ?_
    rw [hf₀def, integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  -- By Lévy's downward theorem, `μ[1_A | 𝔽 n]` is eventually `ε`-close to it in `L¹`.
  obtain ⟨n, hn⟩ := ((tendsto_eLpNorm_condExp_iInf (μ := μ) hanti h𝔽 f₀).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n, fun B hB => ?_⟩
  have hBm : MeasurableSet B := h𝔽' n _ hB
  have hg : Integrable (μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) μ :=
    integrable_condExp.sub integrable_condExp
  have h1 : ∫ x in B, (μ[f₀|𝔽 n]) x ∂μ = μ.real (A ∩ B) := by
    rw [setIntegral_condExp (h𝔽' n) hf₀ hB, hf₀def, setIntegral_indicator hA,
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have h2 : ∫ x in B, (μ[f₀|⨅ m, 𝔽 m]) x ∂μ = μ.real A * μ.real B := by
    rw [setIntegral_congr_ae hBm (hconst.mono fun x hx _ => hx), setIntegral_const,
      smul_eq_mul, mul_comm]
  calc |μ.real (A ∩ B) - μ.real A * μ.real B|
      = ‖∫ x in B, (μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) x ∂μ‖ := by
        rw [Real.norm_eq_abs, ← h1, ← h2, ← integral_sub integrable_condExp.integrableOn
          integrable_condExp.integrableOn]
        simp only [Pi.sub_apply]
    _ ≤ ∫ x in B, ‖(μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖(μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) x‖ ∂μ :=
        setIntegral_le_integral hg.norm (Eventually.of_forall fun x => norm_nonneg _)
    _ = (eLpNorm (μ[f₀|𝔽 n] - μ[f₀|⨅ m, 𝔽 m]) 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    _ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hn.le

/-- **Factorization along a decreasing filtration with trivial tail.** If `B' n` is `𝔽 n`-measurable
along an antitone sequence of sub-σ-algebras whose intersection is `μ`-trivial, and neither
`μ (B' n)` nor `μ (A ∩ B' n)` depends on `n`, then `μ (A ∩ B) = μ A * μ B`. This is the step that
turns tail triviality into independence of events readable far apart. -/
theorem measure_inter_eq_mul_of_forall_zero_or_one_iInf
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽 : 𝔽 0 ≤ ‹MeasurableSpace Ω›)
    (htriv : ∀ s, MeasurableSet[⨅ n, 𝔽 n] s → μ s = 0 ∨ μ s = 1)
    {A B : Set Ω} {B' : ℕ → Set Ω}
    (hB' : ∀ n, MeasurableSet[𝔽 n] (B' n)) (hBmass : ∀ n, μ (B' n) = μ B)
    (hjoint : ∀ n, μ (A ∩ B' n) = μ (A ∩ B)) :
    μ (A ∩ B) = μ A * μ B := by
  have : IsZeroOrProbabilityMeasure μ := ⟨htriv Set.univ MeasurableSet.univ⟩
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have h𝔽' : ∀ n, 𝔽 n ≤ ‹MeasurableSpace Ω› := fun n => (hanti (Nat.zero_le n)).trans h𝔽
  -- Work with a measurable hull of `A`, which has the same mass against every `B' n`.
  have hA : MeasurableSet (toMeasurable μ A) := measurableSet_toMeasurable μ A
  have hAmass : μ.real (toMeasurable μ A) = μ.real A := by
    rw [measureReal_def, measure_toMeasurable, measureReal_def]
  have hjoint' (n : ℕ) : μ.real (toMeasurable μ A ∩ B' n) = μ.real (A ∩ B) := by
    rw [measureReal_def, Measure.measure_toMeasurable_inter (h𝔽' n _ (hB' n)) (measure_ne_top μ A),
      hjoint n, measureReal_def]
  -- The defect `μ (A ∩ B) - μ A * μ B` is at most every `ε > 0`.
  have hdefect : |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ :=
      exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf hanti h𝔽 htriv hA hε
    simpa [hjoint' n, hAmass, measureReal_def, hBmass n] using hn (B' n) (hB' n)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp ?_
  rw [ENNReal.toReal_mul]
  have := abs_nonpos_iff.mp hdefect
  simp only [measureReal_def] at this
  linarith

/-- **Conditional factorization along a decreasing filtration.** If `B' n` is `𝔽 n`-measurable
and the tail-conditional expectations of the indicators of `B' n` and `A ∩ B' n` agree with those
of `B` and `A ∩ B`, respectively, then the following factorization identity holds almost
everywhere:
`μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ = μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧`.

This is the conditional form of `measure_inter_eq_mul_of_forall_zero_or_one_iInf`, and needs no
triviality of the tail. -/
theorem condExp_inter_ae_eq_mul_iInf [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝔽) (h𝔽 : 𝔽 0 ≤ ‹MeasurableSpace Ω›)
    {A B : Set Ω} (hA : MeasurableSet A) {B' : ℕ → Set Ω}
    (hB' : ∀ n, MeasurableSet[𝔽 n] (B' n))
    (hBmass : ∀ n, μ⟦B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ⟦B | ⨅ n, 𝔽 n⟧)
    (hjoint : ∀ n, μ⟦A ∩ B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ⟦A ∩ B | ⨅ n, 𝔽 n⟧) :
    μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧ := by
  have h𝔽' : ∀ n, 𝔽 n ≤ ‹MeasurableSpace Ω› := fun n => (hanti (Nat.zero_le n)).trans h𝔽
  have h𝒢𝔽 : ∀ n, (⨅ n, 𝔽 n) ≤ 𝔽 n := iInf_le 𝔽
  have hfA : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hA
  -- at every level `n`, the defect is the conditional expectation, given the tail, of the Lévy
  -- increment of `A` restricted to `B' n`
  have hDn : ∀ n, μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧ =ᵐ[μ]
      μ[(B' n).indicator (μ⟦A | 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
    intro n
    have hBn : MeasurableSet (B' n) := h𝔽' n _ (hB' n)
    have h1 : μ⟦A ∩ B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ] μ[(B' n).indicator (μ⟦A | 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
      rw [Set.inter_comm, ← Set.indicator_indicator]
      exact (condExp_condExp_of_le (h𝒢𝔽 n) (h𝔽' n)).symm.trans
        (condExp_congr_ae (condExp_indicator hfA (hB' n)))
    have h2 : μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B' n | ⨅ n, 𝔽 n⟧ =ᵐ[μ]
        μ[(B' n).indicator (μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
      have : (B' n).indicator (μ⟦A | ⨅ n, 𝔽 n⟧) =
          μ⟦A | ⨅ n, 𝔽 n⟧ * (B' n).indicator (fun _ => (1 : ℝ)) := by
        ext ω; by_cases h : ω ∈ B' n <;> simp [h]
      rw [this]
      refine (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp ?_
        ((integrable_const 1).indicator hBn)).symm
      rw [← this]
      exact integrable_condExp.indicator hBn
    have h3 : μ[(B' n).indicator (μ⟦A | 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] =ᵐ[μ]
        μ[(B' n).indicator (μ⟦A | 𝔽 n⟧) | ⨅ n, 𝔽 n] -
          μ[(B' n).indicator (μ⟦A | ⨅ n, 𝔽 n⟧) | ⨅ n, 𝔽 n] := by
      rw [Set.indicator_sub']
      exact condExp_sub (integrable_condExp.indicator hBn) (integrable_condExp.indicator hBn) _
    filter_upwards [h1, h2, h3, hBmass n, hjoint n] with ω h1 h2 h3 hB hj
    simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3 ⊢
    rw [h3, ← h1, ← h2, hj, hB]
  -- so its `L¹` norm is bounded by that of the Lévy increment, which tends to zero
  have hbound : ∀ n, eLpNorm (μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧) 1 μ ≤
      eLpNorm (μ⟦A | 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧) 1 μ := fun n =>
    (eLpNorm_congr_ae (hDn n)).le.trans
      ((eLpNorm_condExp_le_eLpNorm _ le_rfl).trans
        (eLpNorm_indicator_le _ (h𝔽' n _ (hB' n)).nullMeasurableSet))
  have hzero : eLpNorm (μ⟦A ∩ B | ⨅ n, 𝔽 n⟧ - μ⟦A | ⨅ n, 𝔽 n⟧ * μ⟦B | ⨅ n, 𝔽 n⟧) 1 μ = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_eLpNorm_condExp_iInf hanti h𝔽 _) hbound) bot_le
  rw [eLpNorm_eq_zero_iff one_ne_zero] at hzero
  filter_upwards [hzero] with ω hω
  exact sub_eq_zero.1 hω

/-- **Convergence of nonnegative supermartingales.** On a finite measure space, a real
supermartingale `f` indexed by `ℕ` whose values are almost everywhere nonnegative converges almost
everywhere to an integrable function, whose integral is at most `∫ f 0`. -/
theorem Supermartingale.exists_integrable_ae_tendsto_of_nonneg [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ} (hf : Supermartingale f ℱ μ) (h0 : ∀ n, 0 ≤ᵐ[μ] f n) :
    ∃ Y : Ω → ℝ, Integrable Y μ ∧ ∫ ω, Y ω ∂μ ≤ ∫ ω, f 0 ω ∂μ ∧
      ∀ᵐ ω ∂μ, Tendsto (f · ω) atTop (𝓝 (Y ω)) := by
  have hle (n : ℕ) : ∫ ω, f n ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
    simpa only [setIntegral_univ] using hf.setIntegral_le n.zero_le MeasurableSet.univ
  -- The submartingale `-f` is bounded in `L¹`, since `∫ |f n| = ∫ f n`.
  have hbdd : ⨆ n, eLpNorm ((-f) n) 1 μ < ∞ := by
    refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ∫ ω, f 0 ω ∂μ))
    rw [Pi.neg_apply, eLpNorm_neg, (hf.integrable n).eLpNorm_one_eq_ofReal_integral_norm,
      integral_congr_ae ((h0 n).mono fun ω h ↦ Real.norm_of_nonneg h)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (f · ω) atTop (𝓝 (-ℱ.limitProcess (-f) μ ω)) :=
    (hf.neg.ae_tendsto_limitProcess hbdd).mono fun ω h ↦ by
      simpa only [Pi.neg_apply, neg_neg] using h.neg
  have hint : ∀ᶠ n in atTop, Integrable (f n) μ := .of_forall hf.integrable
  exact ⟨_, TauCeti.integrable_of_tendsto_of_integral_le hint (.of_forall h0) hlim (.of_forall hle),
    TauCeti.integral_le_of_tendsto_of_integral_le hint (.of_forall h0) hlim (.of_forall hle), hlim⟩

end MeasureTheory
