/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Lévy's upward theorem for relative conditional expectations

Let `ℱ` be a filtration indexed by `ℕ` on a measure space whose measure is σ-finite on every level
(`MeasureTheory.SigmaFiniteFiltration`); the measure itself may be infinite. For a function `u`
with values in a real Banach space, let `f n` be a relative conditional expectation of `u` with
respect to `ℱ n` and `g` one with respect to `⨆ n, ℱ n` (`TauCeti.IsRelativeCondExp`). These exist
whenever `u` is σ-integrable with respect to `ℱ 0`, for instance whenever `u ∈ Lᵖ`, `1 ≤ p ≤ ∞`,
and `u` need not be integrable.

* `TauCeti.SigmaIntegrable.tendsto_ae_of_isRelativeCondExp`: if `u` is σ-integrable with respect to
  some level `ℱ k`, then `f n` converges to `g` almost everywhere.
* `MeasureTheory.MemLp.tendsto_eLpNorm_of_isRelativeCondExp`: if `u ∈ Lᵖ` with `1 ≤ p < ∞`, then
  `f n` converges to `g` in `Lᵖ`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_condExp_of_sigmaFiniteFiltration`: in particular, for
  `u ∈ Lᵖ` with `1 ≤ p < ∞`, Mathlib's conditional expectations `μ[u | ℱ n]` converge to
  `μ[u | ⨆ n, ℱ n]` in `Lᵖ`.
* `MeasureTheory.MemLp.exists_stronglyMeasurable_isRelativeCondExp_tendsto_eLpNorm`: for a
  terminal-measurable `u ∈ Lᵖ`, choose strongly measurable relative conditional expectations
  at every level that converge to `u` in `Lᵖ`.
* `MeasureTheory.MemLp.exists_stronglyMeasurable_filtration_eLpNorm_sub_lt`: consequently, the
  functions in `Lᵖ` that are strongly measurable for a single level `ℱ n` are dense among the
  functions in `Lᵖ` that are almost everywhere strongly measurable for `⨆ n, ℱ n`.
* `TauCeti.SigmaIntegrable.tendsto_ae_of_isRelativeCondExp_int` and
  `MeasureTheory.MemLp.tendsto_eLpNorm_of_isRelativeCondExp_int`: the first two statements for
  filtrations indexed by `ℤ`, as the index tends to `+∞`.

On each `ℱ k`-measurable set `A` on which `u` is integrable, the restrictions to `A` of the
relative conditional expectations at the levels `n ≥ k` are Mathlib's conditional expectations of
the integrable function `A.indicator u`, to which the Banach-valued Lévy upward theorem
`MeasureTheory.tendsto_ae_condExp_iSup` applies. The `Lᵖ` convergence then follows from Vitali's
convergence theorem `MeasureTheory.tendsto_Lp_of_tendsto_ae`, since relative conditional
expectations of one function in `Lᵖ` are uniformly integrable and uniformly tight
(`TauCeti.uniformIntegrable_of_isRelativeCondExp`, `TauCeti.unifTight_of_isRelativeCondExp`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 3.3.2 and Corollary 3.3.3 (pp. 200–202).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {u g : Ω → E} {f : ℕ → Ω → E}

namespace TauCeti

/-- **Lévy's upward theorem for relative conditional expectations, almost everywhere.** Let the
measure be σ-finite on every level of the filtration `ℱ`, and let `u` be σ-integrable with respect
to the level `ℱ k`. If `f n` is a relative conditional expectation of `u` with respect to `ℱ n` for
every `n ≥ k`, and `g` is one with respect to `⨆ n, ℱ n`, then `f n` converges to `g` almost
everywhere. Neither the measure nor `u` need be finite or integrable. -/
theorem SigmaIntegrable.tendsto_ae_of_isRelativeCondExp [SigmaFiniteFiltration μ ℱ] {k : ℕ}
    (hu : SigmaIntegrable (ℱ k) u μ) (hf : ∀ n, k ≤ n → IsRelativeCondExp (ℱ.le n) μ u (f n))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  obtain ⟨A, hA, hAU, huA⟩ := sigmaIntegrable_def.1 hu
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ j, A j), Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) by
    rwa [hAU, Measure.restrict_univ] at h
  refine (ae_restrict_iUnion_iff _ _).2 fun j => ?_
  -- From level `k` on, the restrictions to `A j` are Mathlib's conditional expectations of the
  -- integrable function `(A j).indicator u`.
  have hfA : ∀ᵐ ω ∂μ, ∀ n, k ≤ n →
      (A j).indicator (f n) ω = μ[(A j).indicator u | ℱ n] ω := ae_all_iff.2 fun n => by
    by_cases hn : k ≤ n
    · filter_upwards [(hf n hn).indicator_ae_eq_condExp (ℱ.mono hn _ (hA j)) (huA j)]
        with ω hω _ using hω
    · exact ae_of_all _ fun _ h => absurd h hn
  filter_upwards [ae_restrict_mem (ℱ.le k _ (hA j)),
    ae_restrict_of_ae (tendsto_ae_condExp_iSup (μ := μ) (ℱ := ℱ) ((A j).indicator u)),
    ae_restrict_of_ae hfA,
    ae_restrict_of_ae (hg.indicator_ae_eq_condExp (le_iSup ℱ k _ (hA j)) (huA j))]
    with ω hωA hlim hfω hgω
  rw [← hgω, indicator_of_mem hωA] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← hfω n hn, indicator_of_mem hωA]

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

/-- **Lévy's upward theorem for relative conditional expectations in `Lᵖ`.** Let the measure be
σ-finite on every level of the filtration `ℱ`, let `1 ≤ p < ∞` and let `u ∈ Lᵖ`. If `f n` is a
relative conditional expectation of `u` with respect to `ℱ n` for every `n` and `g` is one with
respect to `⨆ n, ℱ n`, then `f n` converges to `g` in `Lᵖ`. Neither the measure nor `u` need be
finite or integrable. -/
theorem tendsto_eLpNorm_of_isRelativeCondExp [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞}
    (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : ∀ n, IsRelativeCondExp (ℱ.le n) μ u (f n))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  exact tendsto_Lp_of_tendsto_ae hp hp_top (fun n => (hf n).aestronglyMeasurable.mono (ℱ.le n))
    (hg.memLp hp hu) (uniformIntegrable_of_isRelativeCondExp ℱ.le hf hu hp hp_top).unifIntegrable
    (unifTight_of_isRelativeCondExp (ℱ.le 0) ℱ.le (fun n => ℱ.mono (Nat.zero_le n)) hf hu hp hp_top)
    ((hu.sigmaIntegrable (ℱ.le 0) hp).tendsto_ae_of_isRelativeCondExp (fun n _ => hf n) hg)

/-- **Lévy's upward theorem in `Lᵖ` for σ-finite filtrations.** Let the measure be σ-finite on
every level of the filtration `ℱ`, let `1 ≤ p < ∞` and let `u ∈ Lᵖ`. Then the conditional
expectations `μ[u | ℱ n]` converge in `Lᵖ` to `μ[u | ⨆ n, ℱ n]`. The measure need not be finite.
-/
theorem tendsto_eLpNorm_condExp_of_sigmaFiniteFiltration [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    Tendsto (fun n => eLpNorm (μ[u | ℱ n] - μ[u | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  by_cases hui : Integrable u μ
  · exact hu.tendsto_eLpNorm_of_isRelativeCondExp hp hp_top
      (fun _ => hui.isRelativeCondExp_condExp) hui.isRelativeCondExp_condExp
  · simp only [condExp_of_not_integrable hui, sub_self, eLpNorm_zero, tendsto_const_nhds]

/-- A terminal-measurable `Lᵖ` function admits relative conditional expectations at all
levels of a σ-finite filtration, strongly measurable at their respective levels and converging
to the function in `Lᵖ`, for `1 ≤ p < ∞`. The measure itself may be infinite. -/
theorem exists_stronglyMeasurable_isRelativeCondExp_tendsto_eLpNorm [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hum : AEStronglyMeasurable[⨆ n, ℱ n] u μ) :
    ∃ v : ℕ → Ω → E, (∀ n, StronglyMeasurable[ℱ n] (v n)) ∧
      (∀ n, IsRelativeCondExp (ℱ.le n) μ u (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0) := by
  have hf (n : ℕ) : ∃ v : Ω → E,
      StronglyMeasurable[ℱ n] v ∧ IsRelativeCondExp (ℱ.le n) μ u v := by
    obtain ⟨v, hv⟩ := (hu.sigmaIntegrable (ℱ.le n) hp).exists_isRelativeCondExp (ℱ.le n)
    exact ⟨_, hv.aestronglyMeasurable.stronglyMeasurable_mk,
      hv.congr_right hv.aestronglyMeasurable.ae_eq_mk⟩
  choose v hvm hv using hf
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le ℱ.le
  have : SigmaFinite (μ.trim hle) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  -- `u` is its own relative conditional expectation with respect to `⨆ n, ℱ n`.
  have hu' : IsRelativeCondExp hle μ u u := (hu.sigmaIntegrable hle hp).isRelativeCondExp_self hum
  exact ⟨v, hvm, hv, hu.tendsto_eLpNorm_of_isRelativeCondExp hp hp_top hv hu'⟩

/-- **Density of the levels of a filtration in `Lᵖ`.** Let the measure be σ-finite on every level
of the filtration `ℱ` and let `1 ≤ p < ∞`. Every function in `Lᵖ` that is almost everywhere
strongly measurable for `⨆ n, ℱ n` is the `Lᵖ` limit of functions in `Lᵖ` that are strongly
measurable for a single level `ℱ n`. -/
theorem exists_stronglyMeasurable_filtration_eLpNorm_sub_lt [SigmaFiniteFiltration μ ℱ]
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hum : AEStronglyMeasurable[⨆ n, ℱ n] u μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n, ∃ v : Ω → E, StronglyMeasurable[ℱ n] v ∧ MemLp v p μ ∧ eLpNorm (u - v) p μ < ε := by
  obtain ⟨v, hvm, hv, hlim⟩ :=
    hu.exists_stronglyMeasurable_isRelativeCondExp_tendsto_eLpNorm hp hp_top hum
  obtain ⟨n, hn⟩ :=
    (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, v n, hvm n, (hv n).memLp hp hu, by rwa [eLpNorm_sub_comm]⟩

end MeasureTheory.MemLp

/-! ### Filtrations indexed by `ℤ`

Along a filtration `ℱ` indexed by `ℤ`, the two upward theorems follow from those for filtrations
indexed by `ℕ`, applied to the sampled filtration `n ↦ ℱ (n + k)`, whose times are cofinal in `ℤ`
and whose supremum is `⨆ j, ℱ j`. -/

namespace TauCeti

/-- **Lévy's upward theorem for relative conditional expectations along `ℤ`, almost everywhere.**
Let `ℱ` be a filtration indexed by `ℤ` such that the measure is σ-finite on the level `ℱ k`, and
let `u` be σ-integrable with respect to `ℱ k`. If `f j` is a relative conditional expectation of `u`
with respect to `ℱ j` for every `j ≥ k`, and `g` is one with respect to `⨆ j, ℱ j`, then `f j`
converges to `g` almost everywhere as `j → +∞`. -/
theorem SigmaIntegrable.tendsto_ae_of_isRelativeCondExp_int {ℱ : Filtration ℤ mΩ}
    {f : ℤ → Ω → E} {k : ℤ} [SigmaFinite (μ.trim (ℱ.le k))] (hu : SigmaIntegrable (ℱ k) u μ)
    (hf : ∀ j, k ≤ j → IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 (g ω)) := by
  -- Sample `ℱ` at the times `n + k` for `n : ℕ`, which are cofinal in `ℤ` and lie above `k`.
  have hτ : Monotone (fun n : ℕ => (n : ℤ) + k) := Nat.mono_cast.add_const k
  have := ℱ.sigmaFiniteFiltration_comp_of_le (μ := μ) hτ
    fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  -- Both filtrations have the same supremum; `convert` uses this to transport `hg`.
  have h := ℱ.iSup_comp_of_tendsto_atTop hτ
    (tendsto_atTop_add_const_right _ k tendsto_natCast_atTop_atTop)
  have hlim := SigmaIntegrable.tendsto_ae_of_isRelativeCondExp (ℱ := ℱ.comp hτ) (k := 0)
    (f := fun n => f (n + k)) (by simpa only [Filtration.comp_apply, Nat.cast_zero, zero_add])
    (fun n _ => by
      convert hf _ (le_add_of_nonneg_left n.cast_nonneg) using 1
      exact ℱ.comp_apply hτ n)
    (by convert hg using 1)
  filter_upwards [hlim] with ω hω
  exact (tendsto_natCast_add_atTop_iff k).1 hω

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

/-- **Lévy's upward theorem for relative conditional expectations along `ℤ`, in `Lᵖ`.** Let `ℱ` be
a filtration indexed by `ℤ` such that the measure is σ-finite on the level `ℱ k`, let
`1 ≤ p < ∞` and let `u ∈ Lᵖ`. If `f j` is a relative conditional expectation of `u` with respect
to `ℱ j` for every `j ≥ k`, and `g` is one with respect to `⨆ j, ℱ j`, then `f j` converges to `g`
in `Lᵖ` as `j → +∞`. -/
theorem tendsto_eLpNorm_of_isRelativeCondExp_int {ℱ : Filtration ℤ mΩ}
    {f : ℤ → Ω → E} {k : ℤ} [SigmaFinite (μ.trim (ℱ.le k))] {p : ℝ≥0∞} (hu : MemLp u p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : ∀ j, k ≤ j → IsRelativeCondExp (ℱ.le j) μ u (f j))
    (hg : IsRelativeCondExp (iSup_le ℱ.le) μ u g) :
    Tendsto (fun j => eLpNorm (f j - g) p μ) atTop (𝓝 0) := by
  -- Sample `ℱ` at the times `n + k` for `n : ℕ`, which are cofinal in `ℤ` and lie above `k`.
  have hτ : Monotone (fun n : ℕ => (n : ℤ) + k) := Nat.mono_cast.add_const k
  have := ℱ.sigmaFiniteFiltration_comp_of_le (μ := μ) hτ
    fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  -- Both filtrations have the same supremum; `convert` uses this to transport `hg`.
  have h := ℱ.iSup_comp_of_tendsto_atTop hτ
    (tendsto_atTop_add_const_right _ k tendsto_natCast_atTop_atTop)
  have hlim := hu.tendsto_eLpNorm_of_isRelativeCondExp (ℱ := ℱ.comp hτ)
    (f := fun n => f (n + k)) hp hp_top
    (fun n => by
      convert hf _ (le_add_of_nonneg_left n.cast_nonneg) using 1
      exact ℱ.comp_apply hτ n) (by convert hg using 1)
  exact (tendsto_natCast_add_atTop_iff (x := fun j => eLpNorm (f j - g) p μ) k).1 hlim

end MeasureTheory.MemLp
