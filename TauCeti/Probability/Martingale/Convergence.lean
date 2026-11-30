/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Convergence
-- Non-public: `AntitoneLimit` supplies the a.e.-limit-existence lemma, and the generic
-- `AEStronglyMeasurable` / `ConditionalExpectation` helpers the `⨅`-measurability and L¹-continuity
-- steps — all used only in proofs, so they are not re-exported through the flagship path.
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Probability.Martingale.AntitoneLimit
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Martingale convergence theorems

Lévy's downward theorem for conditional expectations along a decreasing filtration, the `Lᵖ`
forms of Lévy's upward and downward theorems, and their `L¹` forms for functions with values in a
real Banach space.

This is the flagship of the reverse-martingale infrastructure: the finite-horizon reversal
(`Martingale/Reverse.lean`), the pathwise crossing adapters (`Martingale/Crossings/`), the
reverse-martingale upcrossing bound (`Crossings/Bounds.lean`), and the antitone-limit existence
result (`Martingale/AntitoneLimit.lean`) all feed into `tendsto_ae_condExp_iInf`.

## Main results

- `tendsto_ae_condExp_iInf`: Lévy's downward theorem — for antitone `𝔽`, the sequence
  `μ[f | 𝔽 n]` converges a.e. to `μ[f | ⨅ n, 𝔽 n]` (the reverse-martingale limit), spelled in
  the Mathlib convergence-API grammar (conclusion-first).
- `tendsto_eLpNorm_condExp_iInf`: the L¹ form of the same theorem — the convergence also holds in
  `L¹`, i.e. `eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ → 0`, the form most downstream
  analytic uses want; it mirrors Mathlib's upward `MeasureTheory.tendsto_eLpNorm_condExp`.
- `MemLp.tendsto_eLpNorm_condExp_iInf`: the `Lᵖ` form — for a real or complex `f ∈ Lᵖ` with
  `p < ∞`, the convergence holds in `Lᵖ`.
- `MemLp.tendsto_eLpNorm_condExp`: Lévy's upward theorem in `Lᵖ` — for a filtration `ℱ` and a
  real or complex `f ∈ Lᵖ` with `p < ∞`, `μ[f | ℱ n]` converges in `Lᵖ` to `μ[f | ⨆ n, ℱ n]`,
  upgrading Mathlib's `L¹` form `MeasureTheory.tendsto_eLpNorm_condExp`. Both `Lᵖ` forms reduce
  to the `L¹` forms by approximating `f` with simple functions.
- `MemLp.tendsto_eLpNorm_condExp_of_tendsto`: this common reduction, for any sequence of
  sub-σ-algebras `𝔽 n` and limit `m` — if `μ[g | 𝔽 n] → μ[g | m]` in `L¹` for every real `g`,
  then `μ[f | 𝔽 n] → μ[f | m]` in `Lᵖ` for a real or complex `f ∈ Lᵖ` with `p < ∞`, the complex
  case following from the real one by taking real and imaginary parts. Its bounded step
  `tendsto_eLpNorm_condExp_of_ae_bdd` upgrades `L¹` convergence to `Lᵖ` convergence, for `p < ∞`,
  for an essentially bounded function.
- `tendsto_eLpNorm_one_condExp_of_tendsto`: the Banach-valued `L¹` forms — if `μ[g | 𝔽 n]`
  converges to `μ[g | m]` in `L¹` for every real `g`, then so does `μ[f | 𝔽 n]` for every `f` with
  values in a real Banach space; with Mathlib's `MeasureTheory.tendsto_eLpNorm_condExp` this is
  Lévy's upward theorem in `L¹` for Banach-valued functions.
- `exists_forall_abs_measureReal_inter_sub_mul_le_of_forall_zero_or_one_iInf`: asymptotic
  independence along a decreasing filtration with `μ`-trivial intersection — for a measurable
  `A` and `ε > 0`, some `n` has `|μ (A ∩ B) - μ A * μ B| ≤ ε` for every `𝔽 n`-measurable `B`.
- `measure_inter_eq_mul_of_forall_zero_or_one_iInf`: factorization along a decreasing filtration
  with `μ`-trivial intersection — if `B' n` is `𝔽 n`-measurable with `μ (B' n)` and `μ (A ∩ B' n)`
  independent of `n`, then `μ (A ∩ B) = μ A * μ B`.
- `condExp_inter_ae_eq_mul_iInf`: the conditional form of this factorization, for an arbitrary
  tail — if the tail-conditional expectations of the indicators of `B' n` and `A ∩ B' n` do not
  depend on `n`, then the corresponding conditional expectations for `A` and `B` factorize.

## References

* Kallenberg, *Probabilistic Symmetries and Invariance Principles* (2005), Section 1
* Durrett, *Probability: Theory and Examples* (2019), Section 5.5
* Williams, *Probability with Martingales* (1991), Theorem 12.12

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
pass avoids running that step twice; the public `tendsto_ae_condExp_iInf` and
`tendsto_eLpNorm_condExp_iInf` are its two projections. -/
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

/-- **Conditional expectation converges along a decreasing filtration (Lévy's downward theorem).**

For a decreasing filtration `𝔽ₙ`, the sequence `μ[f | 𝔽ₙ]` converges almost surely to
`μ[f | ⨅ₙ 𝔽ₙ]` — the reverse-martingale (Lévy downward) limit. As in Mathlib's upward
`MeasureTheory.tendsto_ae_condExp`, no integrability hypothesis is needed: `condExp` vanishes on
non-integrable arguments, so the statement is trivial there. -/
theorem tendsto_ae_condExp_iInf [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω)) (f : Ω → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => μ[f | 𝔽 n] ω)
      atTop
      (𝓝 (μ[f | ⨅ n, 𝔽 n] ω)) :=
  (tendsto_ae_and_eLpNorm_condExp_iInf h_filtration h_le0 f).1

/-- **Conditional expectation converges in `L¹` along a decreasing filtration (Lévy's downward
theorem, `L¹` form).**

For a decreasing filtration `𝔽ₙ`, the sequence `μ[f | 𝔽ₙ]` converges in `L¹` to `μ[f | ⨅ₙ 𝔽ₙ]`.
This upgrades the almost-everywhere statement `tendsto_ae_condExp_iInf`: the conditional
expectations `μ[f | 𝔽ₙ]` of a fixed integrable function form a uniformly integrable family, so
their a.e. convergence is convergence in `L¹` by Vitali's theorem. As in Mathlib's upward
`MeasureTheory.tendsto_eLpNorm_condExp`, which this is the downward analogue of, no integrability
hypothesis is needed: `condExp` vanishes on non-integrable arguments, so the statement is trivial
there. -/
theorem tendsto_eLpNorm_condExp_iInf [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω)) (f : Ω → ℝ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) 1 μ) atTop (𝓝 0) :=
  (tendsto_ae_and_eLpNorm_condExp_iInf h_filtration h_le0 f).2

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
  · exact tendsto_eLpNorm_of_tendsto_eLpNorm_one hp1 h_L1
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

/-- The real case of `MemLp.tendsto_eLpNorm_condExp_of_tendsto`. -/
private theorem tendsto_eLpNorm_condExp_of_tendsto_real [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → ℝ} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  rcases le_total p 1 with hp1 | hp1
  · exact tendsto_eLpNorm_of_tendsto_eLpNorm_one hp1 (h_L1 f)
  -- For `1 ≤ p`, approximate `f` by a simple, hence bounded, function `g` up to `ε / 3`. The
  -- bounded case handles `g`, and `μ[· | m]` contracts the `Lᵖ` seminorm, so `f - g` contributes at
  -- most `ε / 3` at each of the two levels.
  have hfi : Integrable f μ := hf.integrable hp1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, hg⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp hε3.ne'
  obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  have hgi : Integrable g μ := hg.integrable hp1
  have hg_bdd : ∀ᵐ ω ∂μ, |g ω| ≤ C := ae_of_all _ fun ω => Real.norm_eq_abs (g ω) ▸ hC ω
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_condExp_of_ae_bdd hp hg_bdd (h_L1 g)) (ε / 3) hε3] with n hn
  have h_split : μ[f | 𝔽 n] - μ[f | m] =ᵐ[μ]
      (μ[⇑g | 𝔽 n] - μ[⇑g | m]) + (μ[f - ⇑g | 𝔽 n] - μ[f - ⇑g | m]) := by
    filter_upwards [condExp_sub hfi hgi (𝔽 n), condExp_sub hfi hgi m] with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
    ring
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
and a real or complex `f ∈ Lᵖ` the convergence holds in `Lᵖ`. This is the common step of Lévy's
upward and downward theorems in `Lᵖ`. -/
theorem MemLp.tendsto_eLpNorm_condExp_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Ω → 𝕜} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ) atTop (𝓝 0) := by
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp [condExp_of_not_integrable hfi]
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- Conditional expectation commutes with the real and imaginary parts, and the norm of a scalar
  -- is at most the sum of the absolute values of these parts, so the real case applies to each.
  set re' : Ω → ℝ := fun ω => RCLike.re (f ω)
  set im' : Ω → ℝ := fun ω => RCLike.im (f ω)
  have h_lim := ENNReal.Tendsto.const_mul
    ((tendsto_eLpNorm_condExp_of_tendsto_real h_L1 hp hf.re).add
      (tendsto_eLpNorm_condExp_of_tendsto_real h_L1 hp hf.im))
    (.inr p.LpAddConst_lt_top.ne)
  rw [add_zero, mul_zero] at h_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ => zero_le)
    fun n => ?_
  have hsm (u : Ω → ℝ) : AEStronglyMeasurable (μ[u | 𝔽 n] - μ[u | m]) μ :=
    (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
  calc eLpNorm (μ[f | 𝔽 n] - μ[f | m]) p μ
      ≤ eLpNorm ((fun ω => ‖(μ[re' | 𝔽 n] - μ[re' | m]) ω‖) +
          fun ω => ‖(μ[im' | 𝔽 n] - μ[im' | m]) ω‖) p μ := by
        refine eLpNorm_mono_ae (integrable_condExp.sub integrable_condExp).aestronglyMeasurable ?_
        filter_upwards [RCLike.reCLM.comp_condExp_comm (m := 𝔽 n) hfi,
          RCLike.reCLM.comp_condExp_comm (m := m) hfi,
          RCLike.imCLM.comp_condExp_comm (m := 𝔽 n) hfi,
          RCLike.imCLM.comp_condExp_comm (m := m) hfi] with ω h₁ h₂ h₃ h₄
        simp only [Function.comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply] at h₁ h₂ h₃ h₄
        simpa [h₁, h₂, h₃, h₄, re', im', Function.comp_def, abs_of_nonneg, add_nonneg] using
          RCLike.norm_le_abs_re_add_abs_im ((μ[f | 𝔽 n] - μ[f | m]) ω)
    _ ≤ p.LpAddConst * (eLpNorm (μ[re' | 𝔽 n] - μ[re' | m]) p μ +
          eLpNorm (μ[im' | 𝔽 n] - μ[im' | m]) p μ) := by
        refine (eLpNorm_add_le' p).trans_eq ?_
        rw [eLpNorm_norm _ (hsm re'), eLpNorm_norm _ (hsm im')]

/-- **Conditional expectation converges in `Lᵖ` along a decreasing filtration (Lévy's downward
theorem, `Lᵖ` form).**

For a decreasing filtration `𝔽ₙ`, a finite exponent `p` and a real or complex `f ∈ Lᵖ`, the
sequence `μ[f | 𝔽ₙ]` converges in `Lᵖ` to `μ[f | ⨅ₙ 𝔽ₙ]`. For `p = 1` the integrability
hypothesis is superfluous; see `tendsto_eLpNorm_condExp_iInf`. -/
theorem MemLp.tendsto_eLpNorm_condExp_iInf [IsFiniteMeasure μ] {𝔽 : ℕ → MeasurableSpace Ω}
    (h_filtration : Antitone 𝔽) (h_le0 : 𝔽 0 ≤ (inferInstance : MeasurableSpace Ω))
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞)
    {f : Ω → 𝕜} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | ⨅ n, 𝔽 n]) p μ) atTop (𝓝 0) :=
  hf.tendsto_eLpNorm_condExp_of_tendsto
    (MeasureTheory.tendsto_eLpNorm_condExp_iInf h_filtration h_le0) hp

/-- **Conditional expectation converges in `Lᵖ` along a filtration (Lévy's upward theorem, `Lᵖ`
form).**

For a filtration `ℱ`, a finite exponent `p` and a real or complex `f ∈ Lᵖ`, the sequence
`μ[f | ℱ n]` converges in `Lᵖ` to `μ[f | ⨆ n, ℱ n]`. This upgrades Mathlib's `L¹` form
`MeasureTheory.tendsto_eLpNorm_condExp`, where no integrability hypothesis is needed. -/
theorem MemLp.tendsto_eLpNorm_condExp [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞)
    {f : Ω → 𝕜} (hf : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (μ[f | ℱ n] - μ[f | ⨆ n, ℱ n]) p μ) atTop (𝓝 0) :=
  hf.tendsto_eLpNorm_condExp_of_tendsto
    (fun g => MeasureTheory.tendsto_eLpNorm_condExp g) hp

/-- `L¹` convergence of the conditional expectations of a simple function with values in a real
Banach space, given the `L¹` convergence of those of every real function. -/
private theorem tendsto_eLpNorm_one_condExp_simpleFunc_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : @SimpleFunc Ω mΩ E) :
    Tendsto (fun n => eLpNorm (μ[⇑g | 𝔽 n] - μ[⇑g | m]) 1 μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    -- The indicator of `s` with value `c` is the real indicator of `s` times `c`, and conditional
    -- expectation commutes with the bounded linear map `a ↦ a • c`.
    set φ : Ω → ℝ := s.indicator fun _ => 1
    set T : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ c
    have hφ : Integrable φ μ := (integrable_const 1).indicator hs
    have hTφ : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) =
        T ∘ φ := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [φ, T, hω]
    have hlim := ENNReal.Tendsto.const_mul (a := (‖c‖₊ : ℝ≥0∞)) (h_L1 φ)
      (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [hTφ]
    refine (eLpNorm_congr_ae ((T.comp_condExp_comm (m := 𝔽 n) hφ).symm.sub
      (T.comp_condExp_comm (m := m) hφ).symm)).le.trans ?_
    have hm : AEStronglyMeasurable (T ∘ μ[φ | 𝔽 n] - T ∘ μ[φ | m]) μ :=
      (T.continuous.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable).sub
        (T.continuous.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm (ae_of_all _ fun ω => ?_) 1).trans_eq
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
    exact eLpNorm_add_le le_rfl

/-- **`L¹` convergence of Banach-valued conditional expectations.** If, for every real function
`g`, `μ[g | 𝔽 n]` converges to `μ[g | m]` in `L¹`, then for every function `f` with values in a
real Banach space `μ[f | 𝔽 n]` converges to `μ[f | m]` in `L¹`. With Mathlib's
`MeasureTheory.tendsto_eLpNorm_condExp` this is Lévy's upward theorem in `L¹` for Banach-valued
functions, and with `MeasureTheory.tendsto_eLpNorm_condExp_iInf` Lévy's downward theorem.

The indicator `𝟙_s c` of a measurable set with value `c` has conditional expectations
`μ[𝟙_s | 𝔽 n] • c`, so the real case handles it; sums of such indicators are the simple functions,
which approximate `f` in `L¹`, and conditional expectation contracts the `L¹` seminorm. -/
theorem tendsto_eLpNorm_one_condExp_of_tendsto [IsFiniteMeasure μ]
    {𝔽 : ℕ → MeasurableSpace Ω} {m : MeasurableSpace Ω}
    (h_L1 : ∀ g : Ω → ℝ, Tendsto (fun n => eLpNorm (μ[g | 𝔽 n] - μ[g | m]) 1 μ) atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    Tendsto (fun n => eLpNorm (μ[f | 𝔽 n] - μ[f | m]) 1 μ) atTop (𝓝 0) := by
  -- The local `m` would otherwise be found as the measurable structure of `Ω`.
  let _ : MeasurableSpace Ω := mΩ
  -- Without integrability every conditional expectation of `f` vanishes.
  by_cases hfi : Integrable f μ
  swap
  · simp [condExp_of_not_integrable hfi]
  -- Approximate `f` by a simple function `g` up to `ε / 3`; `f - g` contributes at most `ε / 3`
  -- at each of the two levels.
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, -⟩ :=
    (memLp_one_iff_integrable.2 hfi).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε3.ne'
  have hgi : Integrable g μ := SimpleFunc.integrable_of_isFiniteMeasure g
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_one_condExp_simpleFunc_of_tendsto h_L1 g) (ε / 3) hε3] with n hn
  have h_split : μ[f | 𝔽 n] - μ[f | m] =ᵐ[μ]
      (μ[⇑g | 𝔽 n] - μ[⇑g | m]) + (μ[f - ⇑g | 𝔽 n] - μ[f - ⇑g | m]) := by
    filter_upwards [condExp_sub hfi hgi (𝔽 n), condExp_sub hfi hgi m] with ω h₁ h₂
    simp only [Pi.add_apply, Pi.sub_apply, h₁, h₂]
    abel
  have h_fg : ∀ m' : MeasurableSpace Ω, eLpNorm (μ[f - ⇑g | m']) 1 μ ≤ ε / 3 := fun m' =>
    (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans hfg.le
  calc eLpNorm (μ[f | 𝔽 n] - μ[f | m]) 1 μ
      ≤ eLpNorm (μ[⇑g | 𝔽 n] - μ[⇑g | m]) 1 μ
          + (eLpNorm (μ[f - ⇑g | 𝔽 n]) 1 μ + eLpNorm (μ[f - ⇑g | m]) 1 μ) := by
        rw [eLpNorm_congr_ae h_split]
        refine (eLpNorm_add_le le_rfl).trans ?_
        gcongr
        exact eLpNorm_sub_le le_rfl
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_fg
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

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

end MeasureTheory
