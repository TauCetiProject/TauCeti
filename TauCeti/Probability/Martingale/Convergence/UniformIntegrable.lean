/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LimitProcess
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.VectorMeasure.Basic
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.Convergence.RadonNikodym
import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Topology.UniformSpace.Cauchy

/-!
# Closed and uniformly integrable martingales on a general time set

A martingale `X` is closed by an integrable `Z` if `X t = P[Z | 𝓕 t]` almost surely for every time
`t`. This file proves that uniformly integrable martingales with values in a Banach space with the
Radon–Nikodým property are closed, and that closed martingales with right-continuous paths converge
almost surely as time tends to infinity. The time set is a linear order whose order topology is
second countable, such as `ℕ`, `ℝ≥0` or a closed interval; for the existence of `Z` any directed
preorder will do. The measure is finite.
Lévy's upward theorem in `L¹` for real functions is proved here for any preorder.

A right-continuous closed martingale has a terminal value `X_∞`, Mathlib's `𝓕.limitProcess X P`: the
paths converge to it almost surely, it closes the martingale, and, for `p ≥ 1`, its `Lᵖ` norm is the
supremum of the `Lᵖ` norms of the `X t`. Hence `X_∞` determines `X` up to modification; for
martingales bounded in `L²`, the inner product of the terminal values is the one used on the space
of square-integrable martingales. Each result is stated for a martingale closed by a given `Z`, with
values in any Banach space, and then for a uniformly integrable martingale with values in a space
with the Radon–Nikodým property. Additivity of the terminal value is Mathlib's
`MeasureTheory.Filtration.limitProcess_add`, applied to
`MeasureTheory.Martingale.hasLimitProcess_of_ae_eq_condExp` or
`MeasureTheory.Martingale.hasLimitProcess_of_uniformIntegrable`.

Hilbert spaces, and more generally reflexive spaces, have the Radon–Nikodým property
(`TauCeti.hasRNP_of_surjective_inclusionInDoubleDual`). It is needed to close a uniformly integrable
martingale, but not for the convergence of a closed one or the properties of its terminal value.

## Main results

* `MeasureTheory.Martingale.exists_ae_eq_condExp_of_uniformIntegrable`: a uniformly integrable
  martingale on a directed index set is closed by a function `Z` measurable for `⨆ i, 𝓕 i`, to which
  it converges in `L¹`.
* `MeasureTheory.Filtration.tendsto_eLpNorm_condExp_iSup`: Lévy's upward theorem in `L¹` for the
  conditional expectations of a real function along a filtration indexed by any preorder.
* `MeasureTheory.Martingale.ae_tendsto_condExp_iSup`: a right-continuous martingale closed by `Z`
  converges almost surely to `P[Z | ⨆ i, 𝓕 i]`.
* `MeasureTheory.Martingale.ae_tendsto_limitProcess_of_ae_eq_condExp`,
  `MeasureTheory.Martingale.condExp_limitProcess_ae_eq_of_ae_eq_condExp`,
  `MeasureTheory.Martingale.iSup_eLpNorm_eq_eLpNorm_limitProcess_of_ae_eq_condExp`,
  `MeasureTheory.Martingale.tendsto_eLpNorm_limitProcess_of_ae_eq_condExp`: the terminal value of a
  right-continuous closed martingale is its almost sure limit and closes it, with its `Lᵖ` norm for
  `p ≥ 1` and convergence to it in `Lᵖ` for `p < ∞` when it belongs to `Lᵖ`.
* `MeasureTheory.Martingale.lintegral_iSup_eNorm_rpow_le_limitProcess_of_ae_eq_condExp`: Doob's `Lᵖ`
  inequality `E[sup_t ‖X_t‖ ^ p] ≤ (p / (p - 1)) ^ p E[‖X_∞‖ ^ p]` for a right-continuous closed
  martingale and `1 < p < ∞`.
* `MeasureTheory.Martingale.ae_tendsto_limitProcess`,
  `MeasureTheory.Martingale.condExp_limitProcess_ae_eq`,
  `MeasureTheory.Martingale.iSup_eLpNorm_eq_eLpNorm_limitProcess`,
  `MeasureTheory.Martingale.tendsto_eLpNorm_limitProcess`,
  `MeasureTheory.Martingale.lintegral_iSup_eNorm_rpow_le_limitProcess`: the same results for a
  right-continuous uniformly integrable martingale.

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter II.
* J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter V.

## Provenance

The statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025-2026 Rémy Degenne: files
`BrownianMotion/Auxiliary/ClosedMartingale.lean` by Rémy Degenne, declaration
`Martingale.exists_ae_eq_condExp_of_uniformIntegrable`, and
`BrownianMotion/StochasticIntegral/UniformIntegrable.lean` by Rémy Degenne, with code by Etienne
Marion, Yongxi Lin, WojciechCzernous, Kexing Ying, YanYablonovskiy and Pietro Monticone, section
"Uniformly integrable martingales". The proofs of the declarations about `limitProcess` are adapted
from the second file; the closing theorem and the almost sure convergence are proved differently.
The theorem `MeasureTheory.Filtration.tendsto_eLpNorm_condExp_iSup` is not taken from there.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Martingale

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section Closed

variable [Preorder ι] [IsDirectedOrder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}

/-- In a space with the Radon–Nikodým property, a uniformly integrable martingale indexed by a
nonempty directed preorder converges in `L¹`. -/
private theorem exists_memLp_tendsto_eLpNorm_of_uniformIntegrable [Nonempty ι]
    (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P) (hUI : UniformIntegrable X 1 P) :
    ∃ Z : Ω → E, MemLp Z 1 P ∧ Tendsto (fun i ↦ eLpNorm (X i - Z) 1 P) atTop (𝓝 0) := by
  have := hE.completeSpace
  have hX1 (i : ι) : MemLp (X i) 1 P := memLp_one_iff_integrable.2 (hX.integrable i)
  -- It suffices to prove convergence along monotone sequences of times.
  suffices h : CauchySeq fun i ↦ (hX1 i).toLp (X i) by
    obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete h
    refine ⟨Z, Lp.memLp Z, ?_⟩
    rw [← Lp.toLp_coeFn Z (Lp.memLp Z), Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at hZ
    exact hZ
  refine TauCeti.cauchySeq_of_forall_monotone_seq fun u hu ↦ ?_
  have hXu : Martingale (fun n ↦ X (u n)) (𝓕.comp hu) P := hX.comp hu
  have hUIu : UniformIntegrable (fun n ↦ X (u n)) 1 P := hUI.comp u
  have hEu := @TauCeti.HasRNP.hasRNPWith E _ _ hE Ω (⨆ n, 𝓕.comp hu n)
    (P.trim (iSup_le (𝓕.comp hu).le)) _
  -- On a finite measure space every family is uniformly tight.
  obtain ⟨g, -, hg1, -, -, hg⟩ :=
    hXu.martingaleOnCover.exists_tendsto_eLpNorm_of_hasRNPWith_of_uniformIntegrable hEu le_rfl
      ENNReal.one_ne_top hUIu fun ε _ ↦ ⟨univ, measure_ne_top _ _, fun _ ↦ by simp⟩
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hX1 (u n)) g hg1).2 hg).cauchySeq

/-- **Uniformly integrable martingales are closed.** In a space with the Radon–Nikodým property, a
uniformly integrable martingale `X` indexed by a directed preorder is closed by an integrable `Z`
which is measurable for `⨆ i, 𝓕 i`: `X i = P[Z | 𝓕 i]` almost surely for every `i`. Moreover `X`
converges to `Z` in `L¹`. -/
theorem exists_ae_eq_condExp_of_uniformIntegrable (hE : TauCeti.HasRNP E)
    (hX : Martingale X 𝓕 P) (hUI : UniformIntegrable X 1 P) :
    ∃ Z : Ω → E, StronglyMeasurable[⨆ i, 𝓕 i] Z ∧ Integrable Z P ∧ (∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) ∧
      Tendsto (fun i ↦ eLpNorm (X i - Z) 1 P) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, stronglyMeasurable_zero, integrable_zero _ _ _, isEmptyElim,
      by simp [atTop.filter_eq_bot_of_isEmpty]⟩
  have := hE.completeSpace
  have hle : ⨆ i, 𝓕 i ≤ mΩ := iSup_le 𝓕.le
  obtain ⟨Z, hZ, hlim⟩ := exists_memLp_tendsto_eLpNorm_of_uniformIntegrable hE hX hUI
  have hZint : Integrable Z P := memLp_one_iff_integrable.1 hZ
  have hXZ (i : ι) : X i =ᵐ[P] P[Z | 𝓕 i] :=
    (hX.martingaleOnCover.isRelativeCondExp_of_tendsto_eLpNorm le_rfl hlim i).ae_eq_condExp hZint
  -- Conditioning the limit on `⨆ i, 𝓕 i` makes it measurable, and changes neither property.
  refine ⟨P[Z | ⨆ i, 𝓕 i], stronglyMeasurable_condExp, integrable_condExp, fun i ↦
    (hXZ i).trans (condExp_condExp_of_le (le_iSup (fun i ↦ 𝓕 i) i) hle).symm, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ ?_
  rw [eLpNorm_sub_comm, eLpNorm_sub_comm (X i)]
  exact TauCeti.MeasureTheory.eLpNorm_condExp_sub_le hle hZint
    ((hX.stronglyAdapted i).mono (le_iSup (fun i ↦ 𝓕 i) i)).aestronglyMeasurable
    (hX.integrable i) le_rfl

/-- **Lévy's upward theorem in `L¹` on an arbitrary time set.** On a finite measure space, the
conditional expectations of a real function `g` on the σ-algebras of a filtration indexed by any
preorder converge in `L¹` to its conditional expectation on their supremum. If `atTop` is countably
generated, `MeasureTheory.MemLp.tendsto_eLpNorm_condExp` gives the convergence in `Lᵖ`, `p < ∞`, for
functions in `Lᵖ` with values in a Banach space. -/
theorem _root_.MeasureTheory.Filtration.tendsto_eLpNorm_condExp_iSup {ι : Type*} [Preorder ι]
    (𝓕 : Filtration ι mΩ) (g : Ω → ℝ) :
    Tendsto (fun t ↦ eLpNorm (P[g | 𝓕 t] - P[g | ⨆ t, 𝓕 t]) 1 P) atTop (𝓝 0) := by
  rcases (atTop : Filter ι).eq_or_neBot with hι | hι
  · simp [hι]
  obtain ⟨_, _⟩ := atTop_neBot_iff.1 hι
  by_cases hg : Integrable g P
  swap
  · simp [condExp_of_not_integrable hg]
  have hle : ⨆ t, 𝓕 t ≤ mΩ := iSup_le 𝓕.le
  obtain ⟨Z, hZm, hZint, hZ, hlim⟩ :=
    (martingale_condExp g 𝓕 P).exists_ae_eq_condExp_of_uniformIntegrable
      (TauCeti.hasRNP_rclike ℝ) hg.uniformIntegrable_condExp_filtration
  -- The limit `Z` has the same integrals as `g` over the sets of every `𝓕 t`, hence of `⨆ t, 𝓕 t`.
  suffices h : Z =ᵐ[P] P[g | ⨆ t, 𝓕 t] from hlim.congr fun t ↦ eLpNorm_congr_ae (.sub .rfl h)
  refine ae_eq_of_ae_eq_trim (hm := hle) <| Integrable.ae_eq_of_withDensityᵥ_eq
    (hZint.trim hle hZm) (integrable_condExp.trim hle stronglyMeasurable_condExp) <|
    VectorMeasure.ext_of_iSup_eq 𝓕.mono'.directed_le rfl fun t s hs ↦ ?_
  have hs' : MeasurableSet[⨆ t, 𝓕 t] s := le_iSup (fun t ↦ 𝓕 t) t s hs
  rw [withDensityᵥ_apply (hZint.trim hle hZm) hs',
    withDensityᵥ_apply (integrable_condExp.trim hle stronglyMeasurable_condExp) hs',
    ← setIntegral_trim hle hZm hs', ← setIntegral_trim hle stronglyMeasurable_condExp hs',
    setIntegral_condExp hle hg hs', ← setIntegral_condExp (𝓕.le t) hZint hs,
    ← setIntegral_condExp (𝓕.le t) hg hs]
  exact integral_congr_ae (ae_restrict_of_ae (hZ t).symm)

end Closed

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}

section Convergence

variable [CompleteSpace E]

/-- Maximal inequality for the increments after time `s` of a right-continuous martingale closed
by `Z`. -/
private theorem mul_measure_exists_norm_sub_lt_le (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZint : Integrable Z P)
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) (s : ι) (ε : ℝ≥0) :
    ε * P {ω | ∃ i ≥ s, (ε : ℝ) < ‖X i ω - X s ω‖} ≤ eLpNorm (X s - Z) 1 P := by
  -- `X i - X s`, for `i ≥ s`, is a right-continuous martingale on the interval `[s, ∞)`.
  have hval : Monotone (Subtype.val : Ici s → ι) := fun _ _ h ↦ h
  let 𝓖 : Filtration (Ici s) mΩ := 𝓕.comp hval
  have hXs : Martingale (fun _ : Ici s ↦ X s) 𝓖 P := by
    refine martingale_const_fun 𝓖 P ?_ (hX.integrable s)
    simpa [𝓖] using hX.stronglyAdapted s
  have hY : Martingale (fun i : Ici s ↦ X i - X s) 𝓖 P := (hX.comp hval).sub hXs
  have hYRC : ∀ᵐ ω ∂P, IsRightContinuous fun i : Ici s ↦ (X i - X s) ω := by
    filter_upwards [hRC] with ω hω i
    exact ((hω i).comp continuous_subtypeVal.continuousWithinAt fun j hj ↦ hj).sub
      continuousWithinAt_const
  have hset : {ω | ∃ i ≥ s, (ε : ℝ) < ‖X i ω - X s ω‖} =
      {ω | ∃ i : Ici s, (ε : ℝ) < ‖(X i - X s) ω‖} := by
    ext ω
    simp
  rw [hset]
  refine (hY.mul_measure_exists_norm_lt_le_iSup hYRC ε).trans (iSup_le fun i ↦ ?_)
  -- `X i` is the conditional expectation of `Z`, and `X s` is measurable for `𝓕 i`.
  rw [eLpNorm_congr_ae ((hZ i).sub .rfl), eLpNorm_sub_comm (X s)]
  exact TauCeti.MeasureTheory.eLpNorm_condExp_sub_le (𝓕.le i) hZint
    ((hX.stronglyAdapted s).mono (𝓕.mono i.property)).aestronglyMeasurable (hX.integrable s) le_rfl

/-- If a right-continuous martingale `X` is closed by its limit `W` in `L¹`, then almost surely `X`
stays at distance at most `2 ε` from `W` after some time. -/
private theorem ae_exists_forall_norm_sub_le [Nonempty ι] (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {W : Ω → E} (hWint : Integrable W P)
    (hXW : ∀ i, X i =ᵐ[P] P[W | 𝓕 i])
    (hL1 : Tendsto (fun i ↦ eLpNorm (X i - W) 1 P) atTop (𝓝 0)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ s, ∀ i ≥ s, ‖X i ω - W ω‖ ≤ 2 * ε := by
  rw [ae_iff]
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hbound (s : ι) : ε * P {ω | ¬ ∃ s, ∀ i ≥ s, ‖X i ω - W ω‖ ≤ 2 * ε} ≤
      eLpNorm (X s - W) 1 P + eLpNorm (X s - W) 1 P := by
    have hsub : {ω | ¬ ∃ s, ∀ i ≥ s, ‖X i ω - W ω‖ ≤ 2 * ε} ⊆
        {ω | ∃ i ≥ s, (ε : ℝ) < ‖X i ω - X s ω‖} ∪ {ω | (ε : ℝ≥0∞) ≤ ‖(X s - W) ω‖ₑ} := by
      intro ω hω
      simp only [mem_ofPred_eq, not_exists, not_forall, not_le] at hω
      obtain ⟨i, hi, hlt⟩ := hω s
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_le] at hnot
      have h₁ := hnot.1 i hi
      have h₂ : ‖X s ω - W ω‖ < ε := by simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hnot.2
      linarith [norm_sub_le_norm_sub_add_norm_sub (X i ω) (X s ω) (W ω)]
    calc ε * P {ω | ¬ ∃ s, ∀ i ≥ s, ‖X i ω - W ω‖ ≤ 2 * ε}
        ≤ ε * (P {ω | ∃ i ≥ s, (ε : ℝ) < ‖X i ω - X s ω‖} +
            P {ω | (ε : ℝ≥0∞) ≤ ‖(X s - W) ω‖ₑ}) := by
          gcongr
          exact (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ eLpNorm (X s - W) 1 P + eLpNorm (X s - W) 1 P := by
          rw [mul_add]
          refine add_le_add (hX.mul_measure_exists_norm_sub_lt_le hRC hWint hXW s ε) ?_
          have hm : AEStronglyMeasurable (X s - W) P :=
            ((hX.integrable s).sub hWint).aestronglyMeasurable
          rw [eLpNorm_one_eq_lintegral_eNorm hm]
          exact mul_meas_ge_le_lintegral₀ hm.eNorm _
  have hzero : ε * P {ω | ¬ ∃ s, ∀ i ≥ s, ‖X i ω - W ω‖ ≤ 2 * ε} ≤ 0 :=
    ge_of_tendsto' (by simpa using hL1.add hL1) hbound
  exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hzero)).resolve_left hε0

/-- **Convergence of closed martingales.** If a martingale `X` with almost surely right-continuous
paths is closed by `Z`, that is `X i = P[Z | 𝓕 i]` almost surely for every `i`, then almost surely
`X i` tends to `P[Z | ⨆ i, 𝓕 i]` as `i` tends to infinity. -/
theorem ae_tendsto_condExp_iSup (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 ((P[Z | ⨆ i, 𝓕 i]) ω)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [atTop.filter_eq_bot_of_isEmpty]
  -- Replace `Z` by `W = P[Z | ⨆ i, 𝓕 i]`, which is integrable and is the limit of `X` in `L¹`.
  set W : Ω → E := P[Z | ⨆ i, 𝓕 i]
  have hWint : Integrable W P := integrable_condExp
  have hXW (i : ι) : X i =ᵐ[P] P[W | 𝓕 i] :=
    (hZ i).trans (condExp_condExp_of_le (le_iSup (fun i ↦ 𝓕 i) i) (iSup_le 𝓕.le)).symm
  have hL1 : Tendsto (fun i ↦ eLpNorm (X i - W) 1 P) atTop (𝓝 0) := by
    refine ((memLp_one_iff_integrable.2 hWint).tendsto_eLpNorm_condExp (ℱ := 𝓕)
      ENNReal.one_ne_top).congr fun i ↦ ?_
    rw [condExp_of_stronglyMeasurable (iSup_le 𝓕.le) stronglyMeasurable_condExp hWint]
    exact eLpNorm_congr_ae ((hXW i).symm.sub .rfl)
  -- For every `ε > 0`, almost surely `X` stays at distance at most `2 ε` from `W` after some time.
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ s, ∀ i ≥ s, ‖X i ω - W ω‖ ≤ 2 * ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) :=
    ae_all_iff.2 fun n ↦ hX.ae_exists_forall_norm_sub_le hRC hWint hXW hL1 (by positivity)
  filter_upwards [hall] with ω hω
  refine Metric.tendsto_atTop.2 fun η hη ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hη)
  obtain ⟨s, hs⟩ := hω n
  refine ⟨s, fun i hi ↦ ?_⟩
  rw [dist_eq_norm]
  refine (hs i hi).trans_lt ?_
  push_cast
  rw [← one_div]
  linarith

/-- If a martingale `X` with almost surely right-continuous paths is closed by an integrable `Z`
which is almost everywhere strongly measurable for `⨆ i, 𝓕 i`, then `X` tends to `Z` almost surely
at infinity. -/
theorem ae_tendsto_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E}
    (hZm : AEStronglyMeasurable[⨆ i, 𝓕 i] Z P) (hZint : Integrable Z P)
    (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (Z ω)) := by
  filter_upwards [hX.ae_tendsto_condExp_iSup hRC hZ,
    condExp_of_aestronglyMeasurable' (iSup_le 𝓕.le) hZm hZint] with ω h₁ h₂
  rwa [← h₂]

/-- The terminal value of a martingale with almost surely right-continuous paths closed by `Z` is
`P[Z | ⨆ i, 𝓕 i]`. -/
theorem limitProcess_ae_eq_condExp_iSup [Nonempty ι] (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) :
    𝓕.limitProcess X P =ᵐ[P] P[Z | ⨆ i, 𝓕 i] :=
  𝓕.limitProcess_ae_eq stronglyMeasurable_condExp (hX.ae_tendsto_condExp_iSup hRC hZ)

/-! ### The terminal value of a closed martingale -/

/-- A closed martingale with almost surely right-continuous paths converges almost surely to a
function which is measurable for `⨆ i, 𝓕 i`. -/
theorem hasLimitProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) :
    𝓕.HasLimitProcess X P :=
  ⟨P[Z | ⨆ i, 𝓕 i], stronglyMeasurable_condExp, hX.ae_tendsto_condExp_iSup hRC hZ⟩

/-- A closed martingale with almost surely right-continuous paths converges almost surely to its
terminal value. -/
theorem ae_tendsto_limitProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X P ω)) :=
  (hX.hasLimitProcess_of_ae_eq_condExp hRC hZ).ae_tendsto_limitProcess

/-- The terminal value of a closed martingale with almost surely right-continuous paths closes it:
`P[X_∞ | 𝓕 t] = X t` almost surely. -/
theorem condExp_limitProcess_ae_eq_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    (t : ι) : P[𝓕.limitProcess X P | 𝓕 t] =ᵐ[P] X t := by
  have : Nonempty ι := ⟨t⟩
  exact (condExp_congr_ae (hX.limitProcess_ae_eq_condExp_iSup hRC hZ)).trans
    ((condExp_condExp_of_le (le_iSup (fun i ↦ 𝓕 i) t) (iSup_le 𝓕.le)).trans (hZ t).symm)

/-- The terminal value of a closed martingale with almost surely right-continuous paths is
integrable. -/
theorem integrable_limitProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i]) :
    Integrable (𝓕.limitProcess X P) P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- without times, the terminal value is measurable for the trivial σ-algebra, hence constant
    have h := 𝓕.stronglyMeasurable_limitProcess (X := X) (P := P)
    rw [iSup_of_empty] at h
    obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.1 h
    exact hc ▸ integrable_const c
  exact integrable_condExp.congr (hX.limitProcess_ae_eq_condExp_iSup hRC hZ).symm

/-- For a closed martingale `X` with almost surely right-continuous paths and `p ≥ 1`, the `Lᵖ`
norm of the terminal value is the supremum of the `Lᵖ` norms of the `X t`. Both may be infinite. -/
theorem iSup_eLpNorm_eq_eLpNorm_limitProcess_of_ae_eq_condExp [Nonempty ι] (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ⨆ t, eLpNorm (X t) p P = eLpNorm (𝓕.limitProcess X P) p P := by
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rw [← eLpNorm_congr_ae (hX.condExp_limitProcess_ae_eq_of_ae_eq_condExp hRC hZ t)]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  · exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall (le_iSup fun t ↦ eLpNorm (X t) p P))
      (fun t ↦ (hX.integrable t).aestronglyMeasurable)
      (hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ).aestronglyMeasurable
      (hX.ae_tendsto_limitProcess_of_ae_eq_condExp hRC hZ)

/-- **Doob's `Lᵖ` maximal inequality** with the terminal value, for a closed martingale `X` with
almost surely right-continuous paths and `1 < p < ∞`:
`E[sup_t ‖X_t‖ ^ p] ≤ (p / (p - 1)) ^ p E[‖X_∞‖ ^ p]`. Both sides may be infinite. -/
theorem lintegral_iSup_eNorm_rpow_le_limitProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ p ∂P := by
  refine (hX.lintegral_iSup_eNorm_rpow_le_iSup hRC hp).trans
    (mul_le_mul_right (iSup_le fun t ↦ ?_) _)
  refine (lintegral_congr_ae ?_).trans_le
    (TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (m := 𝓕 t) _ hp.le)
  filter_upwards [hX.condExp_limitProcess_ae_eq_of_ae_eq_condExp hRC hZ t] with ω hω
  rw [hω]

/-- A closed martingale with almost surely right-continuous paths whose terminal value is in `Lᵖ`,
`p < ∞`, converges to it in `Lᵖ`. If `p ≥ 1`, the terminal value is in `Lᵖ` as soon as the
martingale is bounded in `Lᵖ`, by
`MeasureTheory.Martingale.iSup_eLpNorm_eq_eLpNorm_limitProcess_of_ae_eq_condExp`. -/
theorem tendsto_eLpNorm_limitProcess_of_ae_eq_condExp (hX : Martingale X 𝓕 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {Z : Ω → E} (hZ : ∀ i, X i =ᵐ[P] P[Z | 𝓕 i])
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) (hXp : MemLp (𝓕.limitProcess X P) p P) :
    Tendsto (fun t ↦ eLpNorm (X t - 𝓕.limitProcess X P) p P) atTop (𝓝 0) := by
  refine (hXp.tendsto_eLpNorm_condExp (ℱ := 𝓕) hp_top).congr fun t ↦ ?_
  rw [condExp_of_stronglyMeasurable (iSup_le 𝓕.le) 𝓕.stronglyMeasurable_limitProcess
    (hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ)]
  exact eLpNorm_congr_ae
    ((hX.condExp_limitProcess_ae_eq_of_ae_eq_condExp hRC hZ t).sub .rfl)

end Convergence

/-! ### The terminal value of a uniformly integrable martingale

In a space with the Radon–Nikodým property, a uniformly integrable martingale is closed, so the
results above apply to it. -/

/-- A uniformly integrable martingale with almost surely right-continuous paths and values in a
space with the Radon–Nikodým property converges almost surely to a function which is measurable for
`⨆ i, 𝓕 i`. -/
theorem hasLimitProcess_of_uniformIntegrable (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    𝓕.HasLimitProcess X P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.hasLimitProcess_of_ae_eq_condExp hRC hZ

/-- A uniformly integrable martingale with almost surely right-continuous paths and values in a
space with the Radon–Nikodým property converges almost surely to its terminal value. -/
theorem ae_tendsto_limitProcess (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X P ω)) :=
  (hX.hasLimitProcess_of_uniformIntegrable hE hUI hRC).ae_tendsto_limitProcess

/-- The terminal value of a uniformly integrable martingale with almost surely right-continuous
paths closes it: `P[X_∞ | 𝓕 t] = X t` almost surely. -/
theorem condExp_limitProcess_ae_eq (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (t : ι) :
    P[𝓕.limitProcess X P | 𝓕 t] =ᵐ[P] X t := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.condExp_limitProcess_ae_eq_of_ae_eq_condExp hRC hZ t

/-- The terminal value of a uniformly integrable martingale with almost surely right-continuous
paths is integrable. -/
theorem integrable_limitProcess (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    Integrable (𝓕.limitProcess X P) P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.integrable_limitProcess_of_ae_eq_condExp hRC hZ

/-- For a uniformly integrable martingale `X` with almost surely right-continuous paths and
`p ≥ 1`, the `Lᵖ` norm of the terminal value is the supremum of the `Lᵖ` norms of the `X t`. Both
may be infinite. -/
theorem iSup_eLpNorm_eq_eLpNorm_limitProcess [Nonempty ι] (hE : TauCeti.HasRNP E)
    (hX : Martingale X 𝓕 P) (hUI : UniformIntegrable X 1 P)
    (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ⨆ t, eLpNorm (X t) p P = eLpNorm (𝓕.limitProcess X P) p P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.iSup_eLpNorm_eq_eLpNorm_limitProcess_of_ae_eq_condExp hRC hZ hp

/-- **Doob's `Lᵖ` maximal inequality** with the terminal value, for a uniformly integrable
martingale `X` with almost surely right-continuous paths and values in a space with the
Radon–Nikodým property, and `1 < p < ∞`:
`E[sup_t ‖X_t‖ ^ p] ≤ (p / (p - 1)) ^ p E[‖X_∞‖ ^ p]`. Both sides may be infinite. -/
theorem lintegral_iSup_eNorm_rpow_le_limitProcess (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {p : ℝ}
    (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ p ∂P := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.lintegral_iSup_eNorm_rpow_le_limitProcess_of_ae_eq_condExp hRC hZ hp

/-- A uniformly integrable martingale with almost surely right-continuous paths whose terminal value
is in `Lᵖ`, `p < ∞`, converges to it in `Lᵖ`. If `p ≥ 1`, the terminal value is in `Lᵖ` as soon as
the martingale is bounded in `Lᵖ`, by
`MeasureTheory.Martingale.iSup_eLpNorm_eq_eLpNorm_limitProcess`. -/
theorem tendsto_eLpNorm_limitProcess (hE : TauCeti.HasRNP E) (hX : Martingale X 𝓕 P)
    (hUI : UniformIntegrable X 1 P) (hRC : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {p : ℝ≥0∞}
    (hp_top : p ≠ ∞) (hXp : MemLp (𝓕.limitProcess X P) p P) :
    Tendsto (fun t ↦ eLpNorm (X t - 𝓕.limitProcess X P) p P) atTop (𝓝 0) := by
  have := hE.completeSpace
  obtain ⟨Z, -, -, hZ, -⟩ := hX.exists_ae_eq_condExp_of_uniformIntegrable hE hUI
  exact hX.tendsto_eLpNorm_limitProcess_of_ae_eq_condExp hRC hZ hp_top hXp

end MeasureTheory.Martingale
