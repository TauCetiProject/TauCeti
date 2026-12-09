/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.BinarySharpness
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Doob's inequality as the dual of the dual Doob inequality

Let `ℱ` be a filtration on a linearly ordered index set whose levels are σ-finite, let `s` be a
finite set of indices, and let `1 < p, r < ∞` be conjugate exponents. The dual Doob inequality
`TauCeti.eLpNorm_sum_condLExp_le` bounds `‖∑_{j ∈ s} E[aⱼ | ℱ j]‖ᵣ` by `r ‖∑_{j ∈ s} aⱼ‖ᵣ` for
nonnegative `aⱼ`. Any such bound with a constant `K` implies Doob's inequality
`‖max_{j ∈ s} E[φ | ℱ j]‖ₚ ≤ K ‖φ‖ₚ` at the conjugate exponent, with the same constant
(`TauCeti.eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le`).

The constant `p / (p - 1) = r` of Doob's inequality cannot be lowered, even on the dyadic
filtration of the unit interval (`TauCeti.unitInterval.exists_binary_doob_counterexample`).
Hence the constant `r` of the dual Doob inequality cannot be lowered either: for every `C < r`
some finite family of nonnegative functions, conditioned on the binary generations of `[0, 1]`,
violates the dual Doob bound with constant `C`
(`TauCeti.unitInterval.exists_dual_doob_counterexample`).

## Implementation notes

Write `F = max_{j ∈ s} E[φ | ℱ j]` and let `Aⱼ` be the set where `j` is the first index at which
the maximum is attained. The family `aⱼ = 1_{Aⱼ} F ^ (p - 1)` sums to `F ^ (p - 1)`, whose `Lʳ`
norm is `‖F‖ₚ ^ (p - 1)` because `(p - 1) r = p`. Since conditional expectation is self-adjoint
(`TauCeti.MeasureTheory.lintegral_condLExp_mul`),
`∫ (∑ⱼ E[aⱼ | ℱ j]) φ = ∑ⱼ ∫ aⱼ E[φ | ℱ j] = ∫ F ^ p`. Hölder's inequality then gives
`‖F‖ₚ ^ p ≤ K ‖F‖ₚ ^ (p - 1) ‖φ‖ₚ`, and the dual Doob inequality at the exponent `p` shows that
`‖F‖ₚ` is finite, so it can be cancelled.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.2 (Doob's maximal inequality, its dual, and
  the optimality of the constants).
-/

public section

noncomputable section

open Filter MeasureTheory Finset
open scoped ENNReal NNReal unitInterval

namespace TauCeti

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m₀} [SigmaFiniteFiltration μ ℱ]

omit [SigmaFiniteFiltration μ ℱ] in
/-- For finitely many measurable functions `G j`, `j ∈ s`, the sets `A j` where `j` is the first
index attaining the maximum are measurable, `G j` equals the maximum on `A j`, and the `A j`
partition the space. -/
private theorem exists_measurableSet_maxIndex {s : Finset ι} (hs : s.Nonempty)
    {G : ι → Ω → ℝ≥0∞} (hG : ∀ j, Measurable (G j)) :
    ∃ A : ι → Set Ω, (∀ j, MeasurableSet (A j)) ∧ (∀ j, ∀ ω ∈ A j, G j ω = ⨆ i ∈ s, G i ω) ∧
      ∀ (u : Ω → ℝ≥0∞) (ω : Ω), ∑ j ∈ s, (A j).indicator u ω = u ω := by
  classical
  set F : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j ∈ s, G j ω with hF_def
  have hF : Measurable F := Measurable.biSup _ s.countable_toSet fun j _ ↦ hG j
  refine ⟨fun j ↦ {ω | G j ω = F ω ∧ ∀ i ∈ s, G i ω = F ω → j ≤ i}, fun j ↦ ?_,
    fun j ω hω ↦ hω.1, fun u ω ↦ ?_⟩
  · have hset : {ω | ∀ i ∈ s, G i ω = F ω → j ≤ i} = ⋂ i ∈ s, {ω | G i ω = F ω → j ≤ i} := by
      ext; simp
    simp only [Set.ofPred_and]
    refine (measurableSet_eq_fun (hG j) hF).inter ?_
    rw [hset]
    refine Finset.measurableSet_biInter s fun i _ ↦ ?_
    by_cases hji : j ≤ i
    · simp [hji]
    · rw [show {ω | G i ω = F ω → j ≤ i} = {ω | G i ω = F ω}ᶜ by ext; simp [hji]]
      exact (measurableSet_eq_fun (hG i) hF).compl
  -- The first index attaining the maximum at `ω`.
  have hne : (s.filter fun i ↦ G i ω = F ω).Nonempty := by
    obtain ⟨j, hj, hjF⟩ := s.exists_mem_eq_sup hs fun j ↦ G j ω
    refine ⟨j, mem_filter.2 ⟨hj, ?_⟩⟩
    rw [hF_def]
    beta_reduce
    rw [← Finset.sup_eq_iSup, hjF]
  have hj := mem_filter.1 ((s.filter fun i ↦ G i ω = F ω).min'_mem hne)
  beta_reduce
  rw [sum_eq_single_of_mem _ hj.1 fun i hi hij ↦ Set.indicator_of_notMem
      (fun (hωi : G i ω = F ω ∧ ∀ k ∈ s, G k ω = F ω → i ≤ k) ↦ hij
        (le_antisymm (hωi.2 _ hj.1 hj.2) (min'_le _ _ (mem_filter.2 ⟨hi, hωi.1⟩)))) _,
    Set.indicator_of_mem]
  exact ⟨hj.2, fun i hi hiF ↦ min'_le _ _ (mem_filter.2 ⟨hi, hiF⟩)⟩

/-- On a finite set of indices, the maximum of the conditional expectations of `φ` has finite
`Lᵖ` norm when `φ` does, by the dual Doob inequality. -/
private theorem eLpNorm_biSup_condLExp_ne_top {s : Finset ι} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {φ : Ω → ℝ≥0∞} (hφm : Measurable φ) (hφ : eLpNorm φ p μ ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ j ∈ s, μ⁻[φ | ℱ j] ω) p μ ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ ((eLpNorm_mono_eNorm (Measurable.biSup _ s.countable_toSet
    fun j _ ↦ measurable_condLExp' (ℱ j) μ φ).aestronglyMeasurable fun ω ↦ ?_).trans
      (eLpNorm_sum_condLExp_le (ℱ := ℱ) (g := fun _ ↦ φ) (s := s)
        (fun _ _ ↦ hφm.aemeasurable) hp))
  · simp only [sum_const, nsmul_eq_mul]
    rw [eLpNorm_const_mul_ennreal hφm.aestronglyMeasurable]
    exact ENNReal.mul_ne_top hp_top (ENNReal.mul_ne_top (by simp) hφ)
  · simp only [eNorm_eq_self]
    exact iSup₂_le fun j hj ↦
      single_le_sum (f := fun j ↦ μ⁻[φ | ℱ j] ω) (fun _ _ ↦ zero_le) hj

/-- Testing the conditional expectations `E[aⱼ | ℱ j]` against `φ` and moving the conditional
expectation onto `φ`, Hölder's inequality bounds `∫ ∑ⱼ aⱼ E[φ | ℱ j]`. -/
private theorem lintegral_sum_mul_condLExp_le {s : Finset ι} {p r : ℝ}
    (hpr : p.HolderConjugate r) {a : ι → Ω → ℝ≥0∞} (ha : ∀ j, Measurable (a j))
    {φ : Ω → ℝ≥0∞} (hφm : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ s, a j ω * μ⁻[φ | ℱ j] ω ∂μ ≤
      eLpNorm (fun ω ↦ ∑ j ∈ s, μ⁻[a j | ℱ j] ω) (.ofReal r) μ * eLpNorm φ (.ofReal p) μ := by
  have hEa : Measurable fun ω ↦ ∑ j ∈ s, μ⁻[a j | ℱ j] ω :=
    Finset.measurable_sum _ fun j _ ↦ measurable_condLExp' (ℱ j) μ (a j)
  calc _ = ∑ j ∈ s, ∫⁻ ω, a j ω * μ⁻[φ | ℱ j] ω ∂μ :=
        lintegral_finsetSum _ fun j _ ↦ (ha j).mul (measurable_condLExp' (ℱ j) μ φ)
    _ = ∑ j ∈ s, ∫⁻ ω, μ⁻[a j | ℱ j] ω * φ ω ∂μ := sum_congr rfl fun j _ ↦
        (MeasureTheory.lintegral_condLExp_mul (ℱ.le j) (ha j).aemeasurable hφm.aemeasurable).symm
    _ = ∫⁻ ω, (∑ j ∈ s, μ⁻[a j | ℱ j] ω) * φ ω ∂μ := by
        simp_rw [sum_mul]
        exact (lintegral_finsetSum _ fun j _ ↦
          (measurable_condLExp' (ℱ j) μ (a j)).mul hφm).symm
    _ ≤ _ := by
        rw [eLpNorm_eq_lintegral_rpow (by simpa using hpr.symm.pos) ENNReal.ofReal_ne_top
            hEa.aemeasurable,
          eLpNorm_eq_lintegral_rpow (by simpa using hpr.pos) ENNReal.ofReal_ne_top
            hφm.aemeasurable, ENNReal.toReal_ofReal hpr.symm.nonneg,
          ENNReal.toReal_ofReal hpr.nonneg]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm hEa.aemeasurable hφm.aemeasurable

omit [LinearOrder ι] in
/-- If `G j = F` on `A j` and the sets `A j` partition the space, then
`∑ⱼ 1_{Aⱼ} F ^ (p - 1) Gⱼ = F ^ p`. -/
private theorem sum_indicator_rpow_mul_eq {s : Finset ι} {A : ι → Set Ω}
    {G : ι → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞} (hAF : ∀ j, ∀ ω ∈ A j, G j ω = F ω)
    (hsum : ∀ (u : Ω → ℝ≥0∞) (ω : Ω), ∑ j ∈ s, (A j).indicator u ω = u ω) {p : ℝ} (hp : 1 ≤ p)
    (ω : Ω) : ∑ j ∈ s, (A j).indicator (fun ω ↦ F ω ^ (p - 1)) ω * G j ω = F ω ^ p := by
  have h (j : ι) :
      (A j).indicator (fun ω ↦ F ω ^ (p - 1)) ω * G j ω = (A j).indicator (F · ^ p) ω := by
    by_cases hωj : ω ∈ A j
    · rw [Set.indicator_of_mem hωj, Set.indicator_of_mem hωj, hAF j ω hωj]
      conv_rhs => rw [← sub_add_cancel p 1]
      rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp) zero_le_one, ENNReal.rpow_one]
    · rw [Set.indicator_of_notMem hωj, Set.indicator_of_notMem hωj, zero_mul]
  simp_rw [h]
  exact hsum _ ω

/-- **Doob's inequality from the dual Doob inequality.** Let `p` and `r` be conjugate exponents
and `s` a finite set of indices. If `‖∑_{j ∈ s} E[aⱼ | ℱ j]‖ᵣ ≤ K ‖∑_{j ∈ s} aⱼ‖ᵣ` for every
family of measurable functions `aⱼ ≥ 0` with `‖∑_{j ∈ s} aⱼ‖ᵣ < ∞`, then
`‖max_{j ∈ s} E[φ | ℱ j]‖ₚ ≤ K ‖φ‖ₚ` for every measurable `φ ≥ 0` with `‖φ‖ₚ < ∞`. -/
theorem eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le {s : Finset ι} {p r : ℝ}
    (hpr : p.HolderConjugate r) {K : ℝ≥0∞}
    (hK : ∀ a : ι → Ω → ℝ≥0∞, (∀ j, Measurable (a j)) →
      eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ < ∞ →
      eLpNorm (fun ω ↦ ∑ j ∈ s, μ⁻[a j | ℱ j] ω) (.ofReal r) μ ≤
        K * eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ)
    {φ : Ω → ℝ≥0∞} (hφm : Measurable φ) (hφ : eLpNorm φ (.ofReal p) μ ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ j ∈ s, μ⁻[φ | ℱ j] ω) (.ofReal p) μ ≤ K * eLpNorm φ (.ofReal p) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hp1 : 1 < p := hpr.lt
  set F : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j ∈ s, μ⁻[φ | ℱ j] ω
  have hF : Measurable F :=
    Measurable.biSup _ s.countable_toSet fun j _ ↦ measurable_condLExp' (ℱ j) μ φ
  set N := eLpNorm F (.ofReal p) μ
  have hN : N ≠ ∞ := eLpNorm_biSup_condLExp_ne_top (ENNReal.one_le_ofReal.2 hp1.le)
    ENNReal.ofReal_ne_top hφm hφ
  -- Test the dual inequality on `aⱼ = 1_{Aⱼ} F ^ (p - 1)`, where `Aⱼ` is the set where `j` is
  -- the first index attaining the maximum `F`.
  obtain ⟨A, hA, hAF, hsum⟩ :=
    exists_measurableSet_maxIndex hs fun j ↦ measurable_condLExp' (ℱ j) μ φ
  set a : ι → Ω → ℝ≥0∞ := fun j ↦ (A j).indicator fun ω ↦ F ω ^ (p - 1)
  have ha (j : ι) : Measurable (a j) := (hF.pow_const _).indicator (hA j)
  -- Pairing with `φ` recovers `N ^ p`.
  have hpair : N ^ p = ∫⁻ ω, ∑ j ∈ s, a j ω * μ⁻[φ | ℱ j] ω ∂μ := by
    refine Eq.trans ?_ (lintegral_congr fun ω ↦
      (sum_indicator_rpow_mul_eq (G := fun j ↦ μ⁻[φ | ℱ j]) hAF hsum hp1.le ω).symm)
    simpa only [ENNReal.toReal_ofReal hpr.nonneg] using
      eLpNorm_rpow_eq_lintegral (p := .ofReal p) (by simpa using hpr.pos) ENNReal.ofReal_ne_top
        hF.aemeasurable
  -- The family has `‖∑ⱼ aⱼ‖ᵣ = N ^ (p - 1)`, since `(p - 1) r = p`.
  have hnorm_a : eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ = N ^ (p - 1) := by
    have h := eLpNorm_eNorm_rpow F (hF.aestronglyMeasurable (μ := μ)) (p := .ofReal r)
      (sub_pos.2 hp1)
    simp only [eNorm_eq_self] at h
    rw [show (fun ω ↦ ∑ j ∈ s, a j ω) = fun ω ↦ F ω ^ (p - 1) from funext (hsum _), h,
      ← ENNReal.ofReal_mul hpr.symm.nonneg, mul_comm, hpr.sub_one_mul_conj]
  have hfin_a : eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ < ∞ := by
    rw [hnorm_a]
    exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hp1.le) hN
  have hmain : N * N ^ (p - 1) ≤ K * eLpNorm φ (.ofReal p) μ * N ^ (p - 1) :=
    calc N * N ^ (p - 1) = N ^ ((p - 1) + 1) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp1.le) zero_le_one, ENNReal.rpow_one,
            mul_comm]
      _ = N ^ p := by rw [sub_add_cancel]
      _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ s, μ⁻[a j | ℱ j] ω) (.ofReal r) μ *
          eLpNorm φ (.ofReal p) μ := hpair ▸ lintegral_sum_mul_condLExp_le hpr ha hφm
      _ ≤ K * eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ * eLpNorm φ (.ofReal p) μ := by
          gcongr
          exact hK a ha hfin_a
      _ = K * eLpNorm φ (.ofReal p) μ * N ^ (p - 1) := by rw [hnorm_a]; ring
  -- Cancel the finite nonzero factor `N ^ (p - 1)`.
  rcases eq_or_ne N 0 with h0 | h0
  · rw [h0]
    exact zero_le
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hN).ne'
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hp1.le) hN)).1 hmain

namespace unitInterval

/-- **The constant of the dual Doob inequality is sharp.** For `1 < r < ∞` and every `C < r`
there are a horizon `N` and measurable functions `aⱼ ≥ 0` on `[0, 1]` with `∑_{j ≤ N} aⱼ` in
`Lʳ` whose conditional expectations given the binary generations
`TauCeti.unitInterval.dyadicFiltration (2 ^ j)` (the cells of length `2 ^ (-j)`) violate the dual
Doob bound with constant `C`:
`C ‖∑_{j ≤ N} aⱼ‖ᵣ < ‖∑_{j ≤ N} E[aⱼ | dyadicFiltration (2 ^ j)]‖ᵣ`.
Hence the constant `r` of `TauCeti.eLpNorm_sum_condLExp_le` cannot be lowered. -/
theorem exists_dual_doob_counterexample (r : ℝ) (hr : 1 < r) (C : ℝ≥0) (hC : (C : ℝ) < r) :
    ∃ (N : ℕ) (a : ℕ → I → ℝ≥0∞), (∀ j, Measurable (a j)) ∧
      eLpNorm (fun x ↦ ∑ j ∈ range (N + 1), a j x) (.ofReal r) volume < ∞ ∧
      (C : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ j ∈ range (N + 1), a j x) (.ofReal r) volume <
        eLpNorm (fun x ↦ ∑ j ∈ range (N + 1), volume⁻[a j | dyadicFiltration (2 ^ j)] x)
          (.ofReal r) volume := by
  have hrp : r.HolderConjugate r.conjExponent := .conjExponent hr
  obtain ⟨N, g, hg, hmem, hlt⟩ := exists_binary_doob_counterexample r.conjExponent hrp.symm.lt C
    (by rwa [← hrp.symm.conjugate_eq])
  -- Otherwise the dual Doob bound with constant `C` would give Doob's bound with constant `C`.
  by_contra! hcon
  have hmono : Monotone fun j : ℕ ↦ 2 ^ j := pow_right_mono₀ one_le_two
  have hgm (j : ℕ) : StronglyMeasurable (g j) := (hg.stronglyAdapted j).mono (dyadicFiltration.le j)
  have key := eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le
    (ℱ := dyadicFiltration.comp hmono) (s := range (N + 1)) hrp.symm (K := C)
    (fun a ha hfin ↦ by simpa only [Filtration.comp_apply] using hcon N a ha hfin)
    (hgm (2 ^ N)).eNorm
    (by rw [eLpNorm_eNorm _ (hgm _).aestronglyMeasurable]; exact hmem.eLpNorm_ne_top)
  -- Each level of `g` is bounded by the conditional expectation of the terminal norm.
  have hbound : ∀ᵐ x, ⨆ j : Fin (N + 1), ‖g (2 ^ (j : ℕ)) x‖ₑ ≤
      ⨆ j ∈ range (N + 1), volume⁻[(‖g (2 ^ N) ·‖ₑ) | dyadicFiltration.comp hmono j] x := by
    have h (j : Fin (N + 1)) : ∀ᵐ x, ‖g (2 ^ (j : ℕ)) x‖ₑ ≤
        volume⁻[(‖g (2 ^ N) ·‖ₑ) | dyadicFiltration (2 ^ (j : ℕ))] x := by
      filter_upwards [hg.condExp_ae_eq (hmono (Nat.le_of_lt_succ j.isLt)),
        MeasureTheory.eNorm_condExp_le (m := dyadicFiltration (2 ^ (j : ℕ))) (P := volume)
          (g (2 ^ N))] with x h₁ h₂
      rw [← h₁]
      exact h₂
    filter_upwards [ae_all_iff.2 h] with x hx
    exact iSup_le fun j ↦ (hx j).trans (le_iSup₂_of_le (j : ℕ) (mem_range.2 j.isLt)
      (by rw [Filtration.comp_apply]))
  have hle := (eLpNorm_mono_eNorm_ae (Measurable.iSup fun j : Fin (N + 1) ↦
    (hgm (2 ^ (j : ℕ))).eNorm).aestronglyMeasurable
    (by simpa only [eNorm_eq_self] using hbound)).trans key
  rw [eLpNorm_eNorm _ (hgm _).aestronglyMeasurable] at hle
  exact lt_irrefl _ (hlt.trans_le hle)

end unitInterval

end TauCeti
