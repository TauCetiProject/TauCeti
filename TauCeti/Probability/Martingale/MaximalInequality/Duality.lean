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
import TauCeti.MeasureTheory.MeasurableSpace.Argmax
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.BinarySharpness
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob

/-!
# Doob's inequality as the dual of the dual Doob inequality

Let `ℱ` be a filtration on a linearly ordered index set whose levels are σ-finite, let `s` be a
finite set of indices, and let `1 < p, r < ∞` be conjugate exponents. The dual Doob inequality
`TauCeti.eLpNorm_sum_condLExp_le` bounds `‖∑_{j ∈ s} E[aⱼ | ℱ j]‖ᵣ` by `r ‖∑_{j ∈ s} aⱼ‖ᵣ` for
nonnegative `aⱼ`. Any such bound with a constant `K` implies Doob's inequality
`‖max_{j ∈ s} E[φ | ℱ j]‖ₚ ≤ K ‖φ‖ₚ` at the conjugate exponent, with the same constant
(`TauCeti.eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le`). This duality uses no nesting:
it holds for any finite family of σ-algebras `m j`, `j ∈ s`, on which the measure is σ-finite.

The constant `p / (p - 1) = r` of Doob's inequality cannot be lowered, even on the dyadic
filtration of the unit interval (`TauCeti.unitInterval.exists_binary_doob_counterexample`).
Hence the constant `r` of the dual Doob inequality cannot be lowered either: for every `C < r`
some finite family of nonnegative functions, conditioned on the binary generations of `[0, 1]`,
violates the dual Doob bound with constant `C`
(`TauCeti.unitInterval.exists_dual_doob_counterexample`).

## Implementation notes

Write `F = max_{j ∈ s} E[φ | m j]` and let `Aⱼ = {J = j}` for an index `J ω ∈ s` attaining the
maximum, chosen with measurable fibres (`TauCeti.exists_measurableSet_preimage_isMaxOn`). The
family `aⱼ = 1_{Aⱼ} F ^ (p - 1)` sums to `F ^ (p - 1)`, whose `Lʳ` norm is `‖F‖ₚ ^ (p - 1)`
because `(p - 1) r = p`. Since conditional expectation is self-adjoint
(`TauCeti.MeasureTheory.lintegral_condLExp_mul`),
`∫ (∑ⱼ E[aⱼ | m j]) φ = ∑ⱼ ∫ aⱼ E[φ | m j] = ∫ F ^ p`. Hölder's inequality then gives
`‖F‖ₚ ^ p ≤ K ‖F‖ₚ ^ (p - 1) ‖φ‖ₚ`. The dual Doob inequality for a constant filtration bounds
each `E[· | m j]` on `Lᵖ`, so `‖F‖ₚ` is finite and can be cancelled.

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

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {m : ι → MeasurableSpace Ω}
  {s : Finset ι}

/-- On a finite set of indices, the maximum of the conditional expectations of `φ` has finite
`Lᵖ` norm when `φ` does: each conditional expectation is bounded on `Lᵖ`, by the dual Doob
inequality for the constant filtration. -/
private theorem eLpNorm_biSup_condLExp_ne_top (hm : ∀ j ∈ s, m j ≤ m₀)
    (hσ : ∀ j (hj : j ∈ s), SigmaFinite (μ.trim (hm j hj))) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) {φ : Ω → ℝ≥0∞} (hφm : Measurable φ) (hφ : eLpNorm φ p μ ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ j ∈ s, μ⁻[φ | m j] ω) p μ ≠ ∞ := by
  have hfin (j : ι) (hj : j ∈ s) : eLpNorm μ⁻[φ | m j] p μ ≠ ∞ := by
    have := hσ j hj
    have : SigmaFiniteFiltration μ (Filtration.const Unit (m j) (hm j hj)) := ⟨fun _ ↦ this⟩
    have h := eLpNorm_sum_condLExp_le (μ := μ) (ℱ := Filtration.const Unit (m j) (hm j hj))
      (g := fun _ ↦ φ) (s := univ) (fun _ _ ↦ hφm.aemeasurable) hp
    simp only [univ_unique, sum_singleton, Filtration.const_apply] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hp_top hφ) h
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 hfin) ((eLpNorm_mono_eNorm
    (Measurable.biSup _ s.countable_toSet fun j _ ↦
      measurable_condLExp' (m j) μ φ).aestronglyMeasurable fun ω ↦ ?_).trans
    (eLpNorm_sum_le (f := fun j ↦ μ⁻[φ | m j]) hp))
  simp only [eNorm_eq_self, Finset.sum_apply]
  exact iSup₂_le fun j hj ↦ single_le_sum (f := fun j ↦ μ⁻[φ | m j] ω) (fun _ _ ↦ zero_le) hj

/-- Testing the conditional expectations `E[aⱼ | m j]` against `φ` and moving the conditional
expectation onto `φ`, Hölder's inequality bounds `∫ ∑ⱼ aⱼ E[φ | m j]`. -/
private theorem lintegral_sum_mul_condLExp_le (hm : ∀ j ∈ s, m j ≤ m₀)
    (hσ : ∀ j (hj : j ∈ s), SigmaFinite (μ.trim (hm j hj))) {p r : ℝ}
    (hpr : p.HolderConjugate r) {a : ι → Ω → ℝ≥0∞} (ha : ∀ j, Measurable (a j))
    {φ : Ω → ℝ≥0∞} (hφm : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ s, a j ω * μ⁻[φ | m j] ω ∂μ ≤
      eLpNorm (fun ω ↦ ∑ j ∈ s, μ⁻[a j | m j] ω) (.ofReal r) μ * eLpNorm φ (.ofReal p) μ := by
  have hEa : Measurable fun ω ↦ ∑ j ∈ s, μ⁻[a j | m j] ω :=
    Finset.measurable_sum _ fun j _ ↦ measurable_condLExp' (m j) μ (a j)
  calc _ = ∑ j ∈ s, ∫⁻ ω, a j ω * μ⁻[φ | m j] ω ∂μ :=
        lintegral_finsetSum _ fun j _ ↦ (ha j).mul (measurable_condLExp' (m j) μ φ)
    _ = ∑ j ∈ s, ∫⁻ ω, μ⁻[a j | m j] ω * φ ω ∂μ := sum_congr rfl fun j hj ↦
        haveI := hσ j hj
        (MeasureTheory.lintegral_condLExp_mul (hm j hj) (ha j).aemeasurable
          hφm.aemeasurable).symm
    _ = ∫⁻ ω, (∑ j ∈ s, μ⁻[a j | m j] ω) * φ ω ∂μ := by
        simp_rw [sum_mul]
        exact (lintegral_finsetSum _ fun j _ ↦
          (measurable_condLExp' (m j) μ (a j)).mul hφm).symm
    _ ≤ _ := by
        rw [eLpNorm_eq_lintegral_rpow (by simpa using hpr.symm.pos) ENNReal.ofReal_ne_top
            hEa.aemeasurable,
          eLpNorm_eq_lintegral_rpow (by simpa using hpr.pos) ENNReal.ofReal_ne_top
            hφm.aemeasurable, ENNReal.toReal_ofReal hpr.symm.nonneg,
          ENNReal.toReal_ofReal hpr.nonneg]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpr.symm hEa.aemeasurable hφm.aemeasurable

/-- Placing `F ^ (p - 1)`, for the maximum `F = max_{j ∈ s} Gⱼ`, on a measurable choice of
maximizing index gives measurable functions `aⱼ` with `∑_{j ∈ s} aⱼ = F ^ (p - 1)` and
`∑_{j ∈ s} aⱼ Gⱼ = F ^ (p - 1) F`. -/
private theorem exists_sum_eq_rpow_sub_one (hs : s.Nonempty) {G : ι → Ω → ℝ≥0∞}
    (hG : ∀ j, Measurable (G j)) {p : ℝ} :
    ∃ a : ι → Ω → ℝ≥0∞, (∀ j, Measurable (a j)) ∧
      (∀ ω, ∑ j ∈ s, a j ω = (⨆ j ∈ s, G j ω) ^ (p - 1)) ∧
      ∀ ω, ∑ j ∈ s, a j ω * G j ω = (⨆ j ∈ s, G j ω) ^ (p - 1) * ⨆ j ∈ s, G j ω := by
  set F : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j ∈ s, G j ω
  have hF : Measurable F := Measurable.biSup _ s.countable_toSet fun j _ ↦ hG j
  obtain ⟨J, hJm, hJ⟩ := exists_measurableSet_preimage_isMaxOn hs fun j _ ↦ hG j
  have hFJ (ω : Ω) : G (J ω) ω = F ω :=
    le_antisymm (le_iSup₂_of_le (J ω) (hJ ω).1 le_rfl)
      (iSup₂_le fun j hj ↦ isMaxOn_iff.1 (hJ ω).2 j hj)
  -- At each point only the term of index `J ω` survives.
  have hsum (u : ι → Ω → ℝ≥0∞) (ω : Ω) :
      ∑ j ∈ s, (J ⁻¹' {j}).indicator (fun ω ↦ F ω ^ (p - 1)) ω * u j ω =
        F ω ^ (p - 1) * u (J ω) ω := by
    rw [sum_eq_single_of_mem (J ω) (hJ ω).1 fun j _ hj ↦ by simp [Ne.symm hj]]
    simp
  refine ⟨fun j ↦ (J ⁻¹' {j}).indicator fun ω ↦ F ω ^ (p - 1),
    fun j ↦ (hF.pow_const _).indicator (hJm j),
    fun ω ↦ by simpa only [mul_one] using hsum (fun _ _ ↦ 1) ω, fun ω ↦ ?_⟩
  rw [hsum G ω, hFJ]

/-- **Doob's inequality from the dual Doob inequality.** Let `p` and `r` be conjugate exponents,
`s` a finite set of indices, and `m j ≤ m₀`, `j ∈ s`, sub-σ-algebras on which `μ` is σ-finite;
they need not be nested. If `‖∑_{j ∈ s} E[aⱼ | m j]‖ᵣ ≤ K ‖∑_{j ∈ s} aⱼ‖ᵣ` for every family of
measurable functions `aⱼ ≥ 0` with `‖∑_{j ∈ s} aⱼ‖ᵣ < ∞`, then
`‖max_{j ∈ s} E[φ | m j]‖ₚ ≤ K ‖φ‖ₚ` for every measurable `φ ≥ 0` with `‖φ‖ₚ < ∞`. -/
theorem eLpNorm_biSup_condLExp_le_of_eLpNorm_sum_condLExp_le (hm : ∀ j ∈ s, m j ≤ m₀)
    (hσ : ∀ j (hj : j ∈ s), SigmaFinite (μ.trim (hm j hj))) {p r : ℝ}
    (hpr : p.HolderConjugate r) {K : ℝ≥0∞}
    (hK : ∀ a : ι → Ω → ℝ≥0∞, (∀ j, Measurable (a j)) →
      eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ < ∞ →
      eLpNorm (fun ω ↦ ∑ j ∈ s, μ⁻[a j | m j] ω) (.ofReal r) μ ≤
        K * eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ)
    {φ : Ω → ℝ≥0∞} (hφm : Measurable φ) (hφ : eLpNorm φ (.ofReal p) μ ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ j ∈ s, μ⁻[φ | m j] ω) (.ofReal p) μ ≤ K * eLpNorm φ (.ofReal p) μ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hp1 : 1 < p := hpr.lt
  have hpow (x : ℝ≥0∞) : x ^ (p - 1) * x = x ^ p := by
    conv_rhs => rw [← sub_add_cancel p 1]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp1.le) zero_le_one, ENNReal.rpow_one]
  -- Test the dual inequality on `F ^ (p - 1)` placed on a maximizing index of `F`.
  obtain ⟨a, ha, hsum_a, hsum_mul⟩ :=
    exists_sum_eq_rpow_sub_one (p := p) hs fun j ↦ measurable_condLExp' (m j) μ φ
  set F : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j ∈ s, μ⁻[φ | m j] ω
  have hF : Measurable F :=
    Measurable.biSup _ s.countable_toSet fun j _ ↦ measurable_condLExp' (m j) μ φ
  set N := eLpNorm F (.ofReal p) μ
  have hN : N ≠ ∞ := eLpNorm_biSup_condLExp_ne_top hm hσ (ENNReal.one_le_ofReal.2 hp1.le)
    ENNReal.ofReal_ne_top hφm hφ
  -- Pairing with `φ` recovers `N ^ p`.
  have hpt (ω : Ω) : ∑ j ∈ s, a j ω * μ⁻[φ | m j] ω = F ω ^ p := (hsum_mul ω).trans (hpow _)
  have hpair : N ^ p = ∫⁻ ω, ∑ j ∈ s, a j ω * μ⁻[φ | m j] ω ∂μ := by
    refine Eq.trans ?_ (lintegral_congr fun ω ↦ (hpt ω).symm)
    simpa only [ENNReal.toReal_ofReal hpr.nonneg] using
      eLpNorm_rpow_eq_lintegral (p := .ofReal p) (by simpa using hpr.pos) ENNReal.ofReal_ne_top
        hF.aemeasurable
  -- The family has `‖∑ⱼ aⱼ‖ᵣ = N ^ (p - 1)`, since `(p - 1) r = p`.
  have hnorm_a : eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ = N ^ (p - 1) := by
    have h := eLpNorm_eNorm_rpow F (hF.aestronglyMeasurable (μ := μ)) (p := .ofReal r)
      (sub_pos.2 hp1)
    simp only [eNorm_eq_self] at h
    rw [funext hsum_a, h, ← ENNReal.ofReal_mul hpr.symm.nonneg, mul_comm, hpr.sub_one_mul_conj]
  have hfin_a : eLpNorm (fun ω ↦ ∑ j ∈ s, a j ω) (.ofReal r) μ < ∞ := by
    rw [hnorm_a]
    exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hp1.le) hN
  have hmain : N * N ^ (p - 1) ≤ K * eLpNorm φ (.ofReal p) μ * N ^ (p - 1) :=
    calc N * N ^ (p - 1) = N ^ p := by rw [mul_comm, hpow]
      _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ s, μ⁻[a j | m j] ω) (.ofReal r) μ *
          eLpNorm φ (.ofReal p) μ := hpair ▸ lintegral_sum_mul_condLExp_le hm hσ hpr ha hφm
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
    (m := fun j : ℕ ↦ dyadicFiltration (2 ^ j)) (s := range (N + 1))
    (fun j _ ↦ dyadicFiltration.le _) (fun _ _ ↦ inferInstance) hrp.symm (K := C) (hcon N)
    (hgm (2 ^ N)).eNorm
    (by rw [eLpNorm_eNorm _ (hgm _).aestronglyMeasurable]; exact hmem.eLpNorm_ne_top)
  -- Each level of `g` is bounded by the conditional expectation of the terminal norm.
  have hbound : ∀ᵐ x, ⨆ j : Fin (N + 1), ‖g (2 ^ (j : ℕ)) x‖ₑ ≤
      ⨆ j ∈ range (N + 1), volume⁻[(‖g (2 ^ N) ·‖ₑ) | dyadicFiltration (2 ^ j)] x := by
    have h (j : Fin (N + 1)) : ∀ᵐ x, ‖g (2 ^ (j : ℕ)) x‖ₑ ≤
        volume⁻[(‖g (2 ^ N) ·‖ₑ) | dyadicFiltration (2 ^ (j : ℕ))] x := by
      filter_upwards [hg.condExp_ae_eq (hmono (Nat.le_of_lt_succ j.isLt)),
        MeasureTheory.eNorm_condExp_le (m := dyadicFiltration (2 ^ (j : ℕ))) (P := volume)
          (g (2 ^ N))] with x h₁ h₂
      rw [← h₁]
      exact h₂
    filter_upwards [ae_all_iff.2 h] with x hx
    exact iSup_le fun j ↦ (hx j).trans (le_iSup₂_of_le (j : ℕ) (mem_range.2 j.isLt) le_rfl)
  have hle := (eLpNorm_mono_eNorm_ae (Measurable.iSup fun j : Fin (N + 1) ↦
    (hgm (2 ^ (j : ℕ))).eNorm).aestronglyMeasurable
    (by simpa only [eNorm_eq_self] using hbound)).trans key
  rw [eLpNorm_eNorm _ (hgm _).aestronglyMeasurable] at hle
  exact lt_irrefl _ (hlt.trans_le hle)

end unitInterval

end TauCeti
