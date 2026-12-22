/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.GenericSection

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# Short sections of a hermitian line

For a hermitian line `(E, h)` over the ring of integers `𝓞 K` of a number field `K`, the Arakelov
degree bounds the norms of the shortest nonzero section from both sides. Let `d = [K : ℚ]`, let
`r₂` be the number of complex places and `D` the discriminant of `K`.

## Main results

* `TauCeti.HermitianMetric.neg_lineDegree_le_sum_log_norm`: every nonzero section `s` satisfies
  `-deg^(E) ≤ Σ_σ log ‖s‖_σ`.
* `TauCeti.HermitianMetric.exists_exp_neg_lineDegree_div_finrank_le_norm`: hence every nonzero
  section has `exp (-deg^(E) / d) ≤ ‖s‖_σ` at some embedding `σ`.
* `TauCeti.HermitianMetric.lineDegree_nonneg_of_norm_le_one`: a line with a nonzero section of
  norms at most `1` has nonnegative degree.
* `TauCeti.HermitianMetric.exists_ne_zero_norm_le`: **Minkowski's theorem** for a hermitian line:
  there is a nonzero section with `‖s‖_σ ≤ exp (-deg^(E) / d) * ((2 / π) ^ r₂ * √|D|) ^ (1 / d)`
  at every embedding `σ`.
* `TauCeti.HermitianMetric.exists_ne_zero_norm_le_one`: if
  `r₂ log (2 / π) + (log |D|) / 2 ≤ deg^(E)`, there is a nonzero section with all norms at most `1`.

## References

* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127, §1.1–1.2.
-/

public noncomputable section

open scoped TensorProduct nonZeroDivisors Real
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
  TauCeti.FractionalIdeal

namespace TauCeti.HermitianMetric

variable {K E : Type*} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Module.Finite (𝓞 K) E] [Module.Flat (𝓞 K) E] (h : HermitianMetric K E)

/-- **The degree of a line bounds the norms of its sections from below**: every nonzero section `s`
satisfies `-deg^(E) ≤ Σ_σ log ‖s‖_σ`. -/
theorem neg_lineDegree_le_sum_log_norm (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s : E}
    (hs : s ≠ 0) : -h.lineDegree ≤ ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) := by
  rw [h.lineDegree_eq_sectionDegree hE hs, sectionDegree_def]
  have := Real.log_natCast_nonneg (Submodule.span (𝓞 K) {s}).cardQuot
  linarith

/-- Every nonzero section `s` of a hermitian line has `exp (-deg^(E) / [K : ℚ]) ≤ ‖s‖_σ` at some
embedding `σ`. -/
theorem exists_exp_neg_lineDegree_div_finrank_le_norm
    (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s : E} (hs : s ≠ 0) :
    ∃ σ : K →+* ℂ, Real.exp (-h.lineDegree / Module.finrank ℚ K) ≤ h.norm σ (1 ⊗ₜ s) := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hsum : ∑ _σ : K →+* ℂ, -h.lineDegree / Module.finrank ℚ K ≤
      ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, mul_div_cancel₀ _ hd]
    exact h.neg_lineDegree_le_sum_log_norm hE hs
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  have hpos := h.norm_pos (ComplexEmbedding.Codomain.one_tmul_ne_zero σ hs)
  exact ⟨σ, (Real.le_log_iff_exp_le hpos).1 hσ⟩

/-- A hermitian line with a nonzero section of norm at most `1` at every embedding has nonnegative
degree. -/
theorem lineDegree_nonneg_of_norm_le_one (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s : E}
    (hs : s ≠ 0) (hn : ∀ σ : K →+* ℂ, h.norm σ (1 ⊗ₜ s) ≤ 1) : 0 ≤ h.lineDegree := by
  have hsum : ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) ≤ 0 :=
    Finset.sum_nonpos fun σ _ ↦ Real.log_nonpos (h.norm_nonneg _ _) (hn σ)
  linarith [h.neg_lineDegree_le_sum_log_norm hE hs]

open scoped Classical in
/-- The closed box with radii `c / ‖s‖_w` reaches the Minkowski bound of the coefficient ideal of
the section `s` when `c ^ d = exp (-deg^(E)) * ((2 / π) ^ r₂ * √|D|)`. -/
private theorem minkowskiBound_le_volume_box (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) {s : E}
    (hs : s ≠ 0) (ht : (1 : K) ⊗ₜ[𝓞 K] s ≠ 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ^ Module.finrank ℚ K =
      Real.exp (-h.lineDegree) * ((2 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)|)) :
    minkowskiBound K (Units.mk0 (ofSection hE ht) (ofSection_ne_zero hE ht)) ≤
      volume {x : mixedSpace K | ∀ w, normAtPlace w x ≤ c / h.placeNorm w s} := by
  have hp (w : InfinitePlace K) : 0 < h.placeNorm w s := by
    rw [← w.mk_embedding, placeNorm_mk]
    exact h.norm_pos (ComplexEmbedding.Codomain.one_tmul_ne_zero _ hs)
  set N : ℝ := (FractionalIdeal.absNorm (ofSection hE ht) : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast FractionalIdeal.absNorm_pos (ofSection_ne_zero hE ht)
  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (h.placeNorm w s) =
      ∑ σ : K →+* ℂ, Real.log (h.norm σ (1 ⊗ₜ s)) :=
    sub_right_inj.1 ((h.sectionDegree_eq_sum_infinitePlace s).symm.trans (h.sectionDegree_def s))
  have hprod : ∏ w : InfinitePlace K, h.placeNorm w s ^ w.mult =
      N⁻¹ * Real.exp (-h.lineDegree) := by
    have hdeg := h.lineDegree_eq_neg_log_absNorm_ofSection_sub_sum_log_genericNorm hE ht
    simp only [genericNorm_one_tmul, ← hsum] at hdeg
    rw [← hNdef] at hdeg
    have hexp : -Real.log N + -h.lineDegree =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (h.placeNorm w s) := by
      linarith
    rw [← Real.exp_log hN, ← Real.exp_neg, ← Real.exp_add, hexp, Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ ↦ by rw [Real.exp_natCast_mul, Real.exp_log (hp w)]
  have hr (w : InfinitePlace K) : 0 ≤ c / h.placeNorm w s := div_nonneg hc0 (hp w).le
  have hvol : N * 2 ^ (nrRealPlaces K + nrComplexPlaces K) * √|(discr K : ℝ)| =
      2 ^ nrRealPlaces K * π ^ nrComplexPlaces K *
        ∏ w : InfinitePlace K, (c / h.placeNorm w s) ^ w.mult := by
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hc, hprod]
    field_simp
    ring
  rw [← coe_convexBodyLTFactor] at hvol
  rw [minkowskiBound_eq_ofReal, volume_setOf_forall_normAtPlace_le, Units.val_mk0, ← hNdef]
  refine (ENNReal.ofReal_le_ofReal hvol.le).trans_eq ?_
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_prod_of_nonneg fun w _ ↦ pow_nonneg (hr w) _, ENNReal.ofReal_pow (hr _)]

/-- **Minkowski's theorem for a hermitian line**: there is a nonzero section `s` with
`‖s‖_σ ≤ exp (-deg^(E) / d) * ((2 / π) ^ r₂ * √|D|) ^ (1 / d)` at every embedding `σ`, where
`d = [K : ℚ]`, `r₂` is the number of complex places and `D` is the discriminant of `K`. -/
theorem exists_ne_zero_norm_le (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1) :
    ∃ s : E, s ≠ 0 ∧ ∀ σ : K →+* ℂ, h.norm σ (1 ⊗ₜ s) ≤
      Real.exp (-h.lineDegree / Module.finrank ℚ K) *
        ((2 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)|) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  have : Nontrivial E := (subsingleton_or_nontrivial E).resolve_left fun _ ↦
    not_nontrivial (K ⊗[𝓞 K] E) (Module.nontrivial_of_finrank_eq_succ hE)
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : E)
  have ht : (1 : K) ⊗ₜ[𝓞 K] s₀ ≠ 0 := (map_ne_zero_iff _
    (Module.IsTorsionFree.mk_one_injective_of_isFractionRing K)).2 hs₀
  set C : ℝ := (2 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)| with hC
  set c : ℝ := Real.exp (-h.lineDegree / Module.finrank ℚ K) *
    C ^ (Module.finrank ℚ K : ℝ)⁻¹ with hcdef
  have hC0 : 0 ≤ C := by positivity
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hc : c ^ Module.finrank ℚ K = Real.exp (-h.lineDegree) * C := by
    rw [hcdef, mul_pow, Real.rpow_inv_natCast_pow hC0 hd, ← Real.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd)]
  obtain ⟨a, ha, ha0, hle⟩ := exists_ne_zero_mem_ideal_le _
    (h.minkowskiBound_le_volume_box hE hs₀ ht (by positivity) hc)
  obtain ⟨x, hx⟩ := (mem_ofSection_iff hE ht).1 ha
  refine ⟨x, fun hx0 ↦ ?_, fun σ ↦ ?_⟩
  · rw [hx0, TensorProduct.tmul_zero] at hx
    exact (smul_eq_zero.1 hx).elim ha0 ht
  · have hpos : 0 < h.placeNorm (InfinitePlace.mk σ) s₀ := by
      rw [placeNorm_mk]
      exact h.norm_pos (ComplexEmbedding.Codomain.one_tmul_ne_zero σ hs₀)
    rw [← genericNorm_one_tmul, ← hx, genericNorm_smul, genericNorm_one_tmul, ← placeNorm_mk]
    exact (le_div_iff₀ hpos).1 (hle (InfinitePlace.mk σ))

/-- **Effective sections.** If `r₂ log (2 / π) + (log |D|) / 2 ≤ deg^(E)`, where `r₂` is the number
of complex places and `D` is the discriminant of `K`, then the hermitian line has a nonzero section
of norm at most `1` at every embedding. -/
theorem exists_ne_zero_norm_le_one (hE : Module.finrank K (K ⊗[𝓞 K] E) = 1)
    (hdeg : nrComplexPlaces K * Real.log (2 / π) + Real.log |(discr K : ℝ)| / 2 ≤ h.lineDegree) :
    ∃ s : E, s ≠ 0 ∧ ∀ σ : K →+* ℂ, h.norm σ (1 ⊗ₜ s) ≤ 1 := by
  obtain ⟨s, hs, hle⟩ := h.exists_ne_zero_norm_le hE
  refine ⟨s, hs, fun σ ↦ (hle σ).trans ?_⟩
  have hD : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  have h2π : (0 : ℝ) < 2 / π := div_pos two_pos Real.pi_pos
  have hC : (0 : ℝ) < (2 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)| :=
    mul_pos (pow_pos h2π _) (Real.sqrt_pos.2 hD)
  have hlog : Real.log ((2 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)|) ≤ h.lineDegree := by
    rwa [Real.log_mul (pow_pos h2π _).ne' (Real.sqrt_pos.2 hD).ne', Real.log_pow,
      Real.log_sqrt hD.le]
  rw [Real.rpow_def_of_pos hC, ← Real.exp_add, Real.exp_le_one_iff, ← div_eq_mul_inv, ← add_div]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)

end TauCeti.HermitianMetric
