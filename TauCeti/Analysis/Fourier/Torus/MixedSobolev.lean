/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Sobolev
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.Fourier.Torus.ApproximationNumber
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.SpecificLimits.Log.CountingInversion
import TauCeti.NumberTheory.HyperbolicCross.Smooth

/-!
# Approximation numbers of Sobolev embeddings of dominating mixed smoothness

The Sobolev space `Hˢ_mix(𝕋ᵈ)` of dominating mixed smoothness, with the squared norm
`∑ₖ ∏ⱼ (1 + kⱼ²)ˢ |f̂(k)|²`, is isometric to `L²(𝕋ᵈ)` by the inverse multiplier. Its embedding into
`L²(𝕋ᵈ)` is realised on `L²` as the Fourier multiplier with the symbol `∏ⱼ (1 + kⱼ²) ^ (-s/2)`.

Its approximation numbers satisfy `aₘ ∼ (2ᵈ / (d - 1)! · (log m) ^ (d - 1) / m) ^ s` for `d ≥ 1`.
So the rate `m ^ (-s)` of the circle is lost only by a power of the logarithm, whereas for the
isotropic space `Hˢ(𝕋ᵈ)` the rate is `m ^ (-s/d)`.

The approximation numbers are the values of the symbol in decreasing order, so the number of `k`
with `∏ⱼ √(1 + kⱼ²) ≤ x` passes `m` at `x = aₘ ^ (-1/s)`. This number of points is known
asymptotically (`TauCeti.tendsto_ncard_prod_sqrt_one_add_sq_le`), and
`tendsto_natCast_div_mul_log_pow_of_tendsto` inverts it.

## Main definitions

* `TauCeti.UnitAddTorus.mixedWeight`: the symbol `∏ⱼ (1 + kⱼ²) ^ (-s/2)`.
* `TauCeti.UnitAddTorus.mixedMultiplier`: the Fourier multiplier with symbol `mixedWeight d s`.

## Main results

* `TauCeti.UnitAddTorus.tendsto_singularValue_mixedMultiplier`: the asymptotic constant.

## References

* D. Dung, V. Temlyakov and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics, CRM Barcelona, Birkhäuser, 2018, (10.2.2), p. 174, where the asymptotic constant is
  stated.
-/

public section

noncomputable section

open Filter Real Topology
open scoped NNReal

namespace TauCeti.UnitAddTorus

/-- The mixed Sobolev symbol `∏ⱼ (1 + kⱼ²) ^ (-s/2)`. -/
def mixedWeight (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : ℝ :=
  ∏ j, (1 + ((k j : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2))

/-- The value of the mixed Sobolev symbol at `k` is `∏ⱼ (1 + kⱼ²) ^ (-s/2)`. -/
theorem mixedWeight_def (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    mixedWeight d s k = ∏ j, (1 + ((k j : ℤ) : ℝ) ^ 2) ^ (-((s : ℝ) / 2)) := by
  rw [mixedWeight]

/-- The mixed Sobolev symbol is positive. -/
theorem mixedWeight_pos (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : 0 < mixedWeight d s k :=
  Finset.prod_pos fun _ _ ↦ rpow_pos_of_pos (by positivity) _

/-- The mixed Sobolev symbol is bounded by `1`, so that it defines a bounded multiplier. -/
theorem abs_mixedWeight_le_one (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) : |mixedWeight d s k| ≤ 1 := by
  rw [abs_of_pos (mixedWeight_pos d s k), mixedWeight_def]
  exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦
    rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
      (neg_nonpos.mpr (by positivity))

/-- The mixed Sobolev symbol is the power `-s` of `∏ⱼ √(1 + kⱼ²)`. -/
theorem mixedWeight_eq_rpow (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    mixedWeight d s k = (∏ j, √(1 + ((k j : ℤ) : ℝ) ^ 2)) ^ (-(s : ℝ)) := by
  rw [mixedWeight_def, ← finsetProd_rpow _ _ fun _ _ ↦ sqrt_nonneg _]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sqrt_eq_rpow, ← rpow_mul (by positivity)]
  congr 1
  ring

/-- In one variable the mixed Sobolev symbol is the isotropic one. -/
theorem mixedWeight_one (s : ℝ≥0) : mixedWeight 1 s = sobolevWeight 1 s := by
  ext k
  simp [mixedWeight_def, sobolevWeight_def]

/-- The norm of the entry of the mixed Sobolev symbol at `k` is `mixedWeight d s k`. -/
theorem norm_boundedSymbol_mixedWeight (d : ℕ) (s : ℝ≥0) (k : Fin d → ℤ) :
    ‖boundedSymbol (mixedWeight d s) (abs_mixedWeight_le_one d s) k‖ = mixedWeight d s k := by
  rw [norm_boundedSymbol, abs_of_pos (mixedWeight_pos d s k)]

/-- The embedding of the Sobolev space `Hˢ_mix(𝕋ᵈ)` of dominating mixed smoothness into `L²(𝕋ᵈ)`,
realised on `L²` as the multiplier with symbol `mixedWeight d s`. -/
def mixedMultiplier (d : ℕ) (s : ℝ≥0) :=
  fourierMultiplier (boundedSymbol (mixedWeight d s) (abs_mixedWeight_le_one d s))

/-- `mixedMultiplier d s` is the Fourier multiplier with symbol `mixedWeight d s`. -/
theorem mixedMultiplier_def (d : ℕ) (s : ℝ≥0) :
    mixedMultiplier d s =
      fourierMultiplier (boundedSymbol (mixedWeight d s) (abs_mixedWeight_le_one d s)) := by
  rw [mixedMultiplier]

/-- On the circle the mixed Sobolev multiplier is the isotropic one. -/
theorem mixedMultiplier_one (s : ℝ≥0) : mixedMultiplier 1 s = sobolevMultiplier 1 s := by
  simp only [mixedMultiplier_def, sobolevMultiplier_def, mixedWeight_one]

/-! ### Approximation numbers -/

variable {d : ℕ}

/-- If the symbol is at most `t` outside a finite set of at most `m` frequencies, then `aₘ ≤ t`. -/
theorem singularValue_mixedMultiplier_le {s : ℝ≥0} {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {S : Finset (Fin d → ℤ)} (hS : S.card ≤ m) (h : ∀ k ∉ S, mixedWeight d s k ≤ t) :
    ((mixedMultiplier d s).singularValue m : ℝ) ≤ t := by
  rw [mixedMultiplier_def, singularValue_fourierMultiplier]
  refine (NNReal.coe_le_coe.mpr (lp.singularValue_diagonalCLM_le _ hS (C := t.toNNReal)
    fun k hk ↦ ?_)).trans_eq (coe_toNNReal t ht)
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_boundedSymbol_mixedWeight, coe_toNNReal t ht]
  exact h k hk

/-- At most `m` frequencies have a value of the symbol larger than `aₘ`. -/
theorem card_le_of_singularValue_mixedMultiplier_lt {s : ℝ≥0} {m : ℕ} {S : Finset (Fin d → ℤ)}
    (h : ∀ k ∈ S, ((mixedMultiplier d s).singularValue m : ℝ) < mixedWeight d s k) :
    S.card ≤ m := by
  simp only [mixedMultiplier_def, singularValue_fourierMultiplier] at h
  refine lp.card_le_of_singularValue_diagonalCLM_le (p := 2)
    (boundedSymbol (mixedWeight d s) (abs_mixedWeight_le_one d s)) le_rfl fun k hk ↦ ?_
  rw [← NNReal.coe_lt_coe, coe_nnNorm, norm_boundedSymbol_mixedWeight]
  exact h k hk

/-- For `d ≥ 1` no approximation number of the mixed Sobolev embedding vanishes. -/
theorem singularValue_mixedMultiplier_pos (hd : 1 ≤ d) (s : ℝ≥0) (m : ℕ) :
    0 < ((mixedMultiplier d s).singularValue m : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine lt_of_le_of_ne (NNReal.coe_nonneg _) fun h ↦ ?_
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (Fin d → ℤ) (m + 1)
  have := card_le_of_singularValue_mixedMultiplier_lt (S := S) (s := s) (m := m) fun k _ ↦
    h ▸ mixedWeight_pos d s k
  omega

/-- For `s = 0` and `d ≥ 1` every approximation number is `1`. -/
theorem singularValue_mixedMultiplier_zero (hd : 1 ≤ d) (m : ℕ) :
    ((mixedMultiplier d 0).singularValue m : ℝ) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 (k : Fin d → ℤ) : mixedWeight d 0 k = 1 := by simp [mixedWeight_def]
  refine le_antisymm (singularValue_mixedMultiplier_le (S := ∅) zero_le_one (by simp)
    fun k _ ↦ (h1 k).le) (not_lt.mp fun h ↦ ?_)
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq (Fin d → ℤ) (m + 1)
  have := card_le_of_singularValue_mixedMultiplier_lt (S := S) fun k _ ↦ h.trans_eq (h1 k).symm
  omega

/-- The number of `k` with `∏ⱼ √(1 + kⱼ²) ≤ x` is at most `m` for `x < aₘ ^ (-1/s)`. -/
private theorem ncard_le_of_lt_rpow (hd : 1 ≤ d) {s : ℝ≥0} (hs : 0 < s) (m : ℕ) {x : ℝ}
    (hx : x < ((mixedMultiplier d s).singularValue m : ℝ) ^ (-(s : ℝ))⁻¹) :
    {k : Fin d → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x}.ncard ≤ m := by
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_prod_sqrt_one_add_sq_le d x)]
  refine card_le_of_singularValue_mixedMultiplier_lt (s := s) fun k hk ↦ ?_
  have hk' : ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x := by simpa using hk
  rw [mixedWeight_eq_rpow]
  exact (lt_rpow_inv_iff_of_neg (Finset.prod_pos fun _ _ ↦ by positivity)
    (singularValue_mixedMultiplier_pos hd s m) (by simpa using hs)).mp (hk'.trans_lt hx)

/-- The number of `k` with `∏ⱼ √(1 + kⱼ²) ≤ x` is at least `m` for `x > aₘ ^ (-1/s)`. -/
private theorem le_ncard_of_rpow_lt (hd : 1 ≤ d) {s : ℝ≥0} (hs : 0 < s) (m : ℕ) {x : ℝ}
    (hx : ((mixedMultiplier d s).singularValue m : ℝ) ^ (-(s : ℝ))⁻¹ < x) :
    m ≤ {k : Fin d → ℤ | ∏ j, √(1 + (k j : ℝ) ^ 2) ≤ x}.ncard := by
  have ha := singularValue_mixedMultiplier_pos hd s m
  have hx0 : 0 < x := (rpow_pos_of_pos ha _).trans hx
  by_contra! hlt
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_prod_sqrt_one_add_sq_le d x)] at hlt
  refine ((rpow_inv_lt_iff_of_neg ha hx0 (by simpa using hs)).mp hx).not_ge ?_
  refine singularValue_mixedMultiplier_le (by positivity) hlt.le fun k hk ↦ ?_
  have hk' : x < ∏ j, √(1 + (k j : ℝ) ^ 2) := by simpa using hk
  rw [mixedWeight_eq_rpow]
  exact rpow_le_rpow_of_nonpos hx0 hk'.le (by simp)

/-- **The asymptotic constant for dominating mixed smoothness** (Kühn, Sickel and Ullrich). For
`d ≥ 1` and `s ≥ 0` the approximation numbers `aₘ` of the embedding of `Hˢ_mix(𝕋ᵈ)` into `L²(𝕋ᵈ)`
satisfy `m ^ s (log m) ^ (-(d - 1) s) aₘ → (2ᵈ / (d - 1)!) ^ s`. -/
theorem tendsto_singularValue_mixedMultiplier (hd : 1 ≤ d) (s : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (s : ℝ) / log m ^ (((d : ℝ) - 1) * s) *
      (mixedMultiplier d s).singularValue m) atTop
      (𝓝 ((2 ^ d / ((d - 1).factorial : ℝ)) ^ (s : ℝ))) := by
  rcases eq_zero_or_pos s with rfl | hs
  · simp [singularValue_mixedMultiplier_zero hd]
  have h := (tendsto_natCast_div_mul_log_pow_of_tendsto
    (tendsto_ncard_prod_sqrt_one_add_sq_le hd)
    (fun m _ hx ↦ by exact_mod_cast ncard_le_of_lt_rpow hd hs m hx)
    (fun m _ hx ↦ by exact_mod_cast le_ncard_of_rpow_lt hd hs m hx)).rpow_const
      (p := (s : ℝ)) (Or.inr s.coe_nonneg)
  refine h.congr fun m ↦ ?_
  have ha := singularValue_mixedMultiplier_pos hd s m
  have hlog : 0 ≤ log m := log_natCast_nonneg m
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd' : ((d - 1 : ℕ) : ℝ) = d - 1 := by push_cast [hd]; ring
  rw [div_rpow m.cast_nonneg (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul ha.le, ← rpow_natCast, ← rpow_mul hlog, hd', inv_neg, neg_mul,
    inv_mul_cancel₀ hs', rpow_neg_one]
  field

end TauCeti.UnitAddTorus
