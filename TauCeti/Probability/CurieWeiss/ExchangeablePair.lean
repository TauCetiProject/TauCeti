/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.Law
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Concentration of the Curie–Weiss magnetisation by an exchangeable pair

For `N ≥ 1` spins, `β ≥ 0`, every field `h` and every `ε > 0`, the magnetisation `m` of the
Curie–Weiss law satisfies the mean-field equation `m = tanh (β m + h)` up to `2 ε`, outside an
event of probability at most `(2 + 2 β) / (N ε²)`.

The proof is Stein's method for exchangeable pairs. Draw `x` from the Curie–Weiss law `μ`, choose a
site `i` uniformly and redraw the spin at `i` from its conditional law given the other spins
(one step of the heat-bath dynamics). The spin at `i` then flips with probability
`(1 - σᵢ tᵢ) / 2`, where `tᵢ = tanh (β m'ᵢ + h)` and `m'ᵢ = (1 / N) ∑_{j ≠ i} σⱼ`. This flip
satisfies detailed balance with respect to `μ`, and the conditional mean of `∑ᵢ (σᵢ - σ'ᵢ)`
given `x` is `f x = (1 / N) ∑ᵢ (σᵢ - tᵢ)`. Detailed balance gives
`E[f g] = (1 / (2 N)) ∑ᵢ E[(σᵢ - tᵢ) (g x - g (flipᵢ x))]` for every `g`. For `g = f`, since
`tanh` is `1`-Lipschitz, this bounds `E[f²]` by `(2 + 2 β) / N`, and Markov's inequality bounds the
probability of `|f| ≥ ε`. Finally `f` is within `β / N` of `m - tanh (β m + h)`.

All expectations are finite sums over the configurations, weighted by the probabilities
`μ.real {x}`.

## Main statements

* `TauCeti.CurieWeiss.measureReal_two_mul_lt_abs_magnetization_sub_tanh_le`: for `N ≥ 1`, `β ≥ 0`
  and `ε > 0`, the probability that `|m - tanh (β m + h)| > 2 ε` is at most
  `(2 + 2 β) / (N ε²)`.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Section 2.5.2, Stein's method for exchangeable
  pairs (after Chatterjee). They write the constant as `2 + 4 d β`, which is `2 + 2 β` for the
  normalisation of `TauCeti.CurieWeiss.energy`.
-/

public section

open Finset MeasureTheory Real

namespace TauCeti.CurieWeiss

variable {N : ℕ} {β : ℝ}

/-- The heat-bath mean `tanh (β m'ᵢ + h)` of the spin at `i`, where
`m'ᵢ = (1 / N) ∑_{j ≠ i} spin x j`. -/
private noncomputable def cavityTanh (β h : ℝ) (x : Fin N → Bool) (i : Fin N) : ℝ :=
  tanh (β * ((∑ j ∈ univ.erase i, spin x j) / N) + h)

/-- The conditional mean `(1 / N) ∑ᵢ (spin x i - tanh (β m'ᵢ + h))` of the exchangeable pair. -/
private noncomputable def steinMean (β h : ℝ) (x : Fin N → Bool) : ℝ :=
  (∑ i, (spin x i - cavityTanh β h x i)) / N

/-- Detailed balance of the heat-bath flip at `i`: the probability of the configuration with spin
`+1` at `i`, times its flip probability `(1 - tᵢ) / 2`, equals the probability of the configuration
with spin `-1` at `i`, times its flip probability `(1 + tᵢ) / 2`. -/
private theorem curieWeiss_real_update_false_mul (β h : ℝ) (x : Fin N → Bool) (i : Fin N) :
    (curieWeiss N β h).real {Function.update x i false} * (1 - cavityTanh β h x i) =
      (curieWeiss N β h).real {Function.update x i true} * (1 + cavityTanh β h x i) := by
  set u := β * ((∑ j ∈ univ.erase i, spin x j) / N) + h with hu
  -- setting the spin at `i` to `+1` instead of `-1` adds `2 u` to `-energy`
  have henergy : -energy N β h (Function.update x i false) =
      -energy N β h (Function.update x i true) + 2 * u := by
    rw [energy_apply, energy_apply, sum_spin_update, sum_spin_update, spin_of_false rfl,
      spin_of_true rfl, hu]
    ring
  rw [curieWeiss_real_singleton, curieWeiss_real_singleton, henergy, cavityTanh,
    ← hu, tanh_eq, exp_add (-energy N β h _) (2 * u), two_mul, exp_add u u, Real.exp_neg u]
  have hZ := partitionFunction_pos N β h
  field_simp
  ring

/-- The weight `μ.real {x} * (spin x i - tᵢ x)` changes sign under the flip of the spin at `i`. -/
private theorem measureReal_bitFlip_mul_spin_sub_cavityTanh (β h : ℝ) (x : Fin N → Bool)
    (i : Fin N) :
    (curieWeiss N β h).real {bitFlip i x} *
        (spin (bitFlip i x) i - cavityTanh β h (bitFlip i x) i) =
      -((curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i)) := by
  have hsum : ∑ j ∈ univ.erase i, spin (bitFlip i x) j = ∑ j ∈ univ.erase i, spin x j :=
    sum_congr rfl fun j hj ↦ spin_bitFlip_of_ne (ne_of_mem_erase hj) x
  have ht : cavityTanh β h (bitFlip i x) i = cavityTanh β h x i := by
    simp only [cavityTanh, hsum]
  have hbal := curieWeiss_real_update_false_mul β h x i
  rw [ht, spin_bitFlip_self, bitFlip_apply]
  cases hx : x i
  · have hu : Function.update x i false = x := by rw [← hx, Function.update_eq_self]
    rw [hu] at hbal
    rw [spin_of_false hx, Bool.not_false]
    linear_combination hbal
  · have hu : Function.update x i true = x := by rw [← hx, Function.update_eq_self]
    rw [hu] at hbal
    rw [spin_of_true hx, Bool.not_true]
    linear_combination hbal

/-- **The exchangeable-pair identity** at a site `i`: for every function `g`,
`∑ₓ μ{x} (σᵢ - tᵢ) g x = (1 / 2) ∑ₓ μ{x} (σᵢ - tᵢ) (g x - g (flipᵢ x))`. -/
private theorem sum_mul_spin_sub_cavityTanh_mul (β h : ℝ) (i : Fin N)
    (g : (Fin N → Bool) → ℝ) :
    ∑ x, (curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i) * g x =
      (∑ x, (curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i) *
        (g x - g (bitFlip i x))) / 2 := by
  have h1 := Equiv.sum_comp (bitFlip i) fun x ↦
    (curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i) * g x
  simp only [measureReal_bitFlip_mul_spin_sub_cavityTanh, neg_mul, sum_neg_distrib] at h1
  have h2 : ∑ x, (curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i) *
        (g x - g (bitFlip i x)) =
      ∑ x, (curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i) * g x -
        ∑ x, (curieWeiss N β h).real {x} * (spin x i - cavityTanh β h x i) * g (bitFlip i x) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ mul_sub _ _ _
  rw [h2]
  linarith

/-- Flipping one spin moves each heat-bath mean by at most `2 β / N`. -/
private theorem abs_cavityTanh_sub_le (hβ : 0 ≤ β) (h : ℝ) (x : Fin N → Bool) (i j : Fin N) :
    |cavityTanh β h x j - cavityTanh β h (bitFlip i x) j| ≤ 2 * β / N := by
  have hsum : |∑ k ∈ univ.erase j, spin x k - ∑ k ∈ univ.erase j, spin (bitFlip i x) k| ≤ 2 := by
    rw [← sum_sub_distrib, sum_spin_sub_spin_bitFlip]
    split_ifs
    · rw [abs_mul, abs_spin]
      norm_num
    · norm_num
  simp only [cavityTanh]
  rw [← Real.dist_eq]
  refine (lipschitzWith_tanh.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [show β * ((∑ k ∈ univ.erase j, spin x k) / N) + h -
      (β * ((∑ k ∈ univ.erase j, spin (bitFlip i x) k) / N) + h) =
      β / N * (∑ k ∈ univ.erase j, spin x k - ∑ k ∈ univ.erase j, spin (bitFlip i x) k) by ring,
    abs_mul, abs_of_nonneg (by positivity), mul_comm 2 β, mul_div_right_comm]
  gcongr

/-- Flipping one spin moves the conditional mean `f` by at most `(2 + 2 β) / N`. -/
private theorem abs_steinMean_sub_le (hβ : 0 ≤ β) (h : ℝ) (x : Fin N → Bool)
    (i : Fin N) :
    |steinMean β h x - steinMean β h (bitFlip i x)| ≤ (2 + 2 * β) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have heq : steinMean β h x - steinMean β h (bitFlip i x) =
      (∑ k, (spin x k - spin (bitFlip i x) k) -
        ∑ k, (cavityTanh β h x k - cavityTanh β h (bitFlip i x) k)) / N := by
    simp only [steinMean, sum_sub_distrib]
    ring
  have h1 : |∑ k, (spin x k - spin (bitFlip i x) k)| = 2 := by
    simp only [sum_spin_sub_spin_bitFlip, mem_univ, ↓reduceIte, abs_mul, abs_spin]
    norm_num
  have h2 : |∑ k, (cavityTanh β h x k - cavityTanh β h (bitFlip i x) k)| ≤ 2 * β := by
    calc _ ≤ ∑ _k : Fin N, 2 * β / N := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun k _ ↦ abs_cavityTanh_sub_le hβ h x i k)
      _ = 2 * β := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  rw [heq, abs_div, Nat.abs_cast, div_le_div_iff_of_pos_right hN']
  linarith [abs_sub (∑ k, (spin x k - spin (bitFlip i x) k))
    (∑ k, (cavityTanh β h x k - cavityTanh β h (bitFlip i x) k))]

/-- The conditional mean `f` lies within `β / N` of `m - tanh (β m + h)`. -/
private theorem abs_steinMean_sub_le_div (hN : 0 < N) (hβ : 0 ≤ β) (h : ℝ) (x : Fin N → Bool) :
    |steinMean β h x - (magnetization x - tanh (β * magnetization x + h))| ≤ β / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk (k : Fin N) : |tanh (β * magnetization x + h) - cavityTanh β h x k| ≤ β / N := by
    rw [cavityTanh, sum_erase_eq_sub (mem_univ k), ← Real.dist_eq]
    refine (lipschitzWith_tanh.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [magnetization_def, show β * ((∑ j, spin x j) / N) + h -
        (β * ((∑ j, spin x j - spin x k) / N) + h) = β / N * spin x k by ring, abs_mul, abs_spin,
      mul_one, abs_of_nonneg (by positivity)]
  have heq : steinMean β h x - (magnetization x - tanh (β * magnetization x + h)) =
      (∑ k, (tanh (β * magnetization x + h) - cavityTanh β h x k)) / N := by
    rw [steinMean, magnetization_def, sum_sub_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, abs_div, Nat.abs_cast, div_le_iff₀ hN']
  calc _ ≤ ∑ _k : Fin N, β / N := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ hk k)
    _ = β / N * N := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **The second moment of the conditional mean**: `E[f²] ≤ (2 + 2 β) / N`. -/
private theorem sum_measureReal_mul_steinMean_sq_le (hβ : 0 ≤ β) (h : ℝ) :
    ∑ x, (curieWeiss N β h).real {x} * steinMean β h x ^ 2 ≤ (2 + 2 * β) / N := by
  set μ := curieWeiss N β h
  have hsite (i : Fin N) :
      ∑ x, μ.real {x} * (spin x i - cavityTanh β h x i) * steinMean β h x ≤ (2 + 2 * β) / N := by
    rw [sum_mul_spin_sub_cavityTanh_mul]
    calc _ ≤ (∑ x, μ.real {x} * (2 * ((2 + 2 * β) / N))) / 2 := by
          refine div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ ?_) two_pos.le
          have h2 : |spin x i - cavityTanh β h x i| ≤ 2 := by
            rw [cavityTanh]
            linarith [abs_sub (spin x i) (tanh (β * ((∑ j ∈ univ.erase i, spin x j) / N) + h)),
              abs_spin x i, abs_tanh_lt_one (β * ((∑ j ∈ univ.erase i, spin x j) / N) + h)]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
          gcongr
          exact abs_steinMean_sub_le hβ h x i
      _ = (2 + 2 * β) / N := by
        rw [← sum_mul, sum_measureReal_singleton, coe_univ, probReal_univ]
        ring
  have hpt (x : Fin N → Bool) : μ.real {x} * steinMean β h x ^ 2 =
      (∑ i, μ.real {x} * (spin x i - cavityTanh β h x i) * steinMean β h x) / N := by
    rw [← sum_mul, ← mul_sum, steinMean]
    ring
  calc _ = (∑ i, ∑ x, μ.real {x} * (spin x i - cavityTanh β h x i) * steinMean β h x) / N := by
        rw [sum_congr rfl fun x _ ↦ hpt x, ← sum_div, sum_comm]
    _ ≤ (∑ _i : Fin N, (2 + 2 * β) / N) / N := by
        gcongr with i
        exact hsite i
    _ = (2 + 2 * β) / N := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases eq_or_ne (N : ℝ) 0 with h0 | h0
        · simp [h0]
        · field_simp

/-- **Markov's inequality for the conditional mean**: `μ(|f| ≥ ε) ≤ (2 + 2 β) / (N ε²)`. -/
private theorem measureReal_le_abs_steinMean_le (hβ : 0 ≤ β) (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (curieWeiss N β h).real {x | ε ≤ |steinMean β h x|} ≤ (2 + 2 * β) / (N * ε ^ 2) := by
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := curieWeiss N β h)
    (f := fun x ↦ steinMean β h x ^ 2) (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
    Integrable.of_finite (ε ^ 2)
  rw [integral_fintype Integrable.of_finite] at hM
  simp only [smul_eq_mul, sq_le_sq, abs_of_pos hε] at hM
  rw [← div_div, le_div_iff₀ (by positivity)]
  linarith [sum_measureReal_mul_steinMean_sq_le (N := N) hβ h]

/-- **Concentration on the mean-field equation at finite `N`**: for `N ≥ 1` spins, `β ≥ 0`, every
field `h` and every `ε > 0`, the magnetisation `m` of the Curie–Weiss law satisfies
`|m - tanh (β m + h)| > 2 ε` with probability at most `(2 + 2 β) / (N ε²)`. -/
theorem measureReal_two_mul_lt_abs_magnetization_sub_tanh_le (hN : 0 < N) (hβ : 0 ≤ β) (h : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (curieWeiss N β h).real
        {x | 2 * ε < |magnetization x - tanh (β * magnetization x + h)|} ≤
      (2 + 2 * β) / (N * ε ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_or_gt 1 ε with hε1 | hε1
  · -- `|m| ≤ 1` and `|tanh| < 1`, so the event is empty
    have hempty : {x : Fin N → Bool | 2 * ε < |magnetization x - tanh (β * magnetization x + h)|}
        = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq] at hx
      linarith [abs_sub (magnetization x) (tanh (β * magnetization x + h)),
        abs_magnetization_le_one x, abs_tanh_lt_one (β * magnetization x + h)]
    rw [hempty, measureReal_empty]
    positivity
  rcases lt_or_ge (N * ε) β with hβN | hβN
  · -- the bound is at least `1`
    refine measureReal_le_one.trans ((one_le_div (by positivity)).2 ?_)
    have : (N : ℝ) * ε ^ 2 ≤ N * ε := by
      rw [sq, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hε1.le
    linarith
  · refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_le_abs_steinMean_le hβ h hε)
    rw [Set.mem_ofPred_eq] at hx ⊢
    have h1 := abs_steinMean_sub_le_div hN hβ h x
    have h2 : β / N ≤ ε := (div_le_iff₀ hN').2 (by linarith)
    linarith [abs_sub_abs_le_abs_sub (magnetization x - tanh (β * magnetization x + h))
      (steinMean β h x), abs_sub_comm (magnetization x - tanh (β * magnetization x + h))
      (steinMean β h x)]

end TauCeti.CurieWeiss
