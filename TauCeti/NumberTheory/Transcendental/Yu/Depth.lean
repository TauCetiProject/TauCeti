/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import TauCeti.NumberTheory.Padics.PowSubOne

/-!
# Yu's depth parameters `κ` and `θ` (Yu 1990, Lemma 1.1)

Let `p` be a prime and `e ≥ 1` a ramification index. Yu's integer `κ` is defined by

`p ^ (κ - 1) (p - 1) ≤ (1 + (p - 1) / p) e < p ^ κ (p - 1)`,  (1.1)

equivalently `p ^ κ (p - 1) ≤ (2 p - 1) e < p ^ (κ + 1) (p - 1)` after multiplying by `p`, so
`κ` is the base-`p` logarithm of `⌊(2 p - 1) e / (p - 1)⌋` (`TauCeti.Yu.kappa`). His rational
number `θ` (`TauCeti.Yu.theta`) is

`θ = 1` if `κ ≥ 1` and `p ^ (κ - 1) (p - 1) > e`, and `θ = p ^ κ / ((2 + 1 / (p - 1)) e)`
otherwise.  (1.2)

The inequalities between `κ`, `θ`, `p` and `e` use at most `2 ≤ p` and `0 < e`, and each assumes
only the ones it fails without: `θ ≤ 1` and (1.4) hold for all `p` and `e`, through the junk value
`x / 0 = 0` when `p ≤ 1` or `e = 0`.

Yu's Lemma 1.1 says that if `ord_p (β - 1) ≥ 1 / e` then `ord_p (β ^ p ^ κ - 1) > θ + 1 / (p - 1)`:
the power `β ^ p ^ κ` lies in the exponential disc, with the margin `θ` that the extrapolation
of Yu's auxiliary functions consumes. In norms, `‖β - 1‖ ≤ p ^ (-1 / e)` implies
`‖β ^ p ^ κ - 1‖ < p ^ (-(θ + 1 / (p - 1)))`
(`TauCeti.Yu.norm_pow_prime_pow_kappa_sub_one_lt`). This holds in every ultrametric seminormed
ring with a bounded `ℚ_[p]`-action, such as a finite extension of `ℚ_[p]` or `ℂ_[p]`, where `e`
is the ramification index of a finite extension inside which `β` lies. The proof is the iterated
`p`-th power estimate `TauCeti.norm_pow_prime_pow_sub_one_lt_rpow` together with the inequality
`θ + 1 / (p - 1) < p ^ j / e + (κ - j)` for every `j ≤ κ`, checked separately for `j = κ`,
`j = κ - 1` and `j ≤ κ - 2`.

Yu applies the lemma to `α ζ ^ r'`, where `ζ` is a root of unity of order dividing `G` and
`α ζ ^ r'` is a principal unit of depth `1 / e`. With `r ≡ p ^ κ r' (mod G)` this gives Yu's (2.24),
`‖α ^ p ^ κ ζ ^ r - 1‖ < p ^ (-(θ + 1 / (p - 1)))`
(`TauCeti.Yu.norm_pow_prime_pow_kappa_mul_pow_sub_one_lt`), and this bound lies inside the
exponential disc of radius `p ^ (-1 / (p - 1))` (`TauCeti.Yu.rpow_neg_theta_add_lt_amiceRadius`).
These are the elements whose logarithms and `q`-th roots enter Yu's auxiliary functions.

## Main results

* `TauCeti.Yu.kappa`, `TauCeti.Yu.theta`: Yu's parameters (1.1) and (1.2), with the
  characterisation `TauCeti.Yu.kappa_eq_iff` and the two values `TauCeti.Yu.theta_eq_one` and
  `TauCeti.Yu.theta_eq_div`.
* `TauCeti.Yu.pow_kappa_mul_le` and `TauCeti.Yu.lt_pow_kappa_succ_mul`: the two inequalities
  (1.1).
* `TauCeti.Yu.inv_lt_theta`, `TauCeti.Yu.theta_le_one`: `1 / p < θ ≤ 1`, Yu's (1.3), so
  `0 < θ` (`TauCeti.Yu.theta_pos`).
* `TauCeti.Yu.pow_kappa_div_le_div_mul_theta`, `TauCeti.Yu.pow_kappa_div_mul_theta_le`:
  `p ^ κ / e ≤ p ^ κ / (e θ) ≤ 2 + 1 / (p - 1)`, Yu's (1.4).
* `TauCeti.Yu.norm_pow_prime_pow_kappa_sub_one_lt`: Yu's Lemma 1.1.
* `TauCeti.Yu.norm_pow_prime_pow_kappa_mul_pow_sub_one_lt`: Yu's (2.24).

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §1,
  (1.1)–(1.4) and Lemma 1.1, and §2, (2.24).
* K. Yu, *Linear forms in p-adic logarithms*, Acta Arith. 53 (1989), 107–186, Lemma 1.2.
-/

public section

namespace TauCeti.Yu

/-- **Yu's integer `κ`** (Yu 1990, (1.1)): the integer with
`p ^ (κ - 1) (p - 1) ≤ (1 + (p - 1) / p) e < p ^ κ (p - 1)`. After multiplying by `p` this
reads `p ^ κ (p - 1) ≤ (2 p - 1) e < p ^ (κ + 1) (p - 1)`, so `κ` is the base-`p` logarithm of
`⌊(2 p - 1) e / (p - 1)⌋`. -/
def kappa (p e : ℕ) : ℕ :=
  Nat.log p ((2 * p - 1) * e / (p - 1))

/-- **Yu's depth margin `θ`** (Yu 1990, (1.2)): `θ = 1` if `κ ≥ 1` and
`p ^ (κ - 1) (p - 1) > e`, and `θ = p ^ κ / ((2 + 1 / (p - 1)) e)` otherwise. -/
noncomputable def theta (p e : ℕ) : ℝ :=
  if 1 ≤ kappa p e ∧ e < p ^ (kappa p e - 1) * (p - 1) then 1
  else (p : ℝ) ^ kappa p e / ((2 + 1 / ((p : ℝ) - 1)) * e)

variable {p e : ℕ}

private theorem ne_zero_div (hp : 2 ≤ p) (he : 0 < e) : (2 * p - 1) * e / (p - 1) ≠ 0 := by
  exact (Nat.div_pos ((by omega : p - 1 ≤ 2 * p - 1).trans (Nat.le_mul_of_pos_right _ he))
    (by omega)).ne'

/-- The lower inequality of Yu's (1.1), multiplied by `p`: `p ^ κ (p - 1) ≤ (2 p - 1) e`. -/
theorem pow_kappa_mul_le (he : 0 < e) : p ^ kappa p e * (p - 1) ≤ (2 * p - 1) * e := by
  rcases lt_or_ge p 2 with hp | hp
  · simp [Nat.sub_eq_zero_of_le (by omega : p ≤ 1)]
  exact (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self p (ne_zero_div hp he))

/-- The upper inequality of Yu's (1.1), multiplied by `p`: `(2 p - 1) e < p ^ (κ + 1) (p - 1)`. -/
theorem lt_pow_kappa_succ_mul (hp : 2 ≤ p) (e : ℕ) :
    (2 * p - 1) * e < p ^ (kappa p e + 1) * (p - 1) :=
  (Nat.div_lt_iff_lt_mul (by have := hp; omega)).1
    (Nat.lt_pow_succ_log_self hp _)

/-- **Characterisation of Yu's `κ`** by (1.1), multiplied by `p`: `κ = k` if and only if
`p ^ k (p - 1) ≤ (2 p - 1) e < p ^ (k + 1) (p - 1)`. -/
theorem kappa_eq_iff (hp : 2 ≤ p) (he : 0 < e) {k : ℕ} :
    kappa p e = k ↔
      p ^ k * (p - 1) ≤ (2 * p - 1) * e ∧ (2 * p - 1) * e < p ^ (k + 1) * (p - 1) := by
  rw [kappa, Nat.log_eq_iff (Or.inr ⟨hp, ne_zero_div hp he⟩),
    Nat.le_div_iff_mul_le (by omega), Nat.div_lt_iff_lt_mul (by omega)]

/-- If `κ ≥ 1` and `p ^ (κ - 1) (p - 1) > e`, then Yu's `θ` is `1`. -/
theorem theta_eq_one (h : 1 ≤ kappa p e ∧ e < p ^ (kappa p e - 1) * (p - 1)) : theta p e = 1 :=
  ite_eq_left h

/-- Unless `κ ≥ 1` and `p ^ (κ - 1) (p - 1) > e`, Yu's `θ` is `p ^ κ / ((2 + 1 / (p - 1)) e)`. -/
theorem theta_eq_div (h : ¬(1 ≤ kappa p e ∧ e < p ^ (kappa p e - 1) * (p - 1))) :
    theta p e = (p : ℝ) ^ kappa p e / ((2 + 1 / ((p : ℝ) - 1)) * e) :=
  ite_eq_right h

/-- When `κ = 0`, as for `p ≤ 1` or `e = 0`, Yu's `θ` is `1 / ((2 + 1 / (p - 1)) e)`. -/
private theorem theta_of_kappa_eq_zero (h : kappa p e = 0) :
    theta p e = 1 / ((2 + 1 / ((p : ℝ) - 1)) * e) := by
  rw [theta_eq_div (by simp [h]), h, pow_zero]

/-- Yu's condition for `θ = 1`, `κ ≥ 1` and `p ^ (κ - 1) (p - 1) > e`, multiplied by `p`. -/
private theorem theta_cond_iff (hp : 2 ≤ p) (he : 0 < e) :
    (1 ≤ kappa p e ∧ e < p ^ (kappa p e - 1) * (p - 1)) ↔ p * e < p ^ kappa p e * (p - 1) := by
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨k, hk'⟩ : ∃ k, kappa p e = k + 1 := ⟨kappa p e - 1, by omega⟩
    rw [hk', Nat.add_sub_cancel] at h
    rw [hk', pow_succ, mul_comm (p ^ k) p, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h (by omega)
  · intro h
    obtain ⟨k, hk'⟩ : ∃ k, kappa p e = k + 1 := by
      refine ⟨kappa p e - 1, ?_⟩
      by_contra hk
      rw [show kappa p e = 0 by omega, pow_zero, one_mul] at h
      have := Nat.le_mul_of_pos_right p he
      omega
    refine ⟨by omega, ?_⟩
    rw [hk', Nat.add_sub_cancel]
    rw [hk', pow_succ, mul_comm (p ^ k) p, mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h

/-- Yu's (1.1) over `ℝ`. -/
private theorem kappa_real (hp : 2 ≤ p) (he : 0 < e) :
    (p : ℝ) ^ kappa p e * ((p : ℝ) - 1) ≤ (2 * p - 1) * e ∧
      (2 * p - 1) * (e : ℝ) < (p : ℝ) ^ kappa p e * p * ((p : ℝ) - 1) := by
  have h1 := (by omega : 1 ≤ p)
  have hle := pow_kappa_mul_le (p := p) he
  have hlt := lt_pow_kappa_succ_mul hp e
  rw [pow_succ] at hlt
  have hle' := (Nat.cast_le (α := ℝ)).2 hle
  have hlt' := (Nat.cast_lt (α := ℝ)).2 hlt
  push_cast [Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ 2 * p)] at hle' hlt'
  exact ⟨hle', hlt'⟩

/-- The two cases of Yu's `θ`, over `ℝ` and with the second value written as
`p ^ κ (p - 1) / ((2 p - 1) e)`. -/
private theorem theta_cases (hp : 2 ≤ p) (he : 0 < e) :
    ((p : ℝ) * e < (p : ℝ) ^ kappa p e * ((p : ℝ) - 1) ∧ theta p e = 1) ∨
      ((p : ℝ) ^ kappa p e * ((p : ℝ) - 1) ≤ (p : ℝ) * e ∧
        theta p e = (p : ℝ) ^ kappa p e * ((p : ℝ) - 1) / ((2 * p - 1) * e)) := by
  have h1 := (by omega : 1 ≤ p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hcast : ((p * e : ℕ) : ℝ) < ((p ^ kappa p e * (p - 1) : ℕ) : ℝ) ↔
      (p : ℝ) * e < (p : ℝ) ^ kappa p e * ((p : ℝ) - 1) := by
    push_cast [Nat.cast_sub h1]
    rfl
  by_cases h : 1 ≤ kappa p e ∧ e < p ^ (kappa p e - 1) * (p - 1)
  · exact Or.inl ⟨hcast.1 (Nat.cast_lt.2 ((theta_cond_iff hp he).1 h)), theta_eq_one h⟩
  · refine Or.inr ⟨not_lt.1 fun h' ↦ h ((theta_cond_iff hp he).2 (Nat.cast_lt.1 (hcast.2 h'))), ?_⟩
    rw [theta_eq_div h]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
    have : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp
    ring

/-- **Yu's (1.3), lower bound**: `1 / p < θ`. -/
theorem inv_lt_theta (hp : 2 ≤ p) (he : 0 < e) : (p : ℝ)⁻¹ < theta p e := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨-, h2⟩ := kappa_real hp he
  rcases theta_cases hp he with ⟨-, hθ⟩ | ⟨-, hθ⟩
  · rw [hθ]
    exact inv_lt_one_of_one_lt₀ hp1
  · rw [hθ, inv_lt_iff_one_lt_mul₀ (by positivity), div_mul_eq_mul_div,
      one_lt_div (by nlinarith)]
    linarith [show (p : ℝ) ^ kappa p e * (p - 1) * p = p ^ kappa p e * p * (p - 1) by ring]

/-- **Yu's (1.3), upper bound**: `θ ≤ 1`. -/
theorem theta_le_one : theta p e ≤ 1 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [theta_of_kappa_eq_zero (p := p) (e := 0) (by simp [kappa])]
  rcases lt_or_ge p 2 with hp | hp
  · have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [theta_of_kappa_eq_zero (Nat.log_of_left_le_one (by omega) _),
      div_le_one (by interval_cases p <;> norm_num <;> positivity)]
    interval_cases p <;> norm_num <;> linarith
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨h1, -⟩ := kappa_real hp he
  rcases theta_cases hp he with ⟨-, hθ⟩ | ⟨-, hθ⟩
  · exact hθ.le
  · rw [hθ, div_le_one (by nlinarith)]
    exact h1

/-- Yu's `θ` is positive, by (1.3). -/
theorem theta_pos (he : 0 < e) : 0 < theta p e := by
  rcases lt_or_ge p 2 with hp | hp
  · rw [theta_of_kappa_eq_zero (Nat.log_of_left_le_one (by omega) _)]
    interval_cases p <;> norm_num <;> positivity
  exact (inv_pos.2 (by exact_mod_cast (by omega : 0 < p))).trans (inv_lt_theta hp he)

/-- **Yu's (1.4), first inequality**: `p ^ κ / e ≤ p ^ κ / (e θ)`. -/
theorem pow_kappa_div_le_div_mul_theta :
    (p : ℝ) ^ kappa p e / e ≤ (p : ℝ) ^ kappa p e / (e * theta p e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hθ := theta_pos (p := p) he
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact mul_le_of_le_one_right he'.le theta_le_one

/-- **Yu's (1.4), second inequality**: `p ^ κ / (e θ) ≤ 2 + 1 / (p - 1)`. -/
theorem pow_kappa_div_mul_theta_le :
    (p : ℝ) ^ kappa p e / (e * theta p e) ≤ 2 + 1 / ((p : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rcases p with _ | p
    · norm_num
    · simp only [Nat.cast_zero, zero_mul, div_zero, Nat.cast_add_one, add_sub_cancel_right]
      positivity
  rcases lt_or_ge p 2 with hp | hp
  · -- here `κ = 0` and both sides equal `2 + 1 / (p - 1)`
    have hk : kappa p e = 0 := Nat.log_of_left_le_one (by omega) _
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    rw [theta_of_kappa_eq_zero hk, hk, pow_zero]
    field_simp
    rfl
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨h1, -⟩ := kappa_real hp he
  have hθ := theta_pos (p := p) he
  have hsub : (0 : ℝ) < p - 1 := by linarith
  rw [div_le_iff₀ (by positivity), show 2 + 1 / ((p : ℝ) - 1) = (2 * p - 1) / (p - 1) by
    field_simp; ring]
  rcases theta_cases hp he with ⟨-, hθ1⟩ | ⟨-, hθ1⟩
  · rw [hθ1, mul_one, div_mul_eq_mul_div, le_div_iff₀ hsub]
    linarith
  · have : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hθ1]
    field_simp
    rfl

/-- The case `j = κ` of `TauCeti.Yu.theta_add_inv_lt`: `θ + 1 / (p - 1) < p ^ κ / e`, which is
the upper inequality of (1.1) when `θ < 1` and the condition for `θ = 1` otherwise. -/
private theorem theta_add_inv_lt_pow_kappa (hp : 2 ≤ p) (he : 0 < e) :
    theta p e + ((p : ℝ) - 1)⁻¹ < (p : ℝ) ^ kappa p e * (e : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hsub : (0 : ℝ) < p - 1 := by linarith
  have h2p : (0 : ℝ) < 2 * p - 1 := by linarith
  obtain ⟨-, h2⟩ := kappa_real hp he
  rw [← div_eq_mul_inv]
  rcases theta_cases hp he with ⟨hc, hθ⟩ | ⟨-, hθ⟩
  · rw [hθ, lt_div_iff₀ he', ← sub_pos]
    have : (1 + ((p : ℝ) - 1)⁻¹) * e = p * e / (p - 1) := by field_simp; ring
    rw [this, sub_pos, div_lt_iff₀ hsub]
    exact hc
  · rw [hθ, ← sub_pos]
    have : (p : ℝ) - 1 ≠ 0 := hsub.ne'
    have : (e : ℝ) ≠ 0 := he'.ne'
    have : (p : ℝ) ^ kappa p e / e -
        ((p : ℝ) ^ kappa p e * (p - 1) / ((2 * p - 1) * e) + ((p : ℝ) - 1)⁻¹) =
        ((p : ℝ) ^ kappa p e * p * (p - 1) - (2 * p - 1) * e) / ((2 * p - 1) * e * (p - 1)) := by
      -- `field_simp` normalises `2 * p - 1` away from its `≠ 0` fact, so name it first
      generalize hq : 2 * (p : ℝ) - 1 = q at h2p ⊢
      have : q ≠ 0 := h2p.ne'
      field_simp
      subst hq
      ring
    rw [this]
    exact div_pos (by linarith) (by positivity)

/-- The case `j = κ - 1` of `TauCeti.Yu.theta_add_inv_lt`: `θ + 1 / (p - 1) < p ^ j / e + 1`.
When `θ = 1` this is the condition for `θ = 1`. Otherwise, with `Z = p ^ j (p - 1) / e`, which
lies in `(0, 1]`, it reads `(Z - 1) (p² - 3p + 1) < (p - 1)²`. -/
private theorem theta_add_inv_lt_of_succ_eq (hp : 2 ≤ p) (he : 0 < e) {j : ℕ}
    (hjk : j + 1 = kappa p e) :
    theta p e + ((p : ℝ) - 1)⁻¹ < (p : ℝ) ^ j * (e : ℝ)⁻¹ + 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hsub : (0 : ℝ) < p - 1 := by linarith
  have h2p : (0 : ℝ) < 2 * p - 1 := by linarith
  have hpow : (p : ℝ) ^ kappa p e = (p : ℝ) ^ j * p := by rw [← hjk, pow_succ]
  rcases theta_cases hp he with ⟨hc, hθ⟩ | ⟨hc, hθ⟩
  · rw [hpow] at hc
    have : ((p : ℝ) - 1)⁻¹ < p ^ j * (e : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ he', inv_mul_eq_div, div_lt_iff₀ hsub]
      nlinarith
    rw [hθ]
    linarith
  · rw [hθ, hpow]
    rw [hpow] at hc
    set Z := (p : ℝ) ^ j * (p - 1) / e with hZ
    have hZ1 : Z ≤ 1 := by
      rw [hZ, div_le_one he']
      nlinarith
    have hY : (p : ℝ) ^ j * (e : ℝ)⁻¹ = Z / (p - 1) := by
      rw [hZ]
      field_simp
    have hθZ : (p : ℝ) ^ j * p * (p - 1) / ((2 * p - 1) * e) = Z * p / (2 * p - 1) := by
      rw [hZ]
      field_simp
    rw [hθZ, hY, ← sub_pos]
    have : (p : ℝ) - 1 ≠ 0 := hsub.ne'
    have : Z / ((p : ℝ) - 1) + 1 - (Z * p / (2 * p - 1) + ((p : ℝ) - 1)⁻¹) =
        ((p - 1) ^ 2 - (Z - 1) * (p ^ 2 - 3 * p + 1)) / ((2 * p - 1) * (p - 1)) := by
      generalize hq : 2 * (p : ℝ) - 1 = q at h2p ⊢
      have : q ≠ 0 := h2p.ne'
      field_simp
      subst hq
      ring
    rw [this]
    refine div_pos ?_ (by positivity)
    have hZ0 : 0 < Z := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hZ1) (sub_nonneg.2 hp2)]

/-- The numerical inequality behind Yu's Lemma 1.1: `θ + 1 / (p - 1) < p ^ j / e + (κ - j)` for
every `j ≤ κ`. For `j ≤ κ - 2` it holds because `κ - j ≥ 2` while `θ ≤ 1` and `p ≥ 2`. -/
private theorem theta_add_inv_lt (hp : 2 ≤ p) (he : 0 < e) {j : ℕ} (hj : j ≤ kappa p e) :
    theta p e + ((p : ℝ) - 1)⁻¹ < (p : ℝ) ^ j * (e : ℝ)⁻¹ + ((kappa p e : ℝ) - j) := by
  rcases Nat.lt_or_ge (j + 1) (kappa p e) with hj2 | hj2
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hY : 0 < (p : ℝ) ^ j * (e : ℝ)⁻¹ := by
      have : (0 : ℝ) < e := by exact_mod_cast he
      positivity
    have hinv : ((p : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h := (Nat.cast_le (α := ℝ)).2 (by omega : 2 + j ≤ kappa p e)
    push_cast at h
    linarith [theta_le_one (p := p) (e := e)]
  obtain rfl | hjk : j = kappa p e ∨ j + 1 = kappa p e := by omega
  · simpa using theta_add_inv_lt_pow_kappa hp he
  · have hkj : (kappa p e : ℝ) - j = 1 := by
      rw [sub_eq_iff_eq_add']
      exact_mod_cast hjk.symm
    rw [hkj]
    exact theta_add_inv_lt_of_succ_eq hp he hjk

variable [hpr : Fact p.Prime] {R : Type*} [SeminormedRing R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R]

/-- **Yu's Lemma 1.1.** In an ultrametric seminormed ring with a bounded `ℚ_[p]`-action, if
`‖β - 1‖ ≤ p ^ (-1 / e)` with `e ≥ 1`, then `‖β ^ p ^ κ - 1‖ < p ^ (-(θ + 1 / (p - 1)))`; that
is, `ord_p (β - 1) ≥ 1 / e` implies `ord_p (β ^ p ^ κ - 1) > θ + 1 / (p - 1)`. -/
theorem norm_pow_prime_pow_kappa_sub_one_lt (he : 0 < e) {β : R}
    (hβ : ‖β - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹)) :
    ‖β ^ p ^ kappa p e - 1‖ < (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹)) :=
  norm_pow_prime_pow_sub_one_lt_rpow hβ _ fun _ hj ↦ theta_add_inv_lt hpr.out.two_le he hj

/-- The bound of Yu's Lemma 1.1 lies inside the exponential disc:
`p ^ (-(θ + 1 / (p - 1))) < p ^ (-1 / (p - 1))`. -/
theorem rpow_neg_theta_add_lt_amiceRadius (he : 0 < e) :
    (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹)) < amiceRadius p 0 := by
  rw [amiceRadius_def, pow_zero, mul_one, one_div]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hpr.out.one_lt)
    (neg_lt_neg (lt_add_of_pos_left _ (theta_pos he)))

/-- **Yu's (2.24).** Let `α` commute with `ζ`, let `ζ ^ G = 1`, let `α ζ ^ r'` be a principal unit
of depth `1 / e`, that is `‖α ζ ^ r' - 1‖ ≤ p ^ (-1 / e)`, and let `r ≡ p ^ κ r' (mod G)`. Then
`‖α ^ p ^ κ ζ ^ r - 1‖ < p ^ (-(θ + 1 / (p - 1)))`. -/
theorem norm_pow_prime_pow_kappa_mul_pow_sub_one_lt (he : 0 < e) {α ζ : R} (hcomm : Commute α ζ)
    {G r r' : ℕ} (hζ : ζ ^ G = 1) (hr : r ≡ p ^ kappa p e * r' [MOD G])
    (hαζ : ‖α * ζ ^ r' - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹)) :
    ‖α ^ p ^ kappa p e * ζ ^ r - 1‖ < (p : ℝ) ^ (-(theta p e + ((p : ℝ) - 1)⁻¹)) := by
  have hpow : α ^ p ^ kappa p e * ζ ^ r = (α * ζ ^ r') ^ p ^ kappa p e := by
    rw [(hcomm.pow_right r').mul_pow, ← pow_mul, mul_comm r', pow_eq_pow_of_modEq hr hζ]
  rw [hpow]
  exact norm_pow_prime_pow_kappa_sub_one_lt he hαζ

end TauCeti.Yu
