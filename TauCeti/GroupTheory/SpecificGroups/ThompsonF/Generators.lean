/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Basic
import Mathlib.GroupTheory.Perm.Support.Disjoint
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The generators of Thompson's group `F`

We define the standard generators `TauCeti.ThompsonF.x n` of Thompson's group `F` and prove the
relations between them.

The generator `x 0` is the map that is `t ↦ t / 2` on `[0, 1/2]`, `t ↦ t - 1/4` on `[1/2, 3/4]`
and `t ↦ 2 t - 1` on `[3/4, 1]`. For `n ≥ 1`, `x n` is the identity on `[0, 1 - 2⁻ⁿ]` and the copy
of `x 0` rescaled to `[1 - 2⁻ⁿ, 1]`. We build these rescaled copies with the *shift*
`TauCeti.ThompsonF.shift : F →* F`, which sends `f` to the map that is the identity on `[0, 1/2]`
and the copy of `f` rescaled to `[1/2, 1]`; then `x (n + 1) = shift (x n)`.

With the convention `(f * g) t = f (g t)`, the generators satisfy the relations
`(x k)⁻¹ * x n * x k = x (n + 1)` for `k < n` of Cannon, Floyd and Parry. Both these relations and
`x (n + 1) = (x 0)⁻¹ ^ n * x 1 * x 0 ^ n` come from the identity
`(x 0)⁻¹ * shift f * x 0 = shift (shift f)`, since `shift` is an injective homomorphism.

## Main definitions

* `TauCeti.ThompsonF.shift`: the endomorphism of `F` rescaling an element to `[1/2, 1]`.
* `TauCeti.ThompsonF.x`: the generators `x 0, x 1, x 2, …` of `F`.

## Main results

* `TauCeti.ThompsonF.shift_apply`, `TauCeti.ThompsonF.shift_injective`: the values of the shift,
  and its injectivity.
* `TauCeti.ThompsonF.x_apply_of_le`, `TauCeti.ThompsonF.x_apply_eq_add_div_two`,
  `TauCeti.ThompsonF.x_apply_eq_sub`, `TauCeti.ThompsonF.x_apply_eq_two_mul_sub_one`: the values
  of `x n` on the four intervals `[0, 1 - 2⁻ⁿ]`, `[1 - 2⁻ⁿ, 1 - 2⁻ⁿ⁻¹]`, `[1 - 2⁻ⁿ⁻¹, 1 - 2⁻ⁿ⁻²]`
  and `[1 - 2⁻ⁿ⁻², 1]`.
* `TauCeti.ThompsonF.x_apply_lt`, `TauCeti.ThompsonF.x_apply_le`: `x n` moves every point of
  `(1 - 2⁻ⁿ, 1)` to the left, and no point to the right.
* `TauCeti.ThompsonF.inv_x_zero_mul_shift_mul_x_zero`: `(x 0)⁻¹ * shift f * x 0 = shift (shift f)`.
* `TauCeti.ThompsonF.x_succ_eq`: `x (n + 1) = (x 0)⁻¹ ^ n * x 1 * x 0 ^ n`.
* `TauCeti.ThompsonF.inv_x_mul_x_mul_x`: `(x k)⁻¹ * x n * x k = x (n + 1)` for `k < n`.
* `TauCeti.ThompsonF.commute_of_forall_apply_eq_or`: elements of `F` with disjoint supports
  commute.
* `TauCeti.ThompsonF.x_zero_mul_inv_x_one_apply`,
  `TauCeti.ThompsonF.commute_x_zero_mul_inv_x_one`: `x 0 * (x 1)⁻¹` is the identity on
  `[3/4, 1]`, so it commutes with `x n` for `n ≥ 2`.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), Exercises 3, 17
  and 36.
-/

public section

noncomputable section

open Set

namespace TauCeti

namespace ThompsonF

/-! ### The shift -/

/-- The map `t ↦ (f (2 t - 1) + 1) / 2` is dyadic piecewise linear: it is the identity on
`[0, 1/2]`, and on `[1/2, 1]` its subdivision points are the images of those of `f` under
`t ↦ (t + 1) / 2`, with the same slopes. -/
private theorem isDyadicPL_shift (f : ThompsonF) :
    IsDyadicPL fun t ↦ ((f : ℝ ≃o ℝ) (2 * t - 1) + 1) / 2 := by
  obtain ⟨n, p, k, hp⟩ := isDyadicPL_iff.1 (isDyadicPL f)
  refine isDyadicPL_iff.2
    ⟨n + 1, Fin.cons 0 fun i ↦ (p i + 1) / 2, Fin.cons 0 k, ?_, rfl, ?_, ?_, ?_⟩
  · refine Fin.strictMono_cons.2 ⟨fun j ↦ by linarith [(hp.mem_Icc j).1], fun i j hij ↦ ?_⟩
    have := hp.strictMono hij
    dsimp only
    linarith
  · rw [← Fin.succ_last, Fin.cons_succ, hp.last_eq]
    norm_num
  · refine Fin.cases Real.isDyadic_zero fun i ↦ ?_
    rw [Fin.cons_succ]
    simpa using ((hp.isDyadic i).add Real.isDyadic_one).div_two_pow 1
  · refine Fin.cases (fun t ht ↦ ?_) fun i t ht ↦ ?_
    · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hp.head_eq, mem_Icc] at ht ⊢
      rw [apply_of_nonpos f (by linarith), apply_of_nonpos f (by linarith)]
      ring
    · simp only [← Fin.succ_castSucc, Fin.cons_succ, mem_Icc] at ht ⊢
      have h2 : 2 * ((p i.castSucc + 1) / 2) - 1 = p i.castSucc := by ring
      rw [h2, hp.apply_eq i (2 * t - 1) ⟨by linarith, by linarith⟩]
      ring

/-- The element of `F` underlying `shift f`. -/
private def shiftFun (f : ThompsonF) : ThompsonF :=
  ofIsDyadicPL _ (isDyadicPL_shift f) (by norm_num [apply_of_nonpos f]) (by norm_num)

private theorem shiftFun_apply (f : ThompsonF) (t : ℝ) :
    (shiftFun f : ℝ ≃o ℝ) t = ((f : ℝ ≃o ℝ) (2 * t - 1) + 1) / 2 := by
  rw [shiftFun]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact ofIsDyadicPL_apply_of_mem _ _ _ ht
  · rw [ofIsDyadicPL_apply_of_notMem _ _ _ ht]
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [apply_of_nonpos f (by linarith)]
      ring
    · rw [apply_of_one_le f (by linarith)]
      ring

/-- The *shift* of Thompson's group `F`: `shift f` is the identity on `[0, 1/2]` and the copy of
`f` rescaled to `[1/2, 1]`, that is `t ↦ (f (2 t - 1) + 1) / 2`. -/
def shift : ThompsonF →* ThompsonF :=
  MonoidHom.mk' shiftFun fun f g ↦ by
    ext t
    simp only [Subgroup.coe_mul, RelIso.mul_apply, shiftFun_apply]
    rw [show 2 * (((g : ℝ ≃o ℝ) (2 * t - 1) + 1) / 2) - 1 = (g : ℝ ≃o ℝ) (2 * t - 1) by ring]

/-- The value of `shift f` at `t` is `(f (2 t - 1) + 1) / 2`. -/
@[simp]
theorem shift_apply (f : ThompsonF) (t : ℝ) :
    (shift f : ℝ ≃o ℝ) t = ((f : ℝ ≃o ℝ) (2 * t - 1) + 1) / 2 :=
  shiftFun_apply f t

/-- `shift f` is the identity on `(-∞, 1/2]`. -/
theorem shift_apply_of_le_half (f : ThompsonF) {t : ℝ} (ht : t ≤ 1 / 2) :
    (shift f : ℝ ≃o ℝ) t = t := by
  rw [shift_apply, apply_of_nonpos f (by linarith)]
  ring

/-- The shift is injective: `f` is recovered from the values of `shift f` on `[1/2, 1]`. -/
theorem shift_injective : Function.Injective shift := by
  intro f g h
  ext t -
  have := congrArg (fun φ : ThompsonF ↦ (φ : ℝ ≃o ℝ) ((t + 1) / 2)) h
  have h2 : 2 * ((t + 1) / 2) - 1 = t := by ring
  simp only [shift_apply, h2] at this
  linarith

/-! ### The generators -/

/-- The map underlying `x 0`: it is `t / 2` on `[0, 1/2]`, `t - 1/4` on `[1/2, 3/4]` and
`2 t - 1` on `[3/4, 1]`. -/
private def xZeroFun (t : ℝ) : ℝ :=
  max (t / 2) (max (t - 1 / 4) (2 * t - 1))

private theorem xZeroFun_of_le {t : ℝ} (ht : t ≤ 1 / 2) : xZeroFun t = t / 2 :=
  max_eq_left (max_le (by linarith) (by linarith))

private theorem xZeroFun_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    xZeroFun t = t - 1 / 4 := by
  rw [xZeroFun, max_eq_left (b := 2 * t - 1) (by linarith [ht.2])]
  exact max_eq_right (by linarith [ht.1])

private theorem xZeroFun_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : xZeroFun t = 2 * t - 1 := by
  rw [xZeroFun, max_eq_right (a := t - 1 / 4) (by linarith)]
  exact max_eq_right (by linarith)

private theorem isDyadicPLWith_xZeroFun :
    IsDyadicPLWith xZeroFun ![0, 1 / 2, 3 / 4, 1] ![-1, 0, 1] where
  strictMono := Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> norm_num
  head_eq := by simp
  last_eq := by simp
  isDyadic i := by
    fin_cases i
    · exact Real.isDyadic_zero
    · exact Real.isDyadic_iff.2 ⟨1, 1, by norm_num⟩
    · exact Real.isDyadic_iff.2 ⟨3, 2, by norm_num⟩
    · exact Real.isDyadic_one
  apply_eq i t ht := by
    fin_cases i <;> simp only [mem_Icc] at ht <;> norm_num at ht ⊢
    · rw [xZeroFun_of_le ht.2, xZeroFun_of_le (by norm_num)]
      ring
    · rw [xZeroFun_of_mem_Icc ht, xZeroFun_of_mem_Icc (by norm_num)]
      ring
    · rw [xZeroFun_of_ge ht.1, xZeroFun_of_ge (by norm_num)]
      ring

/-- The generators `x 0, x 1, x 2, …` of Thompson's group `F`. The element `x 0` is `t ↦ t / 2`
on `[0, 1/2]`, `t ↦ t - 1/4` on `[1/2, 3/4]` and `t ↦ 2 t - 1` on `[3/4, 1]`, and
`x (n + 1) = shift (x n)`, so that `x n` is the identity on `[0, 1 - 2⁻ⁿ]` and the copy of `x 0`
rescaled to `[1 - 2⁻ⁿ, 1]`. -/
def x : ℕ → ThompsonF
  | 0 => ofIsDyadicPL xZeroFun isDyadicPLWith_xZeroFun.isDyadicPL (by norm_num [xZeroFun])
      (by norm_num [xZeroFun])
  | n + 1 => shift (x n)

/-- The shift of `x n` is `x (n + 1)`. -/
@[simp]
theorem shift_x (n : ℕ) : shift (x n) = x (n + 1) := by
  rw [x]

private theorem x_zero_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (x 0 : ℝ ≃o ℝ) t = xZeroFun t := by
  rw [x]
  exact ofIsDyadicPL_apply_of_mem _ _ _ ht

private theorem x_succ_apply (n : ℕ) (t : ℝ) :
    (x (n + 1) : ℝ ≃o ℝ) t = ((x n : ℝ ≃o ℝ) (2 * t - 1) + 1) / 2 := by
  rw [← shift_x, shift_apply]

private theorem two_pow_succ_inv (n : ℕ) : ((2 : ℝ) ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ / 2 := by
  rw [pow_succ, mul_inv, div_eq_mul_inv]

/-- `x n` is the identity on `(-∞, 1 - 2⁻ⁿ]`. -/
theorem x_apply_of_le (n : ℕ) {t : ℝ} (ht : t ≤ 1 - (2 ^ n)⁻¹) : (x n : ℝ ≃o ℝ) t = t := by
  induction n generalizing t with
  | zero => exact apply_of_nonpos _ (by simpa using ht)
  | succ n ih =>
    rw [two_pow_succ_inv] at ht
    rw [x_succ_apply, ih (by linarith)]
    ring

/-- `x n` is `t ↦ (t + 1 - 2⁻ⁿ) / 2` on `[1 - 2⁻ⁿ, 1 - 2⁻ⁿ⁻¹]`. -/
theorem x_apply_eq_add_div_two (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (1 - (2 ^ n)⁻¹ : ℝ) (1 - (2 ^ (n + 1))⁻¹)) :
    (x n : ℝ ≃o ℝ) t = (t + 1 - (2 ^ n)⁻¹) / 2 := by
  induction n generalizing t with
  | zero =>
    norm_num at ht ⊢
    rw [x_zero_apply ⟨ht.1, by linarith [ht.2]⟩, xZeroFun_of_le ht.2]
  | succ n ih =>
    simp only [two_pow_succ_inv, mem_Icc] at ht ih ⊢
    rw [x_succ_apply, ih ⟨by linarith, by linarith⟩]
    ring

/-- `x n` is `t ↦ t - 2⁻ⁿ⁻²` on `[1 - 2⁻ⁿ⁻¹, 1 - 2⁻ⁿ⁻²]`. -/
theorem x_apply_eq_sub (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (1 - (2 ^ (n + 1))⁻¹ : ℝ) (1 - (2 ^ (n + 2))⁻¹)) :
    (x n : ℝ ≃o ℝ) t = t - (2 ^ (n + 2))⁻¹ := by
  induction n generalizing t with
  | zero =>
    norm_num at ht ⊢
    rw [x_zero_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩, xZeroFun_of_mem_Icc ht]
  | succ n ih =>
    simp only [two_pow_succ_inv, mem_Icc] at ht ih ⊢
    rw [x_succ_apply, ih ⟨by linarith, by linarith⟩]
    ring

/-- `x n` is `t ↦ 2 t - 1` on `[1 - 2⁻ⁿ⁻², 1]`. -/
theorem x_apply_eq_two_mul_sub_one (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (1 - (2 ^ (n + 2))⁻¹ : ℝ) 1) :
    (x n : ℝ ≃o ℝ) t = 2 * t - 1 := by
  induction n generalizing t with
  | zero =>
    norm_num at ht ⊢
    rw [x_zero_apply ⟨by linarith [ht.1], ht.2⟩, xZeroFun_of_ge ht.1]
  | succ n ih =>
    simp only [two_pow_succ_inv, mem_Icc] at ht ih ⊢
    rw [x_succ_apply, ih ⟨by linarith, by linarith⟩]
    ring

/-- `x n` moves every point of `(1 - 2⁻ⁿ, 1)` to the left. -/
theorem x_apply_lt (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (1 - (2 ^ n)⁻¹ : ℝ) 1) :
    (x n : ℝ ≃o ℝ) t < t := by
  induction n generalizing t with
  | zero =>
    norm_num at ht
    rw [x_zero_apply ⟨ht.1.le, ht.2.le⟩, xZeroFun]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
  | succ n ih =>
    simp only [two_pow_succ_inv, mem_Ioo] at ht ih
    rw [x_succ_apply]
    linarith [ih (t := 2 * t - 1) ⟨by linarith, by linarith⟩]

/-- `x n` moves no point to the right. -/
theorem x_apply_le (n : ℕ) (t : ℝ) : (x n : ℝ ≃o ℝ) t ≤ t := by
  rcases le_or_gt t (1 - (2 ^ n)⁻¹) with ht | ht
  · exact (x_apply_of_le n ht).le
  rcases lt_or_ge t 1 with ht' | ht'
  · exact (x_apply_lt n ⟨ht, ht'⟩).le
  · exact (apply_of_one_le _ ht').le

/-! ### Relations -/

/-- Conjugating the shift of `f` by `x 0` shifts it once more. -/
theorem inv_x_zero_mul_shift_mul_x_zero (f : ThompsonF) :
    (x 0)⁻¹ * shift f * x 0 = shift (shift f) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  ext t ht
  simp only [Subgroup.coe_mul, RelIso.mul_apply]
  rcases le_total t (3 / 4) with h | h
  · -- Both sides are `x 0 t`: `x 0 t ≤ 1/2` and `shift (shift f)` is the identity on `[0, 3/4]`.
    have hx : (x 0 : ℝ ≃o ℝ) t ≤ 1 / 2 := by
      have := (x 0 : ℝ ≃o ℝ).monotone h
      rw [x_apply_eq_sub 0 (t := 3 / 4) (by norm_num)] at this
      norm_num at this
      linarith
    rw [shift_apply_of_le_half f hx, shift_apply (shift f), shift_apply_of_le_half f (by linarith),
      show (2 * t - 1 + 1) / 2 = t by ring]
  · -- Both sides are `shift f (2 t - 1)`, a point of `[1/2, 1]` on which `x 0` inverts
    -- `t ↦ 2 t - 1`.
    rw [x_apply_eq_two_mul_sub_one 0 (by norm_num; exact ⟨h, ht.2⟩), shift_apply (shift f)]
    set u := (shift f : ℝ ≃o ℝ) (2 * t - 1)
    have hu₀ : 1 / 2 ≤ u := by
      have := (shift f : ℝ ≃o ℝ).monotone (show (1 / 2 : ℝ) ≤ 2 * t - 1 by linarith)
      rwa [shift_apply_of_le_half f le_rfl] at this
    have hu₁ : u ≤ 1 := (apply_le_one_iff _).2 (by linarith [ht.2])
    rw [x_apply_eq_two_mul_sub_one 0 (by norm_num; constructor <;> linarith)]
    ring

/-- `x (n + 2) = (x 0)⁻¹ * x (n + 1) * x 0`. -/
private theorem x_add_two (n : ℕ) : x (n + 2) = (x 0)⁻¹ * x (n + 1) * x 0 := by
  rw [← shift_x (n + 1), ← shift_x n, inv_x_zero_mul_shift_mul_x_zero]

/-- The generators `x (n + 1)` are the conjugates `(x 0)⁻¹ ^ n * x 1 * x 0 ^ n` of `x 1`. -/
theorem x_succ_eq (n : ℕ) : x (n + 1) = (x 0)⁻¹ ^ n * x 1 * x 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [x_add_two, ih, pow_succ', pow_succ]; group

/-- The relations `(x k)⁻¹ * x n * x k = x (n + 1)` for `k < n`. -/
theorem inv_x_mul_x_mul_x {k n : ℕ} (hkn : k < n) : (x k)⁻¹ * x n * x k = x (n + 1) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
    rw [x_add_two]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
    rw [show k + 1 + m + 1 = (k + m + 1) + 1 by omega, ← shift_x k, ← shift_x (k + m + 1),
      ← map_inv, ← map_mul, ← map_mul, ih (by omega), shift_x]

/-- Elements of `F` with disjoint supports commute. -/
theorem commute_of_forall_apply_eq_or {f g : ThompsonF}
    (h : ∀ t, (f : ℝ ≃o ℝ) t = t ∨ (g : ℝ ≃o ℝ) t = t) : Commute f g := by
  have hc := Equiv.Perm.Disjoint.commute (f := (f : ℝ ≃o ℝ).toEquiv)
    (g := (g : ℝ ≃o ℝ).toEquiv) fun t ↦ by simpa using h t
  ext t
  simpa [Equiv.Perm.mul_apply] using congr($hc t)

/-- `x 0 * (x 1)⁻¹` is the identity on `[3/4, ∞)`. -/
theorem x_zero_mul_inv_x_one_apply {t : ℝ} (ht : 3 / 4 ≤ t) :
    ((x 0 * (x 1)⁻¹ : ThompsonF) : ℝ ≃o ℝ) t = t := by
  rcases le_or_gt t 1 with h | h
  · have h₁ : (x 1 : ℝ ≃o ℝ) ((t + 1) / 2) = t := by
      rw [x_apply_eq_two_mul_sub_one 1 (by norm_num; constructor <;> linarith)]
      ring
    rw [Subgroup.coe_mul, RelIso.mul_apply, Subgroup.coe_inv, ← h₁, RelIso.inv_apply_self, h₁,
      x_apply_eq_two_mul_sub_one 0 (by norm_num; constructor <;> linarith)]
    ring
  · exact apply_of_one_le _ h.le

/-- `x 0 * (x 1)⁻¹` commutes with `x n` for `n ≥ 2`, as their supports are disjoint. -/
theorem commute_x_zero_mul_inv_x_one {n : ℕ} (hn : 2 ≤ n) :
    Commute (x 0 * (x 1)⁻¹) (x n) := by
  refine commute_of_forall_apply_eq_or fun t ↦ ?_
  rcases le_or_gt (3 / 4) t with ht | ht
  · exact .inl (x_zero_mul_inv_x_one_apply ht)
  · refine .inr (x_apply_of_le n ?_)
    have : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    have : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num at this ⊢
      linarith
    linarith

end ThompsonF

end TauCeti
