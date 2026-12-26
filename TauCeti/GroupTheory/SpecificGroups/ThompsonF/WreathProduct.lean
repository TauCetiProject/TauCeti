/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.IntWreathInt
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Halves
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Order.Group.Action.End
import TauCeti.Algebra.Order.Group.End
import TauCeti.Order.Hom.Set

/-!
# The restricted wreath product `ℤ ≀ ℤ` in Thompson's group `F`

The images of the open interval `(1/4, 1/2)` under the powers of `x 0` are pairwise disjoint.
Indeed `x 0` is `t ↦ t / 2` on `[0, 1/2]` and `t ↦ t - 1/4` on `[1/2, 3/4]`, so it maps
`(1/4, 1/2)` onto `(1/8, 1/4)` and `(1/2, 3/4)` onto `(1/4, 1/2)`, and it moves no point to the
right.

Let `b ≠ 1` be an element of `F` whose support lies in `[1/4, 1/2]`. Then the conjugates
`x 0 ^ n * b * (x 0 ^ n)⁻¹`, `n : ℤ`, have pairwise disjoint supports, and since `F` is
torsion-free, `x 0` and `b` generate a copy of the restricted wreath product `ℤ ≀ ℤ`
(`TauCeti.IntWreathInt`), by the ping-pong criterion `TauCeti.IntWreathInt.lift_injective`. An
example of such an element `b` is the copy `leftShift (x 1)` of `x 0` rescaled to `[1/4, 1/2]`.

## Main results

* `TauCeti.ThompsonF.x_zero_zpow_apply_notMem_Ioo`: the nonzero powers of `x 0` map `(1/4, 1/2)`
  off itself.
* `TauCeti.ThompsonF.x_zero_zpow_mul_mul_inv_apply_eq_self_or_apply_eq_self`: for `b` with support
  in `[1/4, 1/2]`, the conjugates of `b` by distinct powers of `x 0` have disjoint supports.
* `TauCeti.ThompsonF.intWreathInt_lift_injective`,
  `TauCeti.ThompsonF.nonempty_intWreathInt_mulEquiv_closure`: for such a `b ≠ 1`,
  `x 0` and `b` generate a copy of `ℤ ≀ ℤ`.
* `TauCeti.ThompsonF.exists_injective_intWreathInt_hom`: `ℤ ≀ ℤ` embeds in `F`.

## References

* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), §16.1, Exercise 6.
-/

public section

open Set

namespace TauCeti.ThompsonF

/-- `x 0` moves no point to the right, in the form of the action of `F` on the real line. -/
private theorem x_zero_smul_le (t : ℝ) : x 0 • t ≤ t := by
  simpa only [Subgroup.smul_def, RelIso.smul_def] using x_apply_le 0 t

/-- The natural powers of `x 0` move no point to the right. -/
private theorem x_zero_pow_smul_le (k : ℕ) (t : ℝ) : x 0 ^ k • t ≤ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul]
    exact (ih _).trans (x_zero_smul_le t)

/-- The inverses of the natural powers of `x 0` move no point to the left. -/
private theorem le_inv_x_zero_pow_smul (k : ℕ) (t : ℝ) : t ≤ (x 0 ^ k)⁻¹ • t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_inv_rev, mul_smul]
    refine le_trans ?_ (ih _)
    simpa using x_zero_smul_le ((x 0)⁻¹ • t)

/-- The ping-pong condition for `x 0`: its nonzero powers map `(1/4, 1/2)` off itself. -/
private theorem x_zero_zpow_smul_notMem_Ioo {n : ℤ} (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) : x 0 ^ n • t ∉ Ioo (1 / 4 : ℝ) (1 / 2) := by
  obtain ⟨ht₁, ht₂⟩ := ht
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · -- `x 0 ^ (j + 1)` maps `t` to at most `x 0 • t = t / 2 < 1/4`.
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by simpa using hn)
    have h₀ : x 0 • t = t / 2 := by
      rw [Subgroup.smul_def, RelIso.smul_def,
        x_apply_eq_add_div_two 0 (by norm_num; constructor <;> linarith)]
      ring
    rw [zpow_natCast, pow_succ, mul_smul, h₀]
    exact fun hmem ↦ by linarith [hmem.1, x_zero_pow_smul_le j (t / 2)]
  · -- `x 0 ^ (-(j + 1))` maps `t` to at least `(x 0)⁻¹ • t = t + 1/4 > 1/2`.
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by simpa using hn)
    have h₁ : x 0 • (t + 1 / 4) = t := by
      rw [Subgroup.smul_def, RelIso.smul_def,
        x_apply_eq_sub 0 (by norm_num; constructor <;> linarith)]
      ring
    have h₀ : (x 0)⁻¹ • t = t + 1 / 4 := inv_smul_eq_iff.2 h₁.symm
    rw [zpow_neg, zpow_natCast, pow_succ', mul_inv_rev, mul_smul, h₀]
    exact fun hmem ↦ by linarith [hmem.2, le_inv_x_zero_pow_smul j (t + 1 / 4)]

/-- The nonzero powers of `x 0` map `(1/4, 1/2)` off itself, so the images of `(1/4, 1/2)` under
the powers of `x 0` are pairwise disjoint. -/
theorem x_zero_zpow_apply_notMem_Ioo {n : ℤ} (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    ((x 0 ^ n : ThompsonF) : ℝ ≃o ℝ) t ∉ Ioo (1 / 4 : ℝ) (1 / 2) := by
  simpa only [Subgroup.smul_def, RelIso.smul_def] using x_zero_zpow_smul_notMem_Ioo hn ht

variable {b : ThompsonF}

/-- An element of `F` with support in `[1/4, 1/2]` is the identity outside `(1/4, 1/2)`. -/
private theorem apply_eq_self_of_notMem_Ioo
    (hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (b : ℝ ≃o ℝ) t = t) {t : ℝ}
    (ht : t ∉ Ioo (1 / 4 : ℝ) (1 / 2)) : (b : ℝ ≃o ℝ) t = t := by
  by_cases h : t ∈ Icc (1 / 4 : ℝ) (1 / 2)
  · rcases eq_or_ne t (1 / 4) with rfl | h₁
    · exact OrderIso.apply_eq_self_of_isLeast hb (isLeast_Icc (by norm_num))
    rcases eq_or_ne t (1 / 2) with rfl | h₂
    · exact OrderIso.apply_eq_self_of_isGreatest hb (isGreatest_Icc (by norm_num))
    exact absurd ⟨lt_of_le_of_ne h.1 h₁.symm, lt_of_le_of_ne h.2 h₂⟩ ht
  · exact hb t h

/-- The action of `F` on the real line, in the form of the ping-pong criterion: `b` is the identity
outside `(1/4, 1/2)`. -/
private theorem smul_eq_self_of_notMem_Ioo
    (hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (b : ℝ ≃o ℝ) t = t) :
    ∀ t ∉ Ioo (1 / 4 : ℝ) (1 / 2), b • t = t := fun _ ht ↦ by
  rw [Subgroup.smul_def, RelIso.smul_def]
  exact apply_eq_self_of_notMem_Ioo hb ht

/-- If `b ∈ F` has support in `[1/4, 1/2]`, then the conjugates of `b` by distinct powers of `x 0`
have disjoint supports. -/
theorem x_zero_zpow_mul_mul_inv_apply_eq_self_or_apply_eq_self
    (hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (b : ℝ ≃o ℝ) t = t) {m n : ℤ} (hmn : m ≠ n) (t : ℝ) :
    ((x 0 ^ m * b * (x 0 ^ m)⁻¹ : ThompsonF) : ℝ ≃o ℝ) t = t ∨
      ((x 0 ^ n * b * (x 0 ^ n)⁻¹ : ThompsonF) : ℝ ≃o ℝ) t = t := by
  simpa only [Subgroup.smul_def, RelIso.smul_def] using
    MulAction.zpow_mul_mul_inv_smul_eq_self_or_zpow_mul_mul_inv_smul_eq_self
      (smul_eq_self_of_notMem_Ioo hb) (fun _ hn _ ↦ x_zero_zpow_smul_notMem_Ioo hn) hmn t

/-- If `b ∈ F` has support in `[1/4, 1/2]`, then `b` commutes with its conjugates by the powers
of `x 0`. -/
theorem commute_x_zero_zpow_mul_mul_inv
    (hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (b : ℝ ≃o ℝ) t = t) (n : ℤ) :
    Commute b (x 0 ^ n * b * (x 0 ^ n)⁻¹) :=
  FaithfulSMul.commute_zpow_mul_mul_inv (smul_eq_self_of_notMem_Ioo hb)
    (fun _ hn _ ↦ x_zero_zpow_smul_notMem_Ioo hn) n

/-- If `b ≠ 1` in `F` has support in `[1/4, 1/2]`, then the homomorphism from `ℤ ≀ ℤ` to `F`
sending the shift to `x 0` and the lamp to `b` is injective. -/
theorem intWreathInt_lift_injective (hb₁ : b ≠ 1)
    (hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (b : ℝ ≃o ℝ) t = t) :
    Function.Injective (IntWreathInt.lift (x 0) b (commute_x_zero_zpow_mul_mul_inv hb)) :=
  IntWreathInt.lift_injective (fun h ↦ hb₁ ((isOfFinOrder_iff_eq_one b).1 h))
    (smul_eq_self_of_notMem_Ioo hb) fun _ hn _ ↦ x_zero_zpow_smul_notMem_Ioo hn

/-- If `b ≠ 1` in `F` has support in `[1/4, 1/2]`, then `x 0` and `b` generate a copy of the
restricted wreath product `ℤ ≀ ℤ`. -/
theorem nonempty_intWreathInt_mulEquiv_closure (hb₁ : b ≠ 1)
    (hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (b : ℝ ≃o ℝ) t = t) :
    Nonempty (IntWreathInt ≃* Subgroup.closure {x 0, b}) :=
  ⟨(MonoidHom.ofInjective (intWreathInt_lift_injective hb₁ hb)).trans
    (MulEquiv.subgroupCongr (IntWreathInt.range_lift _))⟩

/-- The restricted wreath product `ℤ ≀ ℤ` embeds in Thompson's group `F`. -/
theorem exists_injective_intWreathInt_hom :
    ∃ φ : IntWreathInt →* ThompsonF, Function.Injective φ := by
  -- The copy `leftShift (x 1)` of `x 0` rescaled to `[1/4, 1/2]` is a suitable lamp.
  have hb : ∀ t ∉ Icc (1 / 4 : ℝ) (1 / 2), (leftShift (x 1) : ℝ ≃o ℝ) t = t := by
    intro t ht
    rcases lt_or_ge t (1 / 4) with ht' | ht'
    · rw [leftShift_apply, x_apply_of_le 1 (by norm_num; linarith)]
      ring
    · exact leftShift_apply_of_half_le _ (le_of_lt (not_le.1 fun h ↦ ht ⟨ht', h⟩))
  have hb₁ : leftShift (x 1) ≠ 1 := by
    intro h
    have h₁ := x_apply_lt 1 (t := 3 / 4) (by norm_num)
    have h₂ := congr(($h : ℝ ≃o ℝ) (3 / 8))
    rw [leftShift_apply, show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num] at h₂
    simp only [OneMemClass.coe_one, RelIso.coe_one, id_eq] at h₂
    linarith
  exact ⟨_, intWreathInt_lift_injective hb₁ hb⟩

end TauCeti.ThompsonF
