/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Maps commuting with translations, from their values on one period

Let `q ≥ 1` and let `b` be an element of an additive group `G`. A map `f : ℤ → G` with
`f (j + q) = f j + b` for all `j`, that is, an `AddConstMap ℤ G q b`, is determined by its values at
`0, …, q - 1`, and these can be prescribed.

For maps on an ordered ring with a floor function and the period `1`, this is Mathlib's
`AddConstMap.mkFract`.

## Main definitions

* `AddConstMap.extendFin b x`: the map with `f (j + q) = f j + b` and value `x i` at `i < q`.

## Main results

* `AddConstMap.extendFin_natCast`: the values of `extendFin b x` at `0, …, q - 1`.
* `AddConstMap.extendFin_comp_natCast`: every map with `f (j + q) = f j + b` is the extension of its
  values at `0, …, q - 1`.
* `AddConstMap.monotone_extendFin`: the extension of a monotone family with `x i ≤ x 0 + b` is
  monotone.
* `AddConstMapClass.eq_of_eqOn_Ico`: on an archimedean group, a map with `f (x + a) = f x + b` for
  some `a > 0` is determined by its values on any interval `[c, c + a)`.
-/

public section

open scoped AddConstMap

/-- Two maps with `f (x + a) = f x + b`, where `0 < a`, are equal if they agree on an interval
`[c, c + a)`. -/
lemma AddConstMapClass.eq_of_eqOn_Ico {F G H : Type*} [FunLike F G H] [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] [Archimedean G] [AddGroup H] {a : G} {b : H}
    [AddConstMapClass F G H a b] (ha : 0 < a) (c : G) {f g : F}
    (h : Set.EqOn f g (Set.Ico c (c + a))) : f = g := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico ha x c
  simpa only [AddConstMapClass.map_add_zsmul, add_left_inj] using h hk

namespace AddConstMap

variable {G : Type*} [AddGroup G] {q : ℕ} [NeZero q]

/-- The map `f : ℤ → G` with `f (j + q) = f j + b` and prescribed values `x` at `0, …, q - 1`. It
sends `r + k q`, for `0 ≤ r < q`, to `x r + k • b`. -/
def extendFin (b : G) (x : Fin q → G) : ℤ →+c[(q : ℤ), b] G where
  toFun j := x (Fin.ofNat q (j % q).toNat) + (j / q) • b
  map_add_const' j := by
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl,
      Int.ediv_self (Int.natCast_ne_zero.2 (NeZero.ne q)), add_zsmul, one_zsmul, add_assoc]

lemma extendFin_apply (b : G) (x : Fin q → G) (j : ℤ) :
    extendFin b x j = x (Fin.ofNat q (j % q).toNat) + (j / q) • b :=
  (rfl)

/-- On `0, …, q - 1` the map `extendFin b x` takes the values `x`. -/
lemma extendFin_of_lt (b : G) (x : Fin q → G) {r : ℤ} (h₀ : 0 ≤ r) (h₁ : r < q) :
    extendFin b x r = x (Fin.ofNat q r.toNat) := by
  rw [extendFin_apply, Int.emod_eq_of_lt h₀ h₁, Int.ediv_eq_zero_of_lt h₀ h₁, zero_zsmul, add_zero]

/-- The value of `extendFin b x` at `i < q` is `x i`. -/
@[simp]
lemma extendFin_natCast (b : G) (x : Fin q → G) (i : Fin q) : extendFin b x (i : ℕ) = x i := by
  rw [extendFin_of_lt b x (Int.natCast_nonneg _) (by exact_mod_cast i.isLt), Int.toNat_natCast,
    Fin.ofNat_val_eq_self]

/-- A map with `f (j + q) = f j + b` is determined by its values at `0, …, q - 1`. -/
@[simp]
lemma extendFin_comp_natCast {b : G} (f : ℤ →+c[(q : ℤ), b] G) :
    extendFin b (fun i : Fin q ↦ f (i : ℕ)) = f := by
  refine AddConstMapClass.eq_of_eqOn_Ico (Int.natCast_pos.2 (NeZero.pos q)) 0 fun j ⟨h₀, h₁⟩ ↦ ?_
  lift j to ℕ using h₀
  exact extendFin_natCast b _ ⟨j, by omega⟩

/-- The map `extendFin b x` is monotone if `x` is monotone and its values are at most `x 0 + b`. -/
lemma monotone_extendFin {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {b : G} {x : Fin q → G} (hx : Monotone x) (h : ∀ i, x i ≤ x 0 + b) :
    Monotone (extendFin b x) := by
  have hq : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
  -- It suffices to compare values on `[0, q]`, where the last value is `x 0 + b`.
  refine (AddConstMapClass.monotone_iff_Icc hq 0).2 fun j ⟨hj₀, hj₁⟩ k ⟨hk₀, hk₁⟩ hjk ↦ ?_
  rw [zero_add] at hj₁ hk₁
  have hzero : extendFin b x 0 = x 0 := by simpa using extendFin_natCast b x 0
  have hlast : extendFin b x q = x 0 + b := by
    simpa [hzero] using AddConstMapClass.map_add_const (extendFin b x) 0
  rcases hk₁.lt_or_eq with hk | rfl
  · rw [extendFin_of_lt b x hj₀ (hjk.trans_lt hk), extendFin_of_lt b x hk₀ hk]
    apply hx
    rw [Fin.le_def, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rcases hj₁.lt_or_eq with hj | rfl
    · rw [extendFin_of_lt b x hj₀ hj, hlast]
      exact h _
    · exact le_rfl

end AddConstMap
