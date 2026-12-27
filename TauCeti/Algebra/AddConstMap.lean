/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Basic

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
-/

public section

open scoped AddConstMap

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
  ext j
  have hq : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
  have h₀ := Int.emod_nonneg j hq.ne'
  have hlt : (j % q).toNat < q := by
    have := Int.emod_lt_of_pos j hq
    omega
  rw [extendFin_apply, Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg h₀,
    ← AddConstMapClass.map_add_zsmul, smul_eq_mul, Int.emod_add_ediv_mul]

end AddConstMap
