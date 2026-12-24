/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Successive reductions modulo divisors

For `n ∣ m ∣ d`, reducing a class modulo `d` first modulo `m` and then modulo `n` is reducing it
modulo `n` directly (`ZMod.cast_cast_of_dvd`, the pointwise form of Mathlib's
`ZMod.castHom_comp`). Consequently the classes modulo `d` above the classes modulo `m` lying over
`a : ZMod n` are exactly the classes modulo `d` lying over `a`
(`ZMod.preimage_cast_setOf_cast_eq`). For `m ∣ n`, two classes in `ZMod n` have the same reduction
modulo `m` if and only if `(m : ZMod n)` divides their difference
(`ZMod.cast_eq_cast_iff_natCast_dvd_sub`).
-/

public section

namespace ZMod

/-- A cast between equal moduli preserves the canonical representative. -/
theorem val_eq_val_of_cast_eq {m n : ℕ} (h : m = n) {x : ZMod m} {y : ZMod n}
    (hxy : ZMod.cast x = y) : x.val = y.val := by
  subst n
  rw [ZMod.cast_id] at hxy
  exact congrArg ZMod.val hxy

/-- Reducing modulo `m` and then modulo `n ∣ m` is reducing modulo `n`. -/
theorem cast_cast_of_dvd {n m d : ℕ} (hm : n ∣ m) (hd : m ∣ d) (b : ZMod d) :
    (cast (cast b : ZMod m) : ZMod n) = cast b :=
  DFunLike.congr_fun (castHom_comp hm hd) b

/-- For `n ∣ m ∣ d`, the classes modulo `d` whose reduction modulo `m` lies over `a : ZMod n` are
the classes modulo `d` lying over `a`. -/
theorem preimage_cast_setOf_cast_eq {n m d : ℕ} (hm : n ∣ m) (hd : m ∣ d) (a : ZMod n) :
    (fun b : ZMod d ↦ (cast b : ZMod m)) ⁻¹' {b | (cast b : ZMod n) = a} =
      {b | (cast b : ZMod n) = a} := by
  ext b
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, cast_cast_of_dvd hm hd]

/-- For `m ∣ n`, two elements `a b : ZMod n` have the same reduction modulo `m` if and only if
`(m : ZMod n)` divides `a - b`. -/
theorem cast_eq_cast_iff_natCast_dvd_sub {m n : ℕ} (hmn : m ∣ n) (a b : ZMod n) :
    (a.cast : ZMod m) = b.cast ↔ (m : ZMod n) ∣ a - b := by
  constructor
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (((a - b).cast : ℤ) : ZMod m) = 0 := by
        rw [← ZMod.cast_intCast (dvd_zero m)]
        simpa [ZMod.cast_sub (dvd_zero m)] using sub_eq_zero.mpr h
      simpa using map_dvd (Int.castRingHom (ZMod 0)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0)
    · have : NeZero n := ⟨hn⟩
      have h0 : (((a - b).val : ℕ) : ZMod m) = 0 := by
        rw [← ZMod.cast_eq_val, ZMod.cast_sub hmn, h, sub_self]
      simpa [ZMod.natCast_zmod_val] using
        Nat.cast_dvd_cast (α := ZMod n) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  · rintro ⟨c, hc⟩
    rw [← sub_eq_zero, ← ZMod.cast_sub hmn, hc]
    simp [ZMod.cast_mul hmn, ZMod.cast_natCast hmn]

end ZMod
