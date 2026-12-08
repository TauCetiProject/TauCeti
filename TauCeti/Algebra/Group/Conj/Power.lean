/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Group.Conj
public import Mathlib.GroupTheory.Exponent

/-!
# Powers of conjugacy classes and the monoid exponent

The existing power operation on conjugacy classes depends only on the exponent modulo the
monoid exponent. A power coprime to the monoid exponent permutes the conjugacy classes.
-/

public section

namespace ConjClasses

variable {G : Type*} [Monoid G]

/-- Congruent exponents modulo the monoid exponent give the same power of a conjugacy class. -/
theorem pow_eq_pow_of_modEq (c : ConjClasses G) {m n : ℕ}
    (h : m ≡ n [MOD Monoid.exponent G]) : c ^ m = c ^ n := by
  obtain ⟨g, rfl⟩ := exists_rep c
  simp only [mk_pow]
  rw [Monoid.pow_eq_mod_exponent, h, ← Monoid.pow_eq_mod_exponent]

/-- A power coprime to the monoid exponent permutes conjugacy classes. -/
theorem pow_left_bijective {n : ℕ} (h : n.Coprime (Monoid.exponent G)) :
    Function.Bijective (fun c : ConjClasses G => c ^ n) := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := exists_rep a
    obtain ⟨y, rfl⟩ := exists_rep b
    have hd : orderOf (x, y) ∣ Monoid.exponent G :=
      orderOf_dvd_of_pow_eq_one (by simp [Monoid.pow_exponent_eq_one])
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (h.of_dvd_right hd)
    have hx : (x ^ n) ^ m = x := by simpa using congrArg Prod.fst hm
    have hy : (y ^ n) ^ m = y := by simpa using congrArg Prod.snd hm
    apply mk_eq_mk_iff_isConj.mpr
    have hc := (mk_eq_mk_iff_isConj.mp (by simpa only [mk_pow] using hab)).pow m
    simpa only [hx, hy] using hc
  · intro a
    obtain ⟨x, rfl⟩ := exists_rep a
    have hd : orderOf x ∣ Monoid.exponent G :=
      orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (h.of_dvd_right hd)
    refine ⟨ConjClasses.mk (x ^ m), ?_⟩
    simpa only [mk_pow, ← _root_.pow_mul, Nat.mul_comm] using congrArg ConjClasses.mk hm

end ConjClasses
