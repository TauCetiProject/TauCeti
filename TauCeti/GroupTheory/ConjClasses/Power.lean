/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Exponent

/-!+# Power maps on conjugacy classes

Taking a natural power descends to conjugacy classes of a monoid. These maps compose,
depend only on the exponent modulo the monoid exponent, and commute with monoid homomorphisms.
-/

@[expose] public section

namespace ConjClasses

variable {G H : Type*} [Monoid G] [Monoid H]

/-- Taking a natural power on conjugacy classes. -/
def powMap (n : ℕ) : ConjClasses G → ConjClasses G :=
  Quotient.map (· ^ n) (fun _ _ h => h.pow n)

@[simp]
theorem powMap_mk (n : ℕ) (g : G) : powMap n (mk g) = mk (g ^ n) := rfl

@[simp]
theorem powMap_one : powMap 1 = (id : ConjClasses G → ConjClasses G) := by
  funext c
  obtain ⟨g, rfl⟩ := exists_rep c
  simp

/-- Successive power maps multiply their exponents. -/
theorem powMap_comp (m n : ℕ) :
    (powMap n : ConjClasses G → ConjClasses G) ∘ powMap m = powMap (m * n) := by
  funext c
  obtain ⟨g, rfl⟩ := exists_rep c
  simp [Function.comp_def, pow_mul]

/-- Congruent exponents modulo the monoid exponent induce the same power map. -/
theorem powMap_eq_of_modEq {m n : ℕ} (h : m ≡ n [MOD Monoid.exponent G]) :
    (powMap m : ConjClasses G → ConjClasses G) = powMap n := by
  funext c
  obtain ⟨g, rfl⟩ := exists_rep c
  simp only [powMap_mk]
  rw [Monoid.pow_eq_mod_exponent, h, ← Monoid.pow_eq_mod_exponent]

/-- A power coprime to the monoid exponent permutes conjugacy classes. -/
theorem powMap_bijective {n : ℕ} (h : n.Coprime (Monoid.exponent G)) :
    Function.Bijective (powMap n : ConjClasses G → ConjClasses G) := by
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
    have hc := (mk_eq_mk_iff_isConj.mp hab).pow m
    simpa only [hx, hy] using hc
  · intro a
    obtain ⟨x, rfl⟩ := exists_rep a
    have hd : orderOf x ∣ Monoid.exponent G :=
      orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (h.of_dvd_right hd)
    refine ⟨mk (x ^ m), ?_⟩
    simpa only [powMap_mk, ← pow_mul, Nat.mul_comm] using congrArg mk hm

/-- Power maps commute with maps induced by monoid homomorphisms. -/
theorem powMap_map (f : G →* H) (n : ℕ) (c : ConjClasses G) :
    powMap n (map f c) = map f (powMap n c) := by
  obtain ⟨g, rfl⟩ := exists_rep c
  change mk (f g ^ n) = mk (f (g ^ n))
  rw [map_pow]

end ConjClasses
