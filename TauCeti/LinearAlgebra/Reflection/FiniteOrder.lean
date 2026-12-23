/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Reflections in one vector whose product has finite order

Let `f` and `g` be linear forms on a module, over a ring without additive torsion, with
`f x = g x = 2`. The product of the reflections `y ↦ y - f y • x` and `y ↦ y - g y • x` is the shear
`y ↦ y + (g y - f y) • x`, so it has finite order only if `f = g`. In particular a finite group of
linear automorphisms contains at most one reflection in a given vector.

Mathlib's `Module.Dual.eq_of_preReflection_mapsTo` draws the same conclusion from a finite spanning
set stable under both reflections. The version here needs no spanning set: it determines the coroots
of a root datum on the whole weight lattice, which its roots need not span.

## Main results

* `Module.Dual.eq_of_isOfFinOrder_reflection_mul_reflection`: two reflections in the same vector
  whose product has finite order are equal.
* `Module.Dual.eq_of_reflection_mem`: a finite group contains at most one reflection in a given
  vector.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace Module.Dual

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {x : M} {f g : Module.Dual R M}

/-- The powers of a product of two reflections in the same vector are shears. -/
theorem reflection_mul_reflection_pow_apply_of_same (hf : f x = 2) (hg : g x = 2) (n : ℕ) (y : M) :
    ((reflection hf * reflection hg) ^ n) y = y + (n : R) • (g y - f y) • x := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    simp only [mul_apply_eq_comp, reflection_apply, map_sub, map_smul, hf, hg,
      smul_eq_mul, Nat.cast_succ]
    module

variable [IsAddTorsionFree R]

/-- **Two reflections in the same vector whose product has finite order are equal.** -/
theorem eq_of_isOfFinOrder_reflection_mul_reflection (hf : f x = 2) (hg : g x = 2)
    (h : IsOfFinOrder (reflection hf * reflection hg)) : f = g := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  ext y
  have hy := reflection_mul_reflection_pow_apply_of_same hf hg n y
  rw [hpow, FunLike.coe_one_eq_id, id_eq, left_eq_add] at hy
  -- Evaluating `f` turns `n • (g y - f y) • x = 0` into `(n * 2) • (g y - f y) = 0`.
  have h2 : (n * 2) • (g y - f y) = 0 := by
    simpa [hf, nsmul_eq_mul, mul_assoc, mul_comm] using congrArg f hy
  exact (sub_eq_zero.mp ((nsmul_eq_zero_iff_right (by positivity)).mp h2)).symm

/-- **A finite group contains at most one reflection in a given vector.** -/
theorem eq_of_reflection_mem (W : Subgroup (M ≃ₗ[R] M)) [Finite W] (hf : f x = 2) (hg : g x = 2)
    (hfW : reflection hf ∈ W) (hgW : reflection hg ∈ W) : f = g :=
  eq_of_isOfFinOrder_reflection_mul_reflection hf hg <|
    W.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_, W.mul_mem hfW hgW⟩ : W))

end Module.Dual
