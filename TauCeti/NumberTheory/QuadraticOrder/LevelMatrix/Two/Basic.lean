/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix
import TauCeti.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.ZMod.Basic

/-!
# Quadratic multiplication matrices at level two

The unit group of a quadratic algebra modulo `2` has order `1`, `2` or `3`, in the split,
ramified and inert cases respectively (`card_periodMatrixGroup_zmod_two`). These are the orders
of the corresponding multiplication matrix groups, before quotienting by the image of the integral
units. So a product over the group is its value at the identity in the split case
(`finprod_periodMatrixGroup_zmod_two_of_eq_zero_of_ne_zero`). In the ramified case, where `ω² = a`,
the group consists of the identity and the matrix `!![a + 1, a; 1, a + 1]` of `(a + 1) + ω`, so a
product over the group of a function `f` of the bottom row of the matrix is
`f (0, 1) * f (1, a + 1)`
(`finprod_periodMatrixGroup_zmod_two_of_eq_zero`). For the Gaussian and Eisenstein integer
algebras, every residue unit lifts to an actual integral unit
(`units_map_zmod_two_gaussian_surjective`, `units_map_zmod_two_eisenstein_surjective`). Thus their
unit images cannot be replaced by the scalar signs, which both reduce to the identity at level two.

For the reduced global-unit subgroups `unitPeriodMatrixSubgroup a b 2`, see
`TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Two.Quotient`.

## References

* D. H. Shin, *Generation of class fields by Siegel-Ramachandra invariants*, §§2, 4.
-/

public section

namespace QuadraticAlgebra

/-- The order of the quadratic multiplication matrix group over `𝔽₂`: two in the ramified
case, one in the split case, and three in the inert case. -/
theorem card_periodMatrixGroup_zmod_two (a b : ZMod 2) :
    Nat.card (periodMatrixGroup a b) = if b = 0 then 2 else if a = 0 then 1 else 3 := by
  rw [card_periodMatrixGroup_eq_card_norm_units, Nat.card_eq_fintype_card]
  fin_cases a <;> fin_cases b <;> decide

/-- Every unit modulo `2` in the Gaussian integer algebra lifts to an integral unit. -/
theorem units_map_zmod_two_gaussian_surjective :
    Function.Surjective (Units.map
      (mapRingHom (Int.castRingHom (ZMod 2)) (-1) 0).toMonoidHom) := by
  intro u
  have hu := (isUnit_iff_norm_isUnit.mp u.isUnit)
  have key : ∀ t s : ZMod 2, IsUnit (t ^ 2 + s ^ 2) →
      (t = 1 ∧ s = 0) ∨ (t = 0 ∧ s = 1) := by decide
  have hn : IsUnit (u.val.re ^ 2 + u.val.im ^ 2) := by
    simpa [norm_def, sq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hu
  rcases key _ _ hn with h | h
  · refine ⟨1, Units.ext ?_⟩
    ext <;> simp [h.1, h.2]
  · refine ⟨omegaUnit 0, Units.ext ?_⟩
    ext <;> simp [mapRingHom, h.1, h.2]

/-- Every unit modulo `2` in the Eisenstein integer algebra lifts to an integral unit. The
three residues are represented by `1`, `ω`, and `ω² = ω - 1`. -/
theorem units_map_zmod_two_eisenstein_surjective :
    Function.Surjective (Units.map
      (mapRingHom (Int.castRingHom (ZMod 2)) (-1) 1).toMonoidHom) := by
  intro u
  have hu := (isUnit_iff_norm_isUnit.mp u.isUnit)
  have key : ∀ t s : ZMod 2, IsUnit (t ^ 2 + t * s + s ^ 2) →
      (t = 1 ∧ s = 0) ∨ (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 1) := by decide
  have hn : IsUnit (u.val.re ^ 2 + u.val.re * u.val.im + u.val.im ^ 2) := by
    simpa [norm_def, sq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using hu
  rcases key _ _ hn with h | h | h
  · refine ⟨1, Units.ext ?_⟩
    ext <;> simp [h.1, h.2]
  · refine ⟨omegaUnit 1, Units.ext ?_⟩
    ext <;> simp [mapRingHom, h.1, h.2]
  · refine ⟨omegaUnit 1 ^ 2, Units.ext ?_⟩
    ext <;> simp [mapRingHom, pow_two, ZMod.neg_eq_self_mod_two, h.1, h.2]

/-- **The split case modulo `2`.** If `ω² = ω` modulo `2`, the multiplication-matrix group is
trivial, so a product over it is its value at the identity. -/
theorem finprod_periodMatrixGroup_zmod_two_of_eq_zero_of_ne_zero {α : Type*} [CommMonoid α]
    {a b : ZMod 2} (ha : a = 0) (hb : b ≠ 0) (f : periodMatrixGroup a b → α) :
    ∏ᶠ M, f M = f 1 := by
  have hcard : Nat.card (periodMatrixGroup a b) = 1 := by
    rw [card_periodMatrixGroup_zmod_two]
    simp [ha, hb]
  have : Subsingleton (periodMatrixGroup a b) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact finprod_eq_single f 1 fun M hM ↦ (hM (Subsingleton.elim M 1)).elim

/-- **The ramified case modulo `2`.** If `ω² = a` modulo `2`, the multiplication-matrix group is
`{1, M₀}` with `M₀ = !![a + 1, a; 1, a + 1]` the matrix of `(a + 1) + ω`. So a product over the
group of a function of the bottom rows, `(0, 1)` and `(1, a + 1)`, has two factors. -/
theorem finprod_periodMatrixGroup_zmod_two_of_eq_zero {α : Type*} [CommMonoid α] {a b : ZMod 2}
    (hb : b = 0) (f : (Fin 2 → ZMod 2) → α) :
    ∏ᶠ M : periodMatrixGroup a b,
        f (((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1) =
      f ![0, 1] * f ![1, a + 1] := by
  subst hb
  let M₀ : GL (Fin 2) (ZMod 2) := Matrix.GeneralLinearGroup.mk'' !![a + 1, a; 1, a + 1] (by
    rw [Matrix.det_fin_two_of, show (a + 1) * (a + 1) - a * 1 = 1 by fin_cases a <;> rfl]
    exact isUnit_one)
  have hM₀ : M₀ ∈ periodMatrixGroup a 0 := by
    rw [mem_periodMatrixGroup_iff]
    simp [M₀]
  have hne : (1 : periodMatrixGroup a 0) ≠ ⟨M₀, hM₀⟩ := fun h ↦ by
    have := congrArg (fun M : periodMatrixGroup a 0 ↦
      ((M : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0) h
    simp [M₀] at this
  -- A group of order two consists of `1` and any other element.
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : periodMatrixGroup a 0)).mp (by
    rw [card_periodMatrixGroup_zmod_two]; simp)
  have huniv : (Set.univ : Set (periodMatrixGroup a 0)) = {1, ⟨M₀, hM₀⟩} := by
    refine Set.eq_univ_of_forall (fun M ↦ ?_) |>.symm
    by_cases h1 : M = 1
    · exact Or.inl h1
    · exact Or.inr ((hy M h1).trans (hy _ hne.symm).symm)
  rw [← finprod_mem_univ, huniv, finprod_mem_pair hne]
  congr 2
  funext j
  fin_cases j <;> simp

end QuadraticAlgebra
