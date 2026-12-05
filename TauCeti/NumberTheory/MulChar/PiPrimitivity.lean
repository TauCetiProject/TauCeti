/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Ring.Pi

/-!
# Primitivity of multiplicative characters on product rings

The determinant Gauss sum uses a multiplicative character that is nontrivial on the units
congruent to one modulo each nonzero principal ideal. This condition can be checked one
factor at a time. On a product of fields it is exactly nontriviality of every factor
character. Stating the criterion along a ring equivalence lets it apply directly to a
squarefree residue ring through the Chinese remainder theorem.

This is the multiplicative primitivity condition used in `New.Exchange.SquareLaw`'s Fourier
identity in `New/Determinant/Chain/SquareLaw.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace MulChar

/-- The nontriviality test on `1 + (a)` for every nonzero `a` can be made in each coordinate
of a product decomposition of the source ring. No finiteness of the product is needed. -/
theorem forall_exists_isUnit_one_add_mul_iff_of_ringEquiv_pi
    {R S ι : Type*} [CommSemiring R] [CommMonoidWithZero S] [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] (χ : MulChar R S) (e : R ≃+* ∀ i, A i) :
    (∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ χ (1 + c * a) ≠ 1) ↔
      ∀ (i : ι) (a : A i), a ≠ 0 → ∃ c : A i, IsUnit (1 + c * a) ∧
        χ (e.symm (Pi.mulSingle i (1 + c * a))) ≠ 1 := by
  have shift (i : ι) (x : A i) : 1 + Pi.single i x = Pi.mulSingle i (1 + x) := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
  constructor
  · intro h i a ha
    have hne : e.symm (Pi.single i a) ≠ 0 := by
      intro hzero
      have := congrArg (fun x : R ↦ e x i) hzero
      exact ha (by simpa using this)
    obtain ⟨c, hc, hχ⟩ := h _ hne
    have he : e (1 + c * e.symm (Pi.single i a)) = Pi.mulSingle i (1 + e c i * a) := by
      rw [map_add, map_one, map_mul, RingEquiv.apply_symm_apply, ← Pi.single_mul_right, shift]
    refine ⟨e c i, ?_, ?_⟩
    · have hunit := hc.map e
      rw [he] at hunit
      simpa using hunit.apply i
    · rwa [← he, RingEquiv.symm_apply_apply]
  · intro h a ha
    obtain ⟨i, hi⟩ : ∃ i, e a i ≠ 0 := by
      by_contra! hzero
      apply ha
      apply e.injective
      rw [map_zero]
      exact funext hzero
    obtain ⟨c, hc, hχ⟩ := h i (e a i) hi
    have he : e (1 + e.symm (Pi.single i c) * a) = Pi.mulSingle i (1 + c * e a i) := by
      rw [map_add, map_one, map_mul, RingEquiv.apply_symm_apply, ← Pi.single_mul_left, shift]
    refine ⟨e.symm (Pi.single i c), (MulEquiv.isUnit_map e).mp ?_, ?_⟩
    · rw [he]
      exact hc.map (MonoidHom.mulSingle A i)
    · rwa [← he, RingEquiv.symm_apply_apply] at hχ

/-- For a ring that decomposes as a product of fields, the primitivity hypothesis for a
determinant Gauss sum is equivalent to nontriviality on the units in each factor separately.
The unit tuples used on the right have all other entries equal to one. -/
theorem forall_exists_isUnit_one_add_mul_iff_of_ringEquiv_pi_field
    {R S ι : Type*} [CommSemiring R] [CommMonoidWithZero S] [DecidableEq ι]
    {F : ι → Type*} [∀ i, Field (F i)] (χ : MulChar R S) (e : R ≃+* ∀ i, F i) :
    (∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ χ (1 + c * a) ≠ 1) ↔
      ∀ i, ∃ u : (F i)ˣ, χ (e.symm (Pi.mulSingle i (u : F i))) ≠ 1 := by
  rw [χ.forall_exists_isUnit_one_add_mul_iff_of_ringEquiv_pi e]
  constructor
  · intro h i
    obtain ⟨c, hc, hχ⟩ := h i 1 one_ne_zero
    exact ⟨hc.unit, by simpa only [IsUnit.unit_spec] using hχ⟩
  · intro h i a ha
    obtain ⟨u, hχ⟩ := h i
    have he : 1 + (((u : F i) - 1) / a) * a = (u : F i) := by
      rw [div_mul_cancel₀ _ ha, add_comm, sub_add_cancel]
    exact ⟨_, by rw [he]; exact u.isUnit, by rwa [he]⟩

end MulChar
