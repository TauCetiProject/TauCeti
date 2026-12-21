/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character

/-!
# Roots of unity in symmetric extensions

Every permutation is a product of two involutions, so every abelian character of a
symmetric group has exponent dividing two. If a primitive root of unity belongs to
the field cut out by a symmetric quotient, its cyclotomic character factors through
that quotient and satisfies the same bound.

In particular, when the fifth cyclotomic polynomial is irreducible over the base,
the field cut out by an `S₅` quotient cannot contain a primitive fifth root.
-/

public section

namespace TauCeti

/-- Every abelian character of a symmetric group takes values of square one. -/
theorem perm_character_sq_eq_one {α A : Type*} [CommMonoid A]
    (χ : Equiv.Perm α →* A) (σ : Equiv.Perm α) : χ σ ^ 2 = 1 := by
  classical
  let q : α → Quotient (Equiv.Perm.SameCycle.setoid σ) := Quotient.mk _
  let rep (x : α) := (q x).out
  have hr (x : α) : σ.SameCycle (rep x) x := Quotient.exact (Quotient.out_eq (q x))
  choose k hk using (show ∀ x, ∃ i : ℤ, (σ ^ i) (rep x) = x from hr)
  -- Reflect each cycle about its chosen representative.
  let r (x : α) := (σ ^ (-k x)) (rep x)
  have reflect (x y : α) (i : ℤ) (h : (σ ^ i) (rep x) = y) :
      r y = (σ ^ (-i)) (rep x) := by
    have hs : σ.SameCycle (rep x) y := ⟨i, h⟩
    have he : q x = q y := Quotient.sound ((hr x).symm.trans hs)
    have he' : rep x = rep y := congrArg Quotient.out he
    change (σ ^ (-k y)) (rep y) = _
    apply (σ ^ (i + k y)).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel_right, ← he', h,
      ← Equiv.Perm.mul_apply, ← zpow_add, add_comm i, add_neg_cancel_right, he', hk]
  have hi : Function.Involutive r := by
    intro x
    rw [reflect x (r x) (-k x) rfl, neg_neg, hk]
  let τ : Equiv.Perm α := ⟨r, r, hi, hi⟩
  have ht : τ * τ = 1 := Equiv.ext hi
  have hs : τ * σ = σ⁻¹ * τ := by
    ext x
    change r (σ x) = σ⁻¹ (r x)
    rw [reflect x (σ x) (1 + k x) (by rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hk]),
      neg_add_rev, add_comm, zpow_add, zpow_neg σ (1 : ℤ), zpow_one, Equiv.Perm.mul_apply]
  have hu : (τ * σ) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, hs, mul_assoc σ⁻¹ τ τ, ht, mul_one, inv_mul_cancel]
  have h := congrArg χ hu
  rw [map_pow, map_mul, mul_pow, sq, ← map_mul, ht, map_one, one_mul] at h
  exact h

open IntermediateField

variable {K α : Type*} [Field K]
  {ρ : Field.absoluteGaloisGroup K →* Equiv.Perm α}

/-- If a primitive `N`-th root belongs to the field cut out by a symmetric quotient,
every value of the cyclotomic character modulo `N` squares to one. -/
theorem localModularCyclotomicCharacter_sq_eq_one_of_mem_fixedField_ker_perm
    {N : ℕ} [NeZero (N : K)] (hρ : Function.Surjective ρ)
    {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ N) (h : ζ ∈ fixedField ρ.ker)
    (σ : Field.absoluteGaloisGroup K) : localModularCyclotomicCharacter K N σ ^ 2 = 1 := by
  have hker : ρ.ker ≤ (localModularCyclotomicCharacter K N).ker := by
    rw [ker_localModularCyclotomicCharacter_eq_fixingSubgroup K hζ]
    exact (le_fixedField_iff_le_fixingSubgroup _ _).mp (adjoin_simple_le_iff.mpr h)
  let χ := ρ.liftOfSurjective hρ ⟨localModularCyclotomicCharacter K N, hker⟩
  simpa only [χ, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
    using perm_character_sq_eq_one χ (ρ σ)

/-- If the fifth cyclotomic polynomial is irreducible over `K`, the field cut out by a
symmetric quotient of the absolute Galois group cannot contain a primitive fifth root. -/
theorem isPrimitiveRoot_five_notMem_fixedField_ker_of_surjective_perm
    (hρ : Function.Surjective ρ)
    (hirr : Irreducible (Polynomial.cyclotomic 5 K))
    {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ 5) :
    ζ ∉ fixedField ρ.ker := by
  intro h
  have : NeZero ((5 : ℕ) : K) := by
    refine ⟨fun he => hζ.neZero'.out ?_⟩
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K (AlgebraicClosure K)) he
  let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  obtain ⟨σ, hσ⟩ := surjective_localModularCyclotomicCharacter_of_irreducible hirr u
  have hu := localModularCyclotomicCharacter_sq_eq_one_of_mem_fixedField_ker_perm hρ hζ h σ
  rw [hσ] at hu
  exact (show u ^ 2 ≠ 1 by unfold u; decide) hu

end TauCeti
