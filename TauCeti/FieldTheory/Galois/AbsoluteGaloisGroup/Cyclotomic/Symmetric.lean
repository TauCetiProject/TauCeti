/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
import TauCeti.GroupTheory.Perm.AlternatingCharacter

/-!
# Roots of unity in symmetric extensions

If a primitive root of unity belongs to the field cut out by a symmetric quotient,
its cyclotomic character factors through that quotient and squares to one.

In particular, when the fifth cyclotomic polynomial is irreducible over the base,
the field cut out by an `S₅` quotient cannot contain a primitive fifth root.
-/

public section

namespace TauCeti

open IntermediateField

variable {K α : Type*} [Field K]
  {ρ : Field.absoluteGaloisGroup K →* Equiv.Perm α}

/-- If a primitive `N`-th root belongs to the field cut out by a symmetric quotient,
every value of the cyclotomic character modulo `N` squares to one. -/
theorem localModularCyclotomicCharacter_sq_eq_one_of_surjective_of_mem_fixedField_ker
    {N : ℕ} [NeZero (N : K)] (hρ : Function.Surjective ρ)
    {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ N) (h : ζ ∈ fixedField ρ.ker)
    (σ : Field.absoluteGaloisGroup K) : localModularCyclotomicCharacter K N σ ^ 2 = 1 := by
  have hker : ρ.ker ≤ (localModularCyclotomicCharacter K N).ker := by
    rw [ker_localModularCyclotomicCharacter_eq_fixingSubgroup K hζ]
    exact (le_fixedField_iff_le_fixingSubgroup _ _).mp (adjoin_simple_le_iff.mpr h)
  let χ := ρ.liftOfSurjective hρ ⟨localModularCyclotomicCharacter K N, hker⟩
  simpa only [χ, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
    using χ.perm_apply_sq_eq_one (ρ σ)

/-- If the fifth cyclotomic polynomial is irreducible over `K`, the field cut out by a
symmetric quotient of the absolute Galois group cannot contain a primitive fifth root. -/
theorem notMem_fixedField_ker_of_surjective_of_irreducible_cyclotomic_five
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
  have hu := localModularCyclotomicCharacter_sq_eq_one_of_surjective_of_mem_fixedField_ker
    hρ hζ h σ
  rw [hσ] at hu
  exact (show u ^ 2 ≠ 1 by unfold u; decide) hu

end TauCeti
