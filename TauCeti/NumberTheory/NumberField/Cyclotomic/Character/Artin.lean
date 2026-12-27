/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Subfield

/-!
# Galois characters of a cyclotomic subfield in residue coordinates

For a subfield `E` of a rational cyclotomic field of level `N`, pullback along the Artin
map identifies the characters of `Gal(E/ℚ)` with the subgroup of Dirichlet characters
associated to `E` by the cyclotomic Galois correspondence. The inverse evaluates a
Dirichlet character on any lift of the automorphism to a residue unit.

This gives the precise indexing for the Dirichlet factors of the Dedekind zeta function.
The whole subgroup occurs, including characters whose conductor properly divides `N`.
-/

public section

open IsCyclotomicExtension.Rat DirichletCharacter

namespace IntermediateField

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L] (E : IntermediateField ℚ L)
  {R : Type*} [CommRing R] [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod N)ˣ)]

/-- A character belongs to the subgroup of the subfield precisely when it is trivial on
all residue units acting trivially on the subfield. -/
theorem mem_intermediateFieldEquivSubgroupChar_iff_ker_le (χ : DirichletCharacter R N) :
    χ ∈ intermediateFieldEquivSubgroupChar N L R E ↔
      (E.cyclotomicArtin N).ker ≤ χ.toUnitHom.ker := by
  rw [mem_intermediateFieldEquivSubgroupChar_iff, E.ker_cyclotomicArtin]
  simp only [le_iff_mem_imp_mem, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MonoidHom.mem_ker,
    Units.ext_iff, MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, Units.val_one]
  exact ⟨fun h a ha ↦ by simpa only [MulEquiv.apply_symm_apply] using h _ ha,
    fun h σ hσ ↦ @h (galEquivZMod N L σ) (by simpa only [MulEquiv.symm_apply_apply] using hσ)⟩

variable (N R) in
/-- Pullback along the surjective cyclotomic Artin map, with image the character
subgroup of `E`. The kernel criterion makes descent to the Galois group well-defined. -/
noncomputable def cyclotomicArtinCharEquiv :
    (Gal(E/ℚ) →* Rˣ) ≃* intermediateFieldEquivSubgroupChar N L R E where
  toEquiv :=
    ((E.cyclotomicArtin N).liftOfSurjective E.cyclotomicArtin_surjective).symm.trans
      (MulChar.equivToUnitHom.subtypeEquiv
        (E.mem_intermediateFieldEquivSubgroupChar_iff_ker_le (N := N) (R := R))).symm
  map_mul' χ ψ := by
    apply Subtype.ext
    -- The composite first precomposes with the Artin map, then extends by zero via
    -- the inverse unit-character equivalence. Only the latter map needs multiplicativity.
    change MulChar.mulEquivToUnitHom.symm ((χ * ψ).comp (E.cyclotomicArtin N)) = _
    rw [MonoidHom.mul_comp]
    exact map_mul MulChar.mulEquivToUnitHom.symm (χ.comp (E.cyclotomicArtin N))
      (ψ.comp (E.cyclotomicArtin N))

/-- The forward map extends the pullback on units by zero on nonunits. -/
@[simp] theorem coe_cyclotomicArtinCharEquiv_apply (χ : Gal(E/ℚ) →* Rˣ) :
    ↑(E.cyclotomicArtinCharEquiv N R χ) = MulChar.ofUnitHom (χ.comp (E.cyclotomicArtin N)) := by
  rfl

/-- A lift of the automorphism to a residue unit computes the inverse character. -/
@[simp] theorem cyclotomicArtinCharEquiv_symm_apply
    (χ : intermediateFieldEquivSubgroupChar N L R E) (a : (ZMod N)ˣ) :
    (E.cyclotomicArtinCharEquiv N R).symm χ (E.cyclotomicArtin N a) = χ.val.toUnitHom a := by
  obtain ⟨ψ, rfl⟩ := (E.cyclotomicArtinCharEquiv N R).surjective χ
  rw [MulEquiv.symm_apply_apply, coe_cyclotomicArtinCharEquiv_apply,
    MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply, MonoidHom.comp_apply]

/-- At arguments coprime to the level, passage to the primitive character preserves
evaluation on the Artin image. At primes away from the level this is the Frobenius value. -/
theorem primitiveCharacter_cyclotomicArtinCharEquiv_apply_of_coprime
    (χ : Gal(E/ℚ) →* Rˣ) {a : ℕ} (ha : a.Coprime N) :
    (E.cyclotomicArtinCharEquiv N R χ).val.primitiveCharacter a =
      (χ (E.cyclotomicArtin N (ZMod.unitOfCoprime a ha)) : R) := by
  rw [← Int.cast_natCast,
    primitiveCharacter_apply_of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr ha),
    Int.cast_natCast, coe_cyclotomicArtinCharEquiv_apply, ← ZMod.coe_unitOfCoprime a ha,
    MulChar.ofUnitHom_coe, MonoidHom.comp_apply]

end IntermediateField
