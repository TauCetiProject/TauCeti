/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
import TauCeti.NumberTheory.Cyclotomic.Inertia
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# Inertia groups and the cyclotomic characters

Let `F` be a number field and `v` a finite place of `F`. If `N` is a unit at `v`, that is
`(N : 𝓞 F) ∉ v`, then `v` is unramified in the cyclotomic field `F(ζ_N)`
(`IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem`), so every inertia group of `G_F` at a
prime above `v` fixes `F(ζ_N)`: the cyclotomic character mod `N` is unramified at `v`
(`TauCeti.GaloisRep.inertiaGroup_le_ker_localModularCyclotomicCharacter`).

This is how the ramification of a character of `G_F` that factors through a cyclotomic character
is controlled away from the level, for instance in showing that a continuous character of `G_ℚ`
with values in a torsion-free pro-`l` group is unramified at every prime other than `l`.

The `ℓ`-adic cyclotomic character is likewise trivial on the inertia `inertiaAbove E Ω T` above a
set `T` of finite places of `E` not above `ℓ`, for any field `Ω` containing `E`
(`TauCeti.GaloisRep.cyclotomicCharacter_eq_one_of_mem_inertiaAbove`). Here inertia is that of the
valuation subrings of `Ω`, and the proof is the local one of
`TauCeti/NumberTheory/Cyclotomic/Inertia.lean`: an element of inertia fixes the roots of unity of
order a unit at the place.

## Provenance

`TauCeti.GaloisRep.cyclotomicCharacter_eq_one_of_mem_inertiaAbove` is adapted from
`New.Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove`
(`src/Lib/ClassField/Global/CMSplittingCharacters.lean`), in the folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6, where `Ω` is the algebraic closure of `ℚ`.
-/

public section

open NumberField IsDedekindDomain IntermediateField

namespace TauCeti.GaloisRep

section NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **The cyclotomic character mod `N` is unramified at the places not dividing `N`.** If `Q` is a
prime of the integral closure of `𝓞 F` in `F^alg` above a finite place `v` of `F` with
`(N : 𝓞 F) ∉ v`, then the inertia group of `Q` lies in the kernel of the cyclotomic character
mod `N`. -/
theorem inertiaGroup_le_ker_localModularCyclotomicCharacter
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    {v : HeightOneSpectrum (𝓞 F)} (hQv : Q.under (𝓞 F) = v.asIdeal) {N : ℕ} [NeZero N]
    (hN : (N : 𝓞 F) ∉ v.asIdeal) :
    inertiaGroup F Q ≤ (localModularCyclotomicCharacter F N).ker := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) N
  have := hζ.intermediateField_adjoin_isCyclotomicExtension F
  have : NumberField F⟮ζ⟯ := IsCyclotomicExtension.numberField {N} F F⟮ζ⟯
  have : IsGalois F F⟮ζ⟯ := IsCyclotomicExtension.isGalois {N} F F⟮ζ⟯
  rw [ker_localModularCyclotomicCharacter_eq_fixingSubgroup F hζ]
  refine inertiaGroup_le_fixingSubgroup _ hQv ?_
  rw [Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn]
  intro P _ _
  exact IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem _ N hN P

end NumberField

section InertiaAbove

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] {T : Set (HeightOneSpectrum (𝓞 E))}
  {g : Ω ≃ₐ[E] Ω}

/-- **The cyclotomic character on inertia away from `ℓ`.** If no place of the set `T` of finite
places of the number field `E` lies above the prime `ℓ`, the `ℓ`-adic cyclotomic character of
`Gal(Ω/E)` is trivial on the inertia above `T`. -/
theorem cyclotomicCharacter_eq_one_of_mem_inertiaAbove {ℓ : ℕ} [Fact ℓ.Prime]
    (hT : ∀ v ∈ T, (ℓ : 𝓞 E) ∉ v.asIdeal) (hg : g ∈ inertiaAbove E Ω T) :
    cyclotomicCharacter Ω ℓ g.toRingEquiv = 1 := by
  obtain ⟨v, hv, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
  exact hA.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup (hT v hv) hgA

end InertiaAbove

end TauCeti.GaloisRep
