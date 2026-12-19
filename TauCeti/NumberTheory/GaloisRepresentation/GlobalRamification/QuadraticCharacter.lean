/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.SquareRoot.Character
public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.RestrictedRamification

/-!
# Quadratic characters unramified outside `S`

Let `F` be a number field, `a ≠ 0` in `F^alg = AlgebraicClosure F` a square root of an element of
`F`, and `η : G_F → ℤˣ` the sign character of `a`, so `g a = η(g) a`
(`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`). The rank-one representation
`TauCeti.ContinuousRep.ofCharacter η` on the discrete module `ℤ` is unramified outside a set `S`
of finite places exactly when `a` lies in the maximal extension `K_S` unramified outside `S`:
its kernel is the subgroup fixing `F(a)`
(`TauCeti.forall_mem_eq_one_iff_le_fixingSubgroup_adjoin`), and unramifiedness outside `S` asks
that it contain the subgroup fixing `K_S`
(`TauCeti.ContinuousRep.isUnramifiedOutside_iff_fixingSubgroup_le_ker`). By
`TauCeti.ContinuousRep.isUnramifiedOutside_iff_exists_res_eq`, this is also when the character
factors through the restriction `G_F → G_{F,S}`.

## Main results

* `TauCeti.ContinuousRep.isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside`: the line
  of the sign character of `a` is unramified outside `S` iff `a ∈ K_S`.
* `TauCeti.ContinuousRep.exists_res_eq_ofCharacter_iff_mem_maxUnramifiedOutside`: the line of the
  sign character of `a` factors through `G_{F,S}` iff `a ∈ K_S`.
-/

public section

open IntermediateField IsDedekindDomain

open scoped NumberField

namespace TauCeti.ContinuousRep

open RestrictedRamification

variable {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
  {a : AlgebraicClosure F} {η : Field.absoluteGaloisGroup F →ₜ* ℤˣ}

/-- **A quadratic character is unramified outside `S` exactly when its square root is in `K_S`.**
If `g a = η(g) a` for every `g ∈ G_F` and `a ≠ 0`, the line `ℤ` on which `G_F` acts through `η`
is unramified outside `S` exactly when `a` lies in the maximal extension unramified outside
`S`. -/
theorem isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside (ha : a ≠ 0)
    (hη : ∀ g : Gal(AlgebraicClosure F/F), g a = (η g : ℤ) • a) :
    (ofCharacter η).IsUnramifiedOutside S ↔ a ∈ maxUnramifiedOutside F (AlgebraicClosure F) S := by
  have hfix : (maxUnramifiedOutside F (AlgebraicClosure F) S).fixingSubgroup ≤ F⟮a⟯.fixingSubgroup ↔
      F⟮a⟯ ≤ maxUnramifiedOutside F (AlgebraicClosure F) S := by
    rw [← le_fixedField_iff_le_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup]
  rw [isUnramifiedOutside_iff_fixingSubgroup_le_ker, toRepresentation_ofCharacter,
    Representation.ker_ofLinearCharacter, ← adjoin_simple_le_iff, ← hfix,
    ← forall_mem_eq_one_iff_le_fixingSubgroup_adjoin ha two_ne_zero hη]
  exact forall₂_congr fun _ _ ↦ MonoidHom.mem_ker

/-- **A quadratic character factors through `G_{F,S}` exactly when its square root is in `K_S`.**
If `g a = η(g) a` for every `g ∈ G_F` and `a ≠ 0`, the line `ℤ` on which `G_F` acts through `η` is
the restriction of a continuous representation of `G_{F,S}` exactly when `a` lies in the maximal
extension unramified outside `S`. -/
theorem exists_res_eq_ofCharacter_iff_mem_maxUnramifiedOutside (ha : a ≠ 0)
    (hη : ∀ g : Gal(AlgebraicClosure F/F), g a = (η g : ℤ) • a) :
    (∃ ρ : ContinuousRep (galoisGroupS F (AlgebraicClosure F) S) ℤ ℤ,
      ρ.res (restrictionS F (AlgebraicClosure F) S) = ofCharacter η) ↔
      a ∈ maxUnramifiedOutside F (AlgebraicClosure F) S :=
  isUnramifiedOutside_iff_exists_res_eq.symm.trans
    (isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside ha hη)

end TauCeti.ContinuousRep
