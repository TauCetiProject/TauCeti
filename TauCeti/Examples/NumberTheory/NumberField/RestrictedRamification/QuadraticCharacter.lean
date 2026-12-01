/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.SquareRoot.Character
public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.RestrictedRamification
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.Roots
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.SqrtThree

/-!
# Checks: quadratic characters against `G_{ℚ,S}` for `S` the places above `2`

Let `F` be a number field, `a ≠ 0` in `F^alg = AlgebraicClosure F` a square root of an element of
`F`, and `η : G_F → ℤˣ` the sign character of `a`, so `g a = η(g) a`
(`TauCeti.exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq`). The rank-one representation
`TauCeti.ContinuousRep.ofCharacter η` on the discrete module `ℤ` factors through the restriction
`G_F → G_{F,S}` exactly when `a` lies in the maximal extension `K_S` unramified outside `S`
(`isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside`): its kernel is the subgroup fixing
`F(a)`, and the unramified factorisation criterion
(`TauCeti.ContinuousRep.isUnramifiedOutside_iff_exists_res_eq`) asks that it contain the subgroup
fixing `K_S`.

For `F = ℚ` and `S` the places above `2`:

* the character of `ℚ(√3)` does not factor through `G_{ℚ,S}`, since `√3 ∉ ℚ_S`
  (`notMem_maxUnramifiedOutside_two_of_sq_eq_three`);
* the character of `ℚ(i)` factors through `G_{ℚ,S}`, since `i ∈ ℚ_S`
  (`mem_maxUnramifiedOutside_two_of_sq_eq_neg_one`).
-/

public section

open IntermediateField IsDedekindDomain

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification TauCeti.ContinuousRep

variable {F : Type*} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
  {a : AlgebraicClosure F} {η : Field.absoluteGaloisGroup F →ₜ* ℤˣ}

/-- **A quadratic character is unramified outside `S` exactly when its square root is in `K_S`.**
If `g a = η(g) a` for every `g ∈ G_F` and `a ≠ 0`, the line `ℤ` on which `G_F` acts through `η`
is unramified outside `S` exactly when `a` lies in the maximal extension unramified outside
`S`. -/
theorem isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside (ha : a ≠ 0)
    (hη : ∀ g : Gal(AlgebraicClosure F/F), g a = (η g : ℤ) • a) :
    (ofCharacter η).IsUnramifiedOutside S ↔ a ∈ maxUnramifiedOutside F (AlgebraicClosure F) S := by
  have hker (g : Field.absoluteGaloisGroup F) :
      g ∈ (ofCharacter η).toRepresentation.ker ↔ η g = 1 := by
    refine ⟨fun h ↦ Units.ext ?_, fun h ↦ ?_⟩
    · simpa using LinearMap.congr_fun (MonoidHom.mem_ker.1 h) 1
    · exact MonoidHom.mem_ker.2 (LinearMap.ext fun n ↦ by simp [h])
  have hfix : (maxUnramifiedOutside F (AlgebraicClosure F) S).fixingSubgroup ≤ F⟮a⟯.fixingSubgroup ↔
      F⟮a⟯ ≤ maxUnramifiedOutside F (AlgebraicClosure F) S := by
    rw [← le_fixedField_iff_le_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup]
  rw [isUnramifiedOutside_iff_fixingSubgroup_le_ker, ← adjoin_simple_le_iff, ← hfix,
    ← forall_mem_eq_one_iff_le_fixingSubgroup_adjoin ha two_ne_zero hη]
  exact forall₂_congr fun g _ ↦ hker g

/-- **The character of `ℚ(√3)` does not factor through `G_{ℚ,S}`**, `S` the places above `2`: the
line `ℤ` on which `G_ℚ` acts by the sign character of a square root of `3` is not the restriction
of a continuous representation of `G_{ℚ,S}`, since `3` ramifies in `ℚ(√3)`. -/
theorem not_exists_res_eq_ofCharacter_of_sq_eq_three {a : AlgebraicClosure ℚ}
    {η : Field.absoluteGaloisGroup ℚ →ₜ* ℤˣ} (hsq : a ^ 2 = 3)
    (hη : ∀ g : Gal(AlgebraicClosure ℚ/ℚ), g a = (η g : ℤ) • a) :
    ¬ ∃ ρ : ContinuousRep (galoisGroupS ℚ (AlgebraicClosure ℚ) {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}) ℤ ℤ,
      ρ.res (restrictionS ℚ (AlgebraicClosure ℚ) _) = ofCharacter η := by
  rw [← isUnramifiedOutside_iff_exists_res_eq,
    isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside (by rintro rfl; norm_num at hsq)
      hη]
  exact notMem_maxUnramifiedOutside_two_of_sq_eq_three hsq

/-- **The character of `ℚ(i)` factors through `G_{ℚ,S}`**, `S` the places above `2`: the line `ℤ`
on which `G_ℚ` acts by the sign character of a square root of `-1` is the restriction of a
continuous representation of `G_{ℚ,S}`. -/
theorem exists_res_eq_ofCharacter_of_sq_eq_neg_one {a : AlgebraicClosure ℚ}
    {η : Field.absoluteGaloisGroup ℚ →ₜ* ℤˣ} (hsq : a ^ 2 = -1)
    (hη : ∀ g : Gal(AlgebraicClosure ℚ/ℚ), g a = (η g : ℤ) • a) :
    ∃ ρ : ContinuousRep (galoisGroupS ℚ (AlgebraicClosure ℚ) {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}) ℤ ℤ,
      ρ.res (restrictionS ℚ (AlgebraicClosure ℚ) _) = ofCharacter η := by
  rw [← isUnramifiedOutside_iff_exists_res_eq,
    isUnramifiedOutside_ofCharacter_iff_mem_maxUnramifiedOutside (by rintro rfl; norm_num at hsq)
      hη]
  exact mem_maxUnramifiedOutside_two_of_sq_eq_neg_one hsq

/-- Some character of `G_ℚ` cutting out `ℚ(√3)` exists, and it does not factor through
`G_{ℚ,S}`. -/
example {a : AlgebraicClosure ℚ} (hsq : a ^ 2 = 3) :
    ∃ η : Field.absoluteGaloisGroup ℚ →ₜ* ℤˣ,
      (∀ g : Gal(AlgebraicClosure ℚ/ℚ), g a = (η g : ℤ) • a) ∧
      ¬ ∃ ρ : ContinuousRep (galoisGroupS ℚ (AlgebraicClosure ℚ)
        {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}) ℤ ℤ,
        ρ.res (restrictionS ℚ (AlgebraicClosure ℚ) _) = ofCharacter η := by
  obtain ⟨η, hη⟩ := exists_continuousMonoidHom_apply_eq_zsmul_of_sq_eq (c := (3 : ℚ))
    (by rw [hsq, map_ofNat])
  exact ⟨η, hη, not_exists_res_eq_ofCharacter_of_sq_eq_three hsq hη⟩

end TauCeti.Examples.RestrictedRamification
