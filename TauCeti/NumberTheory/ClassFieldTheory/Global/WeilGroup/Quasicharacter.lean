/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Quasicharacters of the relative Weil group

Let `L/K` be a finite Galois extension of number fields with relative Weil group `W_{L/K}`. The
homomorphism `W_{L/K} → C_K` to the idele class group is a quotient map whose kernel is the
commutator subgroup, so continuous homomorphisms from `W_{L/K}` to a commutative topological monoid
`A` correspond to continuous homomorphisms `C_K → A`. This file constructs the correspondence,
`relativeGlobalWeilHomEquiv K L A`. For `A = ℂˣ` it identifies the quasicharacters of `W_{L/K}` with
the Hecke characters of `K`.

The correspondence has the expected functoriality. The restriction to `C_L` of the quasicharacter of
a Hecke character `χ` is the base change of `χ` to `L`. The quasicharacters of `χ` on `W_{M/K}` and
on `W_{L/K}` agree along the transition map `W_{M/K} → W_{L/K}`. For an intermediate field `E`, the
restriction to `W_{L/E}` of the quasicharacter of `χ` is that of the base change of `χ` to `E`. If
`L/K` is abelian and `χ` is a character of `Gal(L/K)`, then the finite-order Hecke character
attached to `χ` by the arithmetic Artin map corresponds to `χ` composed with the projection
`W_{L/K} → Gal(L/K)`. For the geometric Artin map, `χ` is replaced by `χ⁻¹`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv K L A`: the multiplicative equivalence
  between the continuous homomorphisms `C_K → A` and `W_{L/K} → A`.

## Main results

* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_inl_eq_baseChange`: for Hecke characters,
  restriction to `C_L` is base change.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilTransition`:
  compatibility with the transition maps; the form for the inverse is
  `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_symm_comp_relativeGlobalWeilTransition`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilInclusion`,
  `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_relativeGlobalWeilInclusion_eq_baseChange`:
  restriction to `W_{L/E}` is composition with the norm `N_{E/K}`; for Hecke characters it is base
  change.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_normPow`: the Hecke character `|·| ^ s`
  corresponds to the norm quasicharacter `‖·‖ ^ (-s)`; the form for the inverse is
  `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_symm_relativeGlobalWeilNormPow`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_ofArtin`: the quasicharacter of the Hecke
  character attached to a character of `Gal(L/K)`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable (A : Type*) [CommMonoid A] [TopologicalSpace A] [ContinuousMul A]

/-- **Quasicharacters of the relative Weil group.** Composition with `W_{L/K} → C_K` is a
multiplicative equivalence from the continuous homomorphisms `C_K → A` to the continuous
homomorphisms `W_{L/K} → A`, for every commutative topological monoid `A`. For `A = ℂˣ` it is an
isomorphism of groups whose source is the group of Hecke characters of `K`. -/
def relativeGlobalWeilHomEquiv :
    (IdeleClassGroup (𝓞 K) K →ₜ* A) ≃* (RelativeGlobalWeilGroup K L →ₜ* A) :=
  ContinuousMonoidHom.homMulEquivOfKerLeCommutator (relativeGlobalWeilToIdeleClass K L)
    (isOpenQuotientMap_relativeGlobalWeilToIdeleClass K L).isQuotientMap
    (ker_relativeGlobalWeilToIdeleClass K L).le

variable {K L A}

/-- The quasicharacter of `χ` is `χ` composed with `W_{L/K} → C_K`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_apply (χ : IdeleClassGroup (𝓞 K) K →ₜ* A)
    (w : RelativeGlobalWeilGroup K L) :
    relativeGlobalWeilHomEquiv K L A χ w = χ (relativeGlobalWeilToIdeleClass K L w) := by
  simp [relativeGlobalWeilHomEquiv]

/-- The homomorphism `C_K → A` attached to `ψ : W_{L/K} → A` takes the value `ψ w` at the image of
`w`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_symm_apply (ψ : RelativeGlobalWeilGroup K L →ₜ* A)
    (w : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilHomEquiv K L A).symm ψ (relativeGlobalWeilToIdeleClass K L w) = ψ w := by
  rw [← relativeGlobalWeilHomEquiv_apply, MulEquiv.apply_symm_apply]

/-- The homomorphism `C_K → A` attached to `ψ : W_{L/K} → A` takes the value `ψ c` at the norm of an
idele class `c` of `L`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_symm_apply_ideleClassNormMap
    (ψ : RelativeGlobalWeilGroup K L →ₜ* A) (c : IdeleClassGroup (𝓞 L) L) :
    (relativeGlobalWeilHomEquiv K L A).symm ψ (ideleClassNormMap K L c) =
      ψ ((relativeGlobalWeilExtension K L).inl c) := by
  rw [← relativeGlobalWeilToIdeleClass_inl, relativeGlobalWeilHomEquiv_symm_apply]

/-- **Restriction to `C_L` is base change**: on the idele class group of `L`, the quasicharacter of
`W_{L/K}` attached to a Hecke character `χ` of `K` is the base change of `χ` to `L`. -/
theorem relativeGlobalWeilHomEquiv_inl_eq_baseChange (χ : HeckeCharacter K)
    (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ ((relativeGlobalWeilExtension K L).inl c) =
      HeckeCharacter.baseChange L χ c := by
  simp

/-- **The quasicharacters of `χ` are compatible in towers**: on `W_{M/K}` the quasicharacter of `χ`
is the transition map `W_{M/K} → W_{L/K}` followed by the quasicharacter of `χ` on `W_{L/K}`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilTransition (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (relativeGlobalWeilHomEquiv K L A χ).comp (relativeGlobalWeilTransition K L M) =
      relativeGlobalWeilHomEquiv K M A χ :=
  ContinuousMonoidHom.ext fun w ↦ by simp

/-- For `w ∈ W_{M/K}`, the homomorphism `C_K → A` attached to `ψ : W_{L/K} → A` takes at the image
of `w` the value of `ψ` at the image of `w` in `W_{L/K}`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_symm_apply_relativeGlobalWeilTransition (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (ψ : RelativeGlobalWeilGroup K L →ₜ* A) (w : RelativeGlobalWeilGroup K M) :
    (relativeGlobalWeilHomEquiv K L A).symm ψ (relativeGlobalWeilToIdeleClass K M w) =
      ψ (relativeGlobalWeilTransition K L M w) := by
  rw [← relativeGlobalWeilToIdeleClass_relativeGlobalWeilTransition (L := L),
    relativeGlobalWeilHomEquiv_symm_apply]

/-- **Inflation does not change the attached homomorphism on `C_K`**: `ψ : W_{L/K} → A` and its
composite with the transition map `W_{M/K} → W_{L/K}` correspond to the same homomorphism
`C_K → A`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_symm_comp_relativeGlobalWeilTransition (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (ψ : RelativeGlobalWeilGroup K L →ₜ* A) :
    (relativeGlobalWeilHomEquiv K M A).symm (ψ.comp (relativeGlobalWeilTransition K L M)) =
      (relativeGlobalWeilHomEquiv K L A).symm ψ := by
  rw [MulEquiv.symm_apply_eq,
    ← relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilTransition (L := L),
    MulEquiv.apply_symm_apply]

/-- **Restriction to an intermediate field is composition with the norm.** On the relative Weil
group `W_{L/E}` of an intermediate field `E`, the homomorphism of `W_{L/K}` attached to
`χ : C_K → A` is the one attached to `χ ∘ N_{E/K} : C_E → A`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilInclusion (E : Type) [Field E]
    [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsGalois E L]
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (relativeGlobalWeilHomEquiv K L A χ).comp (relativeGlobalWeilInclusion K E L) =
      relativeGlobalWeilHomEquiv E L A (χ.comp (ideleClassNormMap K E)) :=
  ContinuousMonoidHom.ext fun w ↦ by simp

/-- **Restriction to an intermediate field is base change of Hecke characters**: on `W_{L/E}` the
quasicharacter of `W_{L/K}` attached to a Hecke character `χ` of `K` is the one attached to the base
change of `χ` to `E`. -/
theorem relativeGlobalWeilHomEquiv_relativeGlobalWeilInclusion_eq_baseChange (E : Type) [Field E]
    [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsGalois E L]
    (χ : HeckeCharacter K) (w : RelativeGlobalWeilGroup E L) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (relativeGlobalWeilInclusion K E L w) =
      relativeGlobalWeilHomEquiv E L ℂˣ (HeckeCharacter.baseChange E χ) w := by
  simp

/-- **The Hecke character `|·| ^ s` corresponds to the norm quasicharacter `‖·‖ ^ (-s)`** of
`W_{L/K}`. The sign comes from the normalization of the norm of `W_{L/K}`, which is `|c|⁻¹` at an
element with image `c` in `C_K`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_normPow (s : ℂ) :
    relativeGlobalWeilHomEquiv K L ℂˣ (HeckeCharacter.normPow K s) =
      relativeGlobalWeilNormPow K L (-s) :=
  ContinuousMonoidHom.ext fun w ↦ by
    rw [relativeGlobalWeilHomEquiv_apply, relativeGlobalWeilNormPow_of_transfer_eq (-s)
      (ideleClassExtension_relativeGlobalWeilToIdeleClass w).symm, neg_neg]

/-- **The Hecke character of the norm quasicharacter**: `‖·‖ ^ s` on `W_{L/K}` corresponds to the
Hecke character `|·| ^ (-s)` of `K`. -/
@[simp]
theorem relativeGlobalWeilHomEquiv_symm_relativeGlobalWeilNormPow (s : ℂ) :
    (relativeGlobalWeilHomEquiv K L ℂˣ).symm (relativeGlobalWeilNormPow K L s) =
      HeckeCharacter.normPow K (-s) := by
  rw [MulEquiv.symm_apply_eq, relativeGlobalWeilHomEquiv_normPow, neg_neg]

open scoped IsMulCommutative in
/-- **Characters of an abelian Galois group on the Weil group.** If `L/K` is abelian, the Hecke
character attached to a character `χ` of `Gal(L/K)` by the global Artin map corresponds to the
quasicharacter of `W_{L/K}` that sends `w` to the value of `χ` at the image of `w` in `Gal(L/K)`. -/
theorem relativeGlobalWeilHomEquiv_ofArtin {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (χ : Gal(L/K) →* Circle) (w : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilHomEquiv K L ℂˣ (HeckeCharacter.ofArtin χ) w : ℂ) =
      χ ((relativeGlobalWeilExtension K L).rightHom w) := by
  rw [relativeGlobalWeilHomEquiv_apply, HeckeCharacter.ofArtin_apply,
    ideleClassArtinMap_relativeGlobalWeilToIdeleClass]

end TauCeti.ClassFieldTheory
