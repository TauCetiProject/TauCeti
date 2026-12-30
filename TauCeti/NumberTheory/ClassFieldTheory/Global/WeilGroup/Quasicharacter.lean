/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Quasicharacters of the relative Weil group

Let `L/K` be a finite Galois extension of number fields with relative Weil group `W_{L/K}`. The
homomorphism `W_{L/K} → C_K` to the idele class group is a quotient map whose kernel is the
commutator subgroup, so continuous homomorphisms from `W_{L/K}` to a commutative topological group
`A` correspond to continuous homomorphisms `C_K → A`. This file constructs the correspondence,
`relativeGlobalWeilHomEquiv K L A`. For `A = ℂˣ` it identifies the quasicharacters of `W_{L/K}` with
the Hecke characters of `K`.

The correspondence has the expected functoriality. The restriction to `C_L` of the quasicharacter of
a Hecke character `χ` is the base change of `χ` to `L`. The quasicharacters of `χ` on `W_{M/K}` and
on `W_{L/K}` agree along the transition map `W_{M/K} → W_{L/K}`. If `L/K` is abelian and `χ` is a
character of `Gal(L/K)`, then the finite-order Hecke character attached to `χ` by the arithmetic
Artin map corresponds to `χ` composed with the projection `W_{L/K} → Gal(L/K)`. For the geometric
Artin map, `χ` is replaced by `χ⁻¹`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv K L A`: the isomorphism between the groups of
  continuous homomorphisms `C_K → A` and `W_{L/K} → A`.

## Main results

* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_inl`,
  `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_inl_eq_baseChange`: restriction to `C_L` is
  composition with the norm, which for Hecke characters is base change.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilTransition`:
  compatibility with the transition maps.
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
variable (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- **Quasicharacters of the relative Weil group.** Composition with `W_{L/K} → C_K` is an
isomorphism from the group of continuous homomorphisms `C_K → A` to the group of continuous
homomorphisms `W_{L/K} → A`, for every commutative topological group `A`. For `A = ℂˣ` the
source is the group of Hecke characters of `K`. -/
def relativeGlobalWeilHomEquiv :
    (IdeleClassGroup (𝓞 K) K →ₜ* A) ≃* (RelativeGlobalWeilGroup K L →ₜ* A) where
  toEquiv := (ContinuousMonoidHom.homEquivOfIsQuotientMap (relativeGlobalWeilToIdeleClass K L)
      (isOpenQuotientMap_relativeGlobalWeilToIdeleClass K L).isQuotientMap).trans <|
    Equiv.subtypeUnivEquiv fun ψ ↦ by
      rw [ker_relativeGlobalWeilToIdeleClass]
      exact Group.Abelianization.commutator_le_ker _
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ by simp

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

/-- On the idele class group of `L`, the quasicharacter of `χ` is `χ` composed with the norm. -/
theorem relativeGlobalWeilHomEquiv_inl (χ : IdeleClassGroup (𝓞 K) K →ₜ* A)
    (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilHomEquiv K L A χ ((relativeGlobalWeilExtension K L).inl c) =
      χ (ideleClassNormMap K L c) := by
  simp

/-- **Restriction to `C_L` is base change**: on the idele class group of `L`, the quasicharacter of
`W_{L/K}` attached to a Hecke character `χ` of `K` is the base change of `χ` to `L`. -/
theorem relativeGlobalWeilHomEquiv_inl_eq_baseChange (χ : HeckeCharacter K)
    (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ ((relativeGlobalWeilExtension K L).inl c) =
      HeckeCharacter.baseChange L χ c := by
  simp

/-- **The quasicharacters of `χ` are compatible in towers**: on `W_{M/K}` the quasicharacter of `χ`
is the transition map `W_{M/K} → W_{L/K}` followed by the quasicharacter of `χ` on `W_{L/K}`. -/
theorem relativeGlobalWeilHomEquiv_comp_relativeGlobalWeilTransition (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* A) :
    (relativeGlobalWeilHomEquiv K L A χ).comp (relativeGlobalWeilTransition K L M) =
      relativeGlobalWeilHomEquiv K M A χ :=
  ContinuousMonoidHom.ext fun w ↦ by simp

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
