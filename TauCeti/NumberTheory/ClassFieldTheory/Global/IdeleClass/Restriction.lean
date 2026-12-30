/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.CharacterFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Transfer
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Restriction of the cohomology of the idele classes to an intermediate field

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois. The group `Gal(L/E)` is a subgroup of
`Gal(L/K)`, and it acts on the idele classes `C_L` in the same way. This gives restriction maps
`Hⁿ(Gal(L/K), C_L) → Hⁿ(Gal(L/E), C_L)`. In degree two, restriction multiplies the invariant with
values in `ℚ/ℤ` by `[E:K]`. So it sends the fundamental class of `L/K` to the fundamental class of
`L/E`.

For the proof, a class is inflated to a cyclotomic extension `M` of `L` over which it is the carry
class of a character and of an idele class `c` of `K`. The invariants of the class and of its
restriction are then values of characters at the Artin symbols of `c` in `Gal(M/K)` and in
`Gal(M/E)`. The second symbol is the transfer of the first one.

## Main definitions

* `TauCeti.ClassFieldTheory.ideleClassRes K E L n`: the restriction map
  `Hⁿ(Gal(L/K), C_L) → Hⁿ(Gal(L/E), C_L)`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `ideleClassRes_self`, `ideleClassRes_comp_apply`: restriction to `K` is the identity, and
  restriction composes in a tower.
* `ideleClassRes_ideleClassInfl`: restriction commutes with inflation.
* `ideleClassInv_ideleClassRes`: restriction multiplies the invariant by `[E:K]`.
* `ideleClassRes_ideleClassFundamentalClass`: restriction of the fundamental class of `L/K` is the
  fundamental class of `L/E`.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§3–4.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.groupCohomology
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K E L : Type) [Field K] [Field E] [Field L] [NumberField L]
  [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]

/-- **Restriction of the cohomology of the idele classes** to an intermediate field `E` of `L/K`,
`Hⁿ(Gal(L/K), C_L) → Hⁿ(Gal(L/E), C_L)`. -/
def ideleClassRes (n : ℕ) :
    groupCohomology (ideleClassRep K L) n →+ groupCohomology (ideleClassRep E L) n :=
  (groupCohomology.map (AlgEquiv.restrictScalarsHom K)
    (Rep.mapOfMulDistribMulAction _ (MonoidHom.id (IdeleClassGroup (𝓞 L) L))
      (ideleClass_restrictScalars_smul K)) n).hom.toAddMonoidHom

/-- Restriction is Mathlib's change-of-group map for `Gal(L/E) → Gal(L/K)` and the identity of the
idele classes of `L`. -/
theorem ideleClassRes_apply (n : ℕ) (x : groupCohomology (ideleClassRep K L) n) :
    ideleClassRes K E L n x =
      groupCohomology.map (AlgEquiv.restrictScalarsHom K)
        (Rep.mapOfMulDistribMulAction _ (MonoidHom.id (IdeleClassGroup (𝓞 L) L))
          fun (σ : Gal(L/E)) c ↦ ideleClass_restrictScalars_smul K σ c) n x :=
  (rfl)

/-- Restriction to `K` itself is the identity. -/
@[simp]
theorem ideleClassRes_self (n : ℕ) : ideleClassRes K K L n = AddMonoidHom.id _ := by
  ext x
  rw [ideleClassRes_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (groupCohomology.map_mapOfMulDistribMulAction_eq_id _ (MonoidHom.ext fun _ ↦ rfl) rfl n)) x

/-- **Restriction composes in a tower** `K ⊆ E ⊆ F ⊆ L`. -/
@[simp]
theorem ideleClassRes_comp_apply (F : Type) [Field F] [Algebra K F] [Algebra E F] [Algebra F L]
    [IsScalarTower K F L] [IsScalarTower E F L] (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    ideleClassRes E F L n (ideleClassRes K E L n x) = ideleClassRes K F L n x := by
  rw [ideleClassRes_apply, ideleClassRes_apply, ideleClassRes_apply, ← ModuleCat.comp_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (groupCohomology.map_mapOfMulDistribMulAction_comp _ _ _ (MonoidHom.ext fun _ ↦ rfl) rfl n)) x

/-- **Restriction commutes with inflation**: for `K ⊆ E ⊆ L ⊆ M` with `L/K` Galois, inflation from
`L` to `M` followed by restriction to `E` is restriction to `E` followed by inflation. -/
theorem ideleClassRes_ideleClassInfl (M : Type) [Field M] [NumberField M] [Algebra K M]
    [Algebra E M] [Algebra L M] [IsScalarTower K E M] [IsScalarTower K L M] [IsScalarTower E L M]
    [IsGalois K L] [IsGalois E L] (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    ideleClassRes K E M n (ideleClassInfl K L M n x) =
      ideleClassInfl E L M n (ideleClassRes K E L n x) := by
  have hcomp : (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) =
      (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).comp
        (AlgEquiv.restrictNormalHom L : Gal(M/E) →* Gal(L/E)) := by
    refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ (algebraMap L M).injective ?_
    exact ((σ.restrictScalars K).restrictNormal_commutes L x).trans
      (σ.restrictNormal_commutes L x).symm
  rw [ideleClassRes_apply, ideleClassInfl_apply, ideleClassRes_apply, ideleClassInfl_apply,
    ideleClassInflHom_def, ideleClassInflHom_def, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply]
  -- Both sides are the change-of-group map of `C_L → C_M` along `Gal(M/E) → Gal(L/K)`.
  have hφ (σ : Gal(M/E)) (c : IdeleClassGroup (𝓞 L) L) : ideleClassExtension L M
      ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) σ • c) =
        σ • ideleClassExtension L M c :=
    (smul_ideleClassExtension_eq_ideleClassExtension_smul (σ.restrictScalars K) c).symm.trans
      (ideleClass_restrictScalars_smul K σ _)
  have hinfl (σ : Gal(M/E)) (c : IdeleClassGroup (𝓞 L) L) :
      ideleClassExtension L M (AlgEquiv.restrictNormalHom L σ • c) =
        σ • ideleClassExtension L M c :=
    (smul_ideleClassExtension_eq_ideleClassExtension_smul σ c).symm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((groupCohomology.map_mapOfMulDistribMulAction_comp _ (ideleClass_restrictScalars_smul K) hφ rfl
      (MonoidHom.id_comp _) n).trans
    (groupCohomology.map_mapOfMulDistribMulAction_comp (ideleClass_restrictScalars_smul K) hinfl hφ
      hcomp.symm (MonoidHom.comp_id _) n).symm)) x

/-- The restriction of the carry class of a character `χ` of `Gal(L/K)` is the carry class of the
restriction of `χ` to `Gal(L/E)`. -/
private theorem ideleClassRes_H2π_characterCarryCocycles₂
    (χ : Additive Gal(L/K) →+ AddCircle (1 : ℚ)) (x : (ideleClassRep K L).ρ.invariants)
    (y : (ideleClassRep E L).ρ.invariants)
    (hxy : (y : ideleClassRep E L) = (x : ideleClassRep K L)) :
    ideleClassRes K E L 2 (groupCohomology.H2π _ (characterCarryCocycles₂ χ _ x)) =
      groupCohomology.H2π _ (characterCarryCocycles₂
        (χ.comp (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).toAdditive) _ y) := by
  rw [ideleClassRes_apply, groupCohomology.H2π_comp_map_apply]
  refine congrArg _ (groupCohomology.cocycles₂_ext fun g h ↦ ?_)
  rw [mapCocycles₂_apply, characterCarryCocycles₂_apply, characterCarryCocycles₂_apply, map_zsmul,
    ContCohomology.characterCarry_comp, hxy]
  exact congrArg _ (Rep.mapOfMulDistribMulAction_hom_apply _ _ _ _)

variable [NumberField K] [NumberField E] [IsGalois K L] [IsGalois E L]

/-- **Restriction multiplies the invariant by the degree**: for `K ⊆ E ⊆ L`, the invariant over `E`
of the restriction of a class of `H²(Gal(L/K), C_L)` is `[E:K]` times its invariant over `K`. -/
@[simp]
theorem ideleClassInv_ideleClassRes (x : groupCohomology (ideleClassRep K L) 2) :
    ideleClassInv E L (ideleClassRes K E L 2 x) = Module.finrank K E • ideleClassInv K L x := by
  obtain ⟨m, _, χ, c, y, hy, hx⟩ := exists_ideleClassInfl_eq_H2π_characterCarryCocycles₂ K L x
  let M := CyclotomicField m L
  have : IsGalois K M :=
    IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension K L M {m}
  have : IsGalois E M :=
    IsCyclotomicExtension.isGalois_of_isGalois_of_isCyclotomicExtension E L M {m}
  have : FiniteDimensional K E := .left K E L
  have : IsScalarTower K E M := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K L M, IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply E L M]
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let ι' : M →ₐ[E] SeparableClosure E := IsSepClosed.lift
  let r : Gal(M/E) →* Gal(M/K) := AlgEquiv.restrictScalarsHom K
  let y' : (ideleClassRep E M).ρ.invariants :=
    ⟨.ofMul (ideleClassExtension E M (ideleClassExtension K E c)), fun σ ↦
      congrArg Additive.ofMul (smul_ideleClassExtension σ _)⟩
  have hyy' : (y' : ideleClassRep E M) = (y : ideleClassRep K M) := by
    rw [hy, ← ideleClassExtension_comp K E M]
    -- Both sides are the image of `c` under `C_K → C_E → C_M`.
    rfl
  rw [← ideleClassInv_ideleClassInfl (M := M), ← ideleClassRes_ideleClassInfl, hx,
    ← ideleClassInv_ideleClassInfl (K := K) (M := M), hx,
    ideleClassInv_H2π_characterCarryCocycles₂ ι χ c y hy,
    ideleClassRes_H2π_characterCarryCocycles₂ K E M _ y y' hyy']
  have hχ : (χ.comp Group.Abelianization.of.toAdditive).comp r.toAdditive =
      (χ.comp (Group.Abelianization.map r).toAdditive).comp Group.Abelianization.of.toAdditive :=
    AddMonoidHom.ext fun _ ↦ rfl
  rw [hχ, ideleClassInv_H2π_characterCarryCocycles₂ ι' _ _ y' rfl,
    globalArtinMap_ideleClassExtension ι ι' c]
  -- Transfer followed by the map of the inclusion is the `[E:K]`-th power.
  have h := Group.Abelianization.map_transferOfInjective
    (AlgEquiv.restrictScalarsHom_injective K : Function.Injective r)
    (globalArtinMap K M ι (.ofMul c)).toMul
  rw [AlgEquiv.index_range_restrictScalarsHom K E M] at h
  exact (congrArg (fun z ↦ χ (.ofMul z)) h).trans (map_nsmul χ _ _)

/-- **Restriction of the fundamental class**: the restriction to `E` of the fundamental class of
`L/K` is the fundamental class of `L/E`. -/
@[simp]
theorem ideleClassRes_ideleClassFundamentalClass :
    ideleClassRes K E L 2 (ideleClassFundamentalClass K L) = ideleClassFundamentalClass E L := by
  rw [eq_ideleClassFundamentalClass_iff, ideleClassInv_ideleClassRes,
    ideleClassInv_ideleClassFundamentalClass]
  have := FiniteDimensional.left K E L
  exact AddCircle.nsmul_coe_period_div_of_mul_eq (1 : ℚ)
    ((mul_comm _ _).trans (Module.finrank_mul_finrank K E L)) Module.finrank_pos

end TauCeti.ClassFieldTheory
