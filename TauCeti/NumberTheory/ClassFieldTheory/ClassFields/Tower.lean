/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
public import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.TransitionKernel
import Mathlib.RingTheory.IntegralDomain
import TauCeti.NumberTheory.NumberField.Embeddings

/-!
# Relative Galois groups, degrees, and norms in ray class field towers

Let `K` be a number field and `𝔪 ∣ 𝔫` moduli of `K`. By `rayClassField_mono`, the ray class field
`rayClassField 𝔪` is a subextension of `rayClassField 𝔫`; in particular the Hilbert class field
`hilbertClassField K = rayClassField (Modulus.one K)` lies in every ray class field.

This file reads the relative Galois theory of `rayClassField 𝔫 / rayClassField 𝔪` and of
`rayClassField 𝔪 / hilbertClassField K` off tower compatibility of the global Artin map:

* By tower compatibility of `rayClassArtinMap` (`restrictNormalHom_rayClassArtinMap` in
  `Global.AdmissibleModulus.Reciprocity`), restriction
  `Gal(rayClassField 𝔫 / K) →* Gal(rayClassField 𝔪 / K)` corresponds under `rayClassArtinEquiv` to
  the transition map `classMap h : Cl_𝔫 →* Cl_𝔪` (`restrictNormalHom_rayClassArtinEquiv`), and
  restriction to `hilbertClassField K` corresponds to `rayClassToClassGroup 𝔪`
  (`restrictNormalHom_hilbertClassField_rayClassArtinEquiv`).
* Restricting scalars identifies `Gal(rayClassField 𝔫 / rayClassField 𝔪)` with the kernel of
  restriction to `rayClassField 𝔪`, yielding the canonical relative Artin isomorphisms
  `kerClassMapArtinEquiv : (classMap h).ker ≃* Gal(rayClassField 𝔫 / rayClassField 𝔪)` and
  `kerRayClassToClassGroupArtinEquiv : (rayClassToClassGroup 𝔪).ker ≃*
  Gal(rayClassField 𝔪 / hilbertClassField K)`. When `𝔪.infinitePart = ∅`, composing with
  `residueUnitsQuotientEquivKerRayClassToClassGroup` gives the residue-unit quotient presentation
  `residueUnitsQuotientArtinEquiv` of `Gal(rayClassField 𝔪 / hilbertClassField K)`.
  For every modulus `𝔪`, each element of this group fixes the Hilbert class field embedded by
  inclusion (`algEquiv_apply_inclusion_hilbertClassField`). At a prime modulus this group is
  cyclic (`isCyclic_hilbertClassField_rayClassField`).
* Likewise, when `𝔫.infinitePart = ∅`, the residue units modulo `𝔫.finitePart` congruent to one
  modulo `𝔪.finitePart`, modulo the image of `(𝓞 K)ˣ`, are isomorphic to
  `Gal(rayClassField 𝔫 / rayClassField 𝔪)` through their Artin symbols
  (`kerFiniteUnitsMapQuotientArtinEquiv`).
* Consequently `[rayClassField 𝔫 : rayClassField 𝔪] = #(classMap h).ker`
  (`finrank_rayClassField_rayClassField`), `[rayClassField 𝔪 : hilbertClassField K]` satisfies the
  relative ray class degree formula (`finrank_hilbertClassField_rayClassField_mul_index`),
  degrees over `K` factor for arbitrary embeddings
  (`classNumber_mul_finrank_hilbertClassField_rayClassField`, `finrank_rayClassField_mul_card`),
  and the relative field norm is the product of Galois conjugates indexed by these kernels or
  residue-unit quotients (`algebraMap_norm_rayClassField`,
  `algebraMap_norm_rayClassField_of_infinitePart_eq_empty`,
  `algebraMap_norm_hilbertClassField_rayClassField`,
  `algebraMap_norm_hilbertClassField_of_infinitePart_eq_empty`).

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§5–7.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-! ### Restriction compatibility between ray class fields -/

/-- **Restriction between ray class fields is the transition map on ray class groups**: for
`h : 𝔪 ∣ 𝔫`, restricting `rayClassArtinEquiv 𝔫 x` to `rayClassField 𝔪` gives
`rayClassArtinEquiv 𝔪 (classMap h x)`. -/
theorem restrictNormalHom_rayClassArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (x : RayClassGroup 𝔫) :
    AlgEquiv.restrictNormalHom (rayClassField 𝔪) (rayClassArtinEquiv 𝔫 x) =
      rayClassArtinEquiv 𝔪 (classMap h x) := by
  rw [rayClassArtinEquiv_apply, rayClassArtinEquiv_apply]
  exact restrictNormalHom_rayClassArtinMap (rayClassField 𝔪) h
    (isAdmissibleModulus_rayClassField 𝔪) (isAdmissibleModulus_rayClassField 𝔫) x

/-- **Restriction between ray class fields along their inclusion is the transition map**: for
`h : 𝔪 ∣ 𝔫`, restricting `rayClassArtinEquiv 𝔫 x` along the inclusion
`rayClassField 𝔪 ≤ rayClassField 𝔫` gives `rayClassArtinEquiv 𝔪 (classMap h x)`. This is
`restrictNormalHom_rayClassArtinEquiv` without a chosen scalar tower. -/
theorem restrictNormalHom_inclusion_rayClassArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (x : RayClassGroup 𝔫) :
    (IntermediateField.inclusion (rayClassField_mono h)).restrictNormalHom
        (rayClassArtinEquiv 𝔫 x) =
      rayClassArtinEquiv 𝔪 (classMap h x) := by
  -- Make the inclusion the algebra map of a scalar tower, whose `IsScalarTower.toAlgHom` is the
  -- inclusion itself.
  let := (IntermediateField.inclusion (rayClassField_mono h)).toAlgebra
  have : IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← restrictNormalHom_rayClassArtinEquiv h, ← AlgHom.restrictNormalHom_toAlgHom]
  rfl

/-- **Restriction from a ray class field to the Hilbert class field** sends the Artin symbol of a
ray class `x` to the Hilbert-class Artin symbol of its ordinary ideal class
`rayClassToClassGroup 𝔪 x`. -/
theorem restrictNormalHom_hilbertClassField_rayClassArtinEquiv (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (x : RayClassGroup 𝔪) :
    AlgEquiv.restrictNormalHom (hilbertClassField K) (rayClassArtinEquiv 𝔪 x) =
      hilbertClassArtinEquiv K (rayClassToClassGroup 𝔪 x) := by
  rw [restrictNormalHom_rayClassArtinEquiv (Modulus.one_dvd 𝔪),
    rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hilbertClassArtinEquiv_oneEquivClassGroup]

/-! ### Relative Galois groups in ray class field towers -/

/-- **Relative reciprocity for a pair of ray class fields**: for `h : 𝔪 ∣ 𝔫`, the Artin map of
`rayClassField 𝔫` identifies `(classMap h).ker` with the relative Galois group
`Gal(rayClassField 𝔫 / rayClassField 𝔪)`. This is `MonoidHom.kerEquivOfRestrictNormalHom` for the
restriction square `restrictNormalHom_rayClassArtinEquiv`. -/
def kerClassMapArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] :
    (classMap h).ker ≃* Gal(rayClassField 𝔫/rayClassField 𝔪) :=
  (classMap h).kerEquivOfRestrictNormalHom (rayClassArtinEquiv 𝔫) (rayClassArtinEquiv 𝔪)
    (rayClassArtinEquiv 𝔪).injective (restrictNormalHom_rayClassArtinEquiv h)

/-- Restricting scalars of `kerClassMapArtinEquiv h x` to `K` recovers `rayClassArtinEquiv 𝔫 x`. -/
@[simp]
theorem restrictScalars_kerClassMapArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (x : (classMap h).ker) :
    (kerClassMapArtinEquiv h x).restrictScalars K = rayClassArtinEquiv 𝔫 x :=
  MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom _ _ _ _ _ x

/-- Pointwise evaluation of `kerClassMapArtinEquiv` agrees with `rayClassArtinEquiv 𝔫`. -/
@[simp]
theorem kerClassMapArtinEquiv_apply {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (x : (classMap h).ker)
    (y : rayClassField 𝔫) : kerClassMapArtinEquiv h x y = rayClassArtinEquiv 𝔫 x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerClassMapArtinEquiv]

/-- **Relative reciprocity over the Hilbert class field**: the Artin map of `rayClassField 𝔪`
identifies `(rayClassToClassGroup 𝔪).ker` with `Gal(rayClassField 𝔪 / hilbertClassField K)`. -/
def kerRayClassToClassGroupArtinEquiv (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] :
    (rayClassToClassGroup 𝔪).ker ≃* Gal(rayClassField 𝔪/hilbertClassField K) :=
  (MulEquiv.subgroupCongr (ker_rayClassToClassGroup_eq_ker_classMap_one_dvd 𝔪)).trans
    (kerClassMapArtinEquiv (Modulus.one_dvd 𝔪))

/-- Restricting scalars of `kerRayClassToClassGroupArtinEquiv 𝔪 x` to `K` recovers
`rayClassArtinEquiv 𝔪 x`. -/
@[simp]
theorem restrictScalars_kerRayClassToClassGroupArtinEquiv (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (x : (rayClassToClassGroup 𝔪).ker) :
    (kerRayClassToClassGroupArtinEquiv 𝔪 x).restrictScalars K = rayClassArtinEquiv 𝔪 x := by
  rw [kerRayClassToClassGroupArtinEquiv, MulEquiv.trans_apply,
    restrictScalars_kerClassMapArtinEquiv, MulEquiv.subgroupCongr_apply]

/-- Pointwise evaluation of `kerRayClassToClassGroupArtinEquiv` agrees with
`rayClassArtinEquiv 𝔪`. -/
@[simp]
theorem kerRayClassToClassGroupArtinEquiv_apply (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (x : (rayClassToClassGroup 𝔪).ker) (y : rayClassField 𝔪) :
    kerRayClassToClassGroupArtinEquiv 𝔪 x y = rayClassArtinEquiv 𝔪 x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerRayClassToClassGroupArtinEquiv]

/-- Every automorphism of `rayClassField 𝔪` over `hilbertClassField K`, for any tower structure,
fixes the Hilbert class field embedded in `rayClassField 𝔪` by inclusion. -/
theorem algEquiv_apply_inclusion_hilbertClassField (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (σ : Gal(rayClassField 𝔪/hilbertClassField K)) (h : hilbertClassField K) :
    σ (IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪) h) =
      IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪) h := by
  -- The algebra structure is a `K`-embedding of `H_K`, which is normal over `K`, so it has the
  -- same image as the inclusion.
  obtain ⟨h', hh'⟩ : (h : SeparableClosure K) ∈ ((rayClassField 𝔪).val.comp
      (IsScalarTower.toAlgHom K (hilbertClassField K) (rayClassField 𝔪))).fieldRange := by
    rw [AlgHom.fieldRange_of_normal]
    exact h.property
  have hinc : IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪) h =
      algebraMap (hilbertClassField K) (rayClassField 𝔪) h' := by
    apply Subtype.ext
    simp [← hh']
  rw [hinc, AlgEquiv.commutes]

/-- **Residue-unit reciprocity over the Hilbert class field**: when `𝔪.infinitePart = ∅`, the
quotient of `(𝓞 K ⧸ 𝔪.finitePart)ˣ` by the image of `(𝓞 K)ˣ` maps isomorphically onto
`Gal(rayClassField 𝔪 / hilbertClassField K)`. -/
def residueUnitsQuotientArtinEquiv {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] :
    (𝓞 K ⧸ 𝔪.finitePart)ˣ ⧸
        (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).range ≃*
      Gal(rayClassField 𝔪/hilbertClassField K) :=
  (residueUnitsQuotientEquivKerRayClassToClassGroup h).trans
    (kerRayClassToClassGroupArtinEquiv 𝔪)

/-- Restricting scalars of `residueUnitsQuotientArtinEquiv h u` to `K` gives
`rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u)`. -/
@[simp]
theorem restrictScalars_residueUnitsQuotientArtinEquiv_mk {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) :
    (residueUnitsQuotientArtinEquiv h u).restrictScalars K =
      rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u) := by
  rw [residueUnitsQuotientArtinEquiv, MulEquiv.trans_apply,
    restrictScalars_kerRayClassToClassGroupArtinEquiv,
    coe_residueUnitsQuotientEquivKerRayClassToClassGroup_mk]

/-- Pointwise evaluation of `residueUnitsQuotientArtinEquiv` on the coset of `u` agrees with
`rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u)`. -/
@[simp]
theorem residueUnitsQuotientArtinEquiv_mk_apply {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
    (u : (𝓞 K ⧸ 𝔪.finitePart)ˣ) (y : rayClassField 𝔪) :
    residueUnitsQuotientArtinEquiv h u y = rayClassArtinEquiv 𝔪 (residueRayClass 𝔪 u) y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_residueUnitsQuotientArtinEquiv_mk]

/-- The ray extension of a purely finite prime modulus over the Hilbert class field is cyclic.
This follows from reciprocity on the quotient of the cyclic residue-unit group by global units. -/
theorem isCyclic_hilbertClassField_rayClassField {𝔪 : Modulus K}
    (hprime : 𝔪.finitePart.IsPrime) (hempty : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] :
    IsCyclic Gal(rayClassField 𝔪/hilbertClassField K) := by
  have : 𝔪.finitePart.IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime 𝔪.finitePart_ne_bot hprime
  let _ := Ideal.Quotient.field 𝔪.finitePart
  exact isCyclic_of_surjective
    ((residueUnitsQuotientArtinEquiv hempty).toMonoidHom.comp (QuotientGroup.mk' _))
    ((residueUnitsQuotientArtinEquiv hempty).surjective.comp (QuotientGroup.mk'_surjective _))

/-! ### Relative Galois groups as residue units congruent to one -/

/-- **The relative Artin map of residue units congruent to one**: for `𝔪 ∣ 𝔫`, a residue unit
modulo `𝔫.finitePart` reducing to one modulo `𝔪.finitePart` acts on `rayClassField 𝔫` over
`rayClassField 𝔪` as the Artin symbol of its residue ray class. -/
def kerFiniteUnitsMapArtinHom {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] :
    (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker →* Gal(rayClassField 𝔫/rayClassField 𝔪) :=
  (kerClassMapArtinEquiv h).toMonoidHom.comp
    (((residueRayClass 𝔫).comp (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker.subtype).codRestrict
      _ fun u ↦ by
        rw [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.mem_ker,
          classMap_residueRayClass, MonoidHom.mem_ker.mp u.property, map_one])

/-- Restricting scalars of `kerFiniteUnitsMapArtinHom h u` to `K` gives the Artin symbol
`rayClassArtinEquiv 𝔫 (residueRayClass 𝔫 u)`. -/
@[simp]
theorem restrictScalars_kerFiniteUnitsMapArtinHom {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)]
    (u : (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker) :
    (kerFiniteUnitsMapArtinHom h u).restrictScalars K =
      rayClassArtinEquiv 𝔫 (residueRayClass 𝔫 u) :=
  restrictScalars_kerClassMapArtinEquiv h _

/-- Pointwise evaluation of `kerFiniteUnitsMapArtinHom h u` is the Artin symbol of the residue ray
class of `u`. -/
@[simp]
theorem kerFiniteUnitsMapArtinHom_apply {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)]
    (u : (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker) (y : rayClassField 𝔫) :
    kerFiniteUnitsMapArtinHom h u y = rayClassArtinEquiv 𝔫 (residueRayClass 𝔫 u) y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerFiniteUnitsMapArtinHom]

/-- When `𝔪 ∣ 𝔫` have the same real places, every automorphism of `rayClassField 𝔫` over
`rayClassField 𝔪` is the Artin symbol of a residue unit congruent to one modulo `𝔪.finitePart`. -/
theorem kerFiniteUnitsMapArtinHom_surjective {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart) [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] :
    Function.Surjective (kerFiniteUnitsMapArtinHom h) := by
  intro σ
  obtain ⟨x, rfl⟩ := (kerClassMapArtinEquiv h).surjective σ
  obtain ⟨u, hu, hux⟩ := (ker_classMap_eq_map_residueRayClass h hinf).le x.property
  exact ⟨⟨u, hu⟩, congrArg (kerClassMapArtinEquiv h) (Subtype.ext hux)⟩

/-- **The kernel of the relative Artin map of residue units is the image of the global units**,
when `𝔫.infinitePart = ∅`. -/
theorem ker_kerFiniteUnitsMapArtinHom {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (h𝔫 : 𝔫.infinitePart = ∅) [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] :
    (kerFiniteUnitsMapArtinHom h).ker =
      (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart)).range.subgroupOf
        (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← ker_residueRayClass_of_infinitePart_eq_empty h𝔫,
    MonoidHom.mem_ker, ← (rayClassArtinEquiv 𝔫).map_eq_one_iff,
    ← restrictScalars_kerFiniteUnitsMapArtinHom h, ← AlgEquiv.restrictScalarsHom_apply]
  exact (map_eq_one_iff _ (AlgEquiv.restrictScalarsHom_injective K)).symm

/-- **Relative reciprocity for purely finite ray class fields**: for `𝔪 ∣ 𝔫` with
`𝔫.infinitePart = ∅`, the residue units modulo `𝔫.finitePart` congruent to one modulo
`𝔪.finitePart`, modulo the image of the global units, are isomorphic to
`Gal(rayClassField 𝔫 / rayClassField 𝔪)` through their Artin symbols. -/
def kerFiniteUnitsMapQuotientArtinEquiv {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (h𝔫 : 𝔫.infinitePart = ∅) [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] :
    (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker ⧸
        (Units.map (Ideal.Quotient.mk 𝔫.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart)).range.subgroupOf
          (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker ≃*
      Gal(rayClassField 𝔫/rayClassField 𝔪) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_kerFiniteUnitsMapArtinHom h h𝔫).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      (kerFiniteUnitsMapArtinHom_surjective h (h𝔫 ▸ Finset.empty_subset _)))

/-- `kerFiniteUnitsMapQuotientArtinEquiv` sends the coset of `u` to `kerFiniteUnitsMapArtinHom h u`.
-/
@[simp]
theorem kerFiniteUnitsMapQuotientArtinEquiv_mk {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (h𝔫 : 𝔫.infinitePart = ∅) [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)]
    (u : (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker) :
    kerFiniteUnitsMapQuotientArtinEquiv h h𝔫 u = kerFiniteUnitsMapArtinHom h u :=
  (rfl)

/-! ### Relative degrees and Galois norms -/

section RelativeDegreesAndNorms

private theorem isGalois_rayClassField_of_tower (M : Type*) [Field M] [Algebra K M]
    {𝔫 : Modulus K} [Algebra M (rayClassField 𝔫)] [IsScalarTower K M (rayClassField 𝔫)] :
    IsGalois M (rayClassField 𝔫) :=
  IsGalois.tower_top_of_isGalois K M (rayClassField 𝔫)

private theorem finiteDimensional_rayClassField_of_tower (M : Type*) [Field M] [Algebra K M]
    {𝔫 : Modulus K} [Algebra M (rayClassField 𝔫)] [IsScalarTower K M (rayClassField 𝔫)] :
    FiniteDimensional M (rayClassField 𝔫) :=
  FiniteDimensional.right K M (rayClassField 𝔫)

/-- For any `rayClassField 𝔪`-vector space structure on `rayClassField 𝔫`,
`[rayClassField 𝔫 : rayClassField 𝔪] * #Cl_𝔪 = #Cl_𝔫`. -/
theorem finrank_rayClassField_mul_card (𝔪 𝔫 : Modulus K)
    [Module (rayClassField 𝔪) (rayClassField 𝔫)] :
    Module.finrank (rayClassField 𝔪) (rayClassField 𝔫) * Nat.card (RayClassGroup 𝔪) =
      Nat.card (RayClassGroup 𝔫) := by
  rw [← finrank_rayClassField 𝔪, ← finrank_rayClassField 𝔫, mul_comm,
    Module.finrank_mul_finrank_of_numberField K (rayClassField 𝔪) (rayClassField 𝔫)]

/-- **Relative degree of ray class fields**: for `h : 𝔪 ∣ 𝔫`,
`[rayClassField 𝔫 : rayClassField 𝔪] = #(classMap h).ker`.
The formula holds for every module structure, in particular for every embedding of the lower
field into the upper field. -/
theorem finrank_rayClassField_rayClassField {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Module (rayClassField 𝔪) (rayClassField 𝔫)] :
    Module.finrank (rayClassField 𝔪) (rayClassField 𝔫) = Nat.card (classMap h).ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := RayClassGroup 𝔪))
  rw [finrank_rayClassField_mul_card,
    Subgroup.card_ker_mul_card_of_surjective (classMap_surjective h)]

/-- **Degree of a ray class field over the Hilbert class field**:
`[rayClassField 𝔪 : hilbertClassField K] = #(rayClassToClassGroup 𝔪).ker`. -/
theorem finrank_hilbertClassField_rayClassField (𝔪 : Modulus K)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    Module.finrank (hilbertClassField K) (rayClassField 𝔪) =
      Nat.card (rayClassToClassGroup 𝔪).ker := by
  rw [finrank_rayClassField_rayClassField (Modulus.one_dvd 𝔪),
    ker_rayClassToClassGroup_eq_ker_classMap_one_dvd]

/-- The degree of a ray class field over `K` factors through the Hilbert class field:
`classNumber K * [rayClassField 𝔪 : hilbertClassField K] = [rayClassField 𝔪 : K]`. -/
theorem classNumber_mul_finrank_hilbertClassField_rayClassField (𝔪 : Modulus K)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    classNumber K * Module.finrank (hilbertClassField K) (rayClassField 𝔪) =
      Module.finrank K (rayClassField 𝔪) := by
  rw [← finrank_hilbertClassField K,
    Module.finrank_mul_finrank_of_numberField K (hilbertClassField K) (rayClassField 𝔪)]

/-- **Relative ray class degree formula** over the Hilbert class field:
`[rayClassField 𝔪 : hilbertClassField K] * [(𝓞 K)ˣ : unitsCongruenceSubgroup 𝔪] =
#(𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ #𝔪.infinitePart`. -/
theorem finrank_hilbertClassField_rayClassField_mul_index (𝔪 : Modulus K)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    Module.finrank (hilbertClassField K) (rayClassField 𝔪) * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ * 2 ^ 𝔪.infinitePart.card := by
  rw [finrank_hilbertClassField_rayClassField, card_ker_rayClassToClassGroup_mul_index]

/-- Purely finite specialization of `finrank_hilbertClassField_rayClassField_mul_index`. -/
theorem finrank_hilbertClassField_rayClassField_mul_index_of_infinitePart_eq_empty
    {𝔪 : Modulus K} (h : 𝔪.infinitePart = ∅)
    [Module (hilbertClassField K) (rayClassField 𝔪)] :
    Module.finrank (hilbertClassField K) (rayClassField 𝔪) * (unitsCongruenceSubgroup 𝔪).index =
      Nat.card (𝓞 K ⧸ 𝔪.finitePart)ˣ := by
  rw [finrank_hilbertClassField_rayClassField,
    card_ker_rayClassToClassGroup_mul_index_of_infinitePart_eq_empty h]

/-- **Norm in a ray class field tower as a product over `(classMap h).ker`.** -/
theorem algebraMap_norm_rayClassField {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (y : rayClassField 𝔫) :
    algebraMap (rayClassField 𝔪) (rayClassField 𝔫) (Algebra.norm (rayClassField 𝔪) y) =
      ∏ᶠ x : (classMap h).ker, rayClassArtinEquiv 𝔫 x y := by
  classical
  have := isGalois_rayClassField_of_tower (K := K) (rayClassField 𝔪) (𝔫 := 𝔫)
  have := finiteDimensional_rayClassField_of_tower (K := K) (rayClassField 𝔪) (𝔫 := 𝔫)
  rw [Algebra.norm_eq_prod_automorphisms, ← finprod_eq_prod_of_fintype,
    ← finprod_comp_equiv (kerClassMapArtinEquiv h).toEquiv]
  simp

/-- **Norm in a purely finite ray class field tower as a product over residue units**: for
`𝔪 ∣ 𝔫` with `𝔫.infinitePart = ∅`, the norm from `rayClassField 𝔫` to `rayClassField 𝔪` is the
product of the conjugates by the residue units modulo `𝔫.finitePart` congruent to one modulo
`𝔪.finitePart`, taken modulo the image of the global units. -/
theorem algebraMap_norm_rayClassField_of_infinitePart_eq_empty {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (h𝔫 : 𝔫.infinitePart = ∅) [Algebra (rayClassField 𝔪) (rayClassField 𝔫)]
    [IsScalarTower K (rayClassField 𝔪) (rayClassField 𝔫)] (y : rayClassField 𝔫) :
    algebraMap (rayClassField 𝔪) (rayClassField 𝔫) (Algebra.norm (rayClassField 𝔪) y) =
      ∏ᶠ g : (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker ⧸
          (Units.map (Ideal.Quotient.mk 𝔫.finitePart :
            𝓞 K →* 𝓞 K ⧸ 𝔫.finitePart)).range.subgroupOf
            (finiteUnitsMap (Modulus.dvd_iff.mp h).1).ker,
        kerFiniteUnitsMapQuotientArtinEquiv h h𝔫 g y := by
  rw [algebraMap_norm_rayClassField h, ← finprod_comp_equiv
    ((kerFiniteUnitsMapQuotientArtinEquiv h h𝔫).trans (kerClassMapArtinEquiv h).symm).toEquiv]
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulEquiv.trans_apply,
    ← kerClassMapArtinEquiv_apply, MulEquiv.apply_symm_apply]

/-- **Norm from a ray class field to the Hilbert class field** as a product over
`(rayClassToClassGroup 𝔪).ker`. -/
theorem algebraMap_norm_hilbertClassField_rayClassField (𝔪 : Modulus K)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (y : rayClassField 𝔪) :
    algebraMap (hilbertClassField K) (rayClassField 𝔪) (Algebra.norm (hilbertClassField K) y) =
      ∏ᶠ x : (rayClassToClassGroup 𝔪).ker, rayClassArtinEquiv 𝔪 x y := by
  rw [algebraMap_norm_rayClassField (Modulus.one_dvd 𝔪),
    ← finprod_comp_equiv (MulEquiv.subgroupCongr
      (ker_rayClassToClassGroup_eq_ker_classMap_one_dvd 𝔪)).toEquiv]
  simp

/-- **Norm from a purely finite ray class field to the Hilbert class field** as a product over the
quotient of `(𝓞 K ⧸ 𝔪.finitePart)ˣ` by the image of `(𝓞 K)ˣ`. -/
theorem algebraMap_norm_hilbertClassField_of_infinitePart_eq_empty {𝔪 : Modulus K}
    (h : 𝔪.infinitePart = ∅)
    [Algebra (hilbertClassField K) (rayClassField 𝔪)]
    [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)] (y : rayClassField 𝔪) :
    algebraMap (hilbertClassField K) (rayClassField 𝔪) (Algebra.norm (hilbertClassField K) y) =
      ∏ᶠ g : (𝓞 K ⧸ 𝔪.finitePart)ˣ ⧸
        (Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 K →* 𝓞 K ⧸ 𝔪.finitePart)).range,
          residueUnitsQuotientArtinEquiv h g y := by
  rw [algebraMap_norm_hilbertClassField_rayClassField 𝔪,
    ← finprod_comp_equiv (residueUnitsQuotientEquivKerRayClassToClassGroup h).toEquiv]
  simp [residueUnitsQuotientArtinEquiv]

end RelativeDegreesAndNorms

end TauCeti.ClassFieldTheory
