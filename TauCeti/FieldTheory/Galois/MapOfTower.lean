/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
import TauCeti.FieldTheory.Galois.FixingSubgroupModel
import TauCeti.FieldTheory.IntermediateField.FieldRange

/-!
# Finite Galois levels along a tower of extensions

Let `Ω / K` and `Ω' / L` be field extensions, with `L` an extension of `K` embedded in `Ω` over
`K`, and let `ι : Ω → Ω'` be an embedding over `L`. For a finite Galois level `M` of `Ω / K`
containing the image of `L`, the image `ι(M)` is a finite Galois level of `Ω' / L`, and conjugation
by `ι` identifies `Gal(ι(M)/L)` with the subgroup of `Gal(M/K)` fixing the image of `L`. No
algebraicity or normality of `Ω / K` or `Ω' / L` is needed, so this applies to algebraic closures
and to separable closures alike.

## Main definitions

* `FiniteGaloisIntermediateField.mapOfTower Ω' M hLM`: the level `ι(M)` of `Ω' / L`.
* `FiniteGaloisIntermediateField.equivMapOfTower Ω' M hLM`: `ι` as an isomorphism
  `M ≃ₐ[K] ι(M)`, Mathlib's `IntermediateField.equivMap`.
* `FiniteGaloisIntermediateField.mapOfTowerAutEquiv Ω' M hLM`: conjugation by `ι`, an isomorphism
  from `Gal(ι(M)/L)` onto the subgroup of `Gal(M/K)` fixing the image of `L`; it is
  `AlgEquiv.restrictScalarsAutCongr` along the inverse of `ι`.

## Main results

* `FiniteGaloisIntermediateField.mem_mapOfTower_iff`: the elements of `ι(M)`.
* `FiniteGaloisIntermediateField.mapOfTowerAutEquiv_apply_apply` and
  `FiniteGaloisIntermediateField.mapOfTowerAutEquiv_symm_apply_apply`: the conjugation acts as
  `ι⁻¹ ∘ g ∘ ι`, and its inverse as `ι ∘ h ∘ ι⁻¹`.
-/

public section
noncomputable section

namespace FiniteGaloisIntermediateField

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]

private theorem isAlgebraic_of_fieldRange_le (M : FiniteGaloisIntermediateField K Ω)
    (hLM : (IsScalarTower.toAlgHom K L Ω).fieldRange ≤ M.toIntermediateField) :
    Algebra.IsAlgebraic K L :=
  have := AlgHom.finiteDimensional_of_fieldRange_le _ hLM
  Algebra.IsAlgebraic.of_finite K L

variable (Ω' : Type*) [Field Ω'] [Algebra K Ω'] [Algebra L Ω'] [IsScalarTower K L Ω']
  [Algebra Ω Ω'] [IsScalarTower L Ω Ω'] (M : FiniteGaloisIntermediateField K Ω)
  (hLM : (IsScalarTower.toAlgHom K L Ω).fieldRange ≤ M.toIntermediateField)

/-- The embedding `ι` over `L` as an embedding over `K`. -/
private def towerAlgHom (K L Ω Ω' : Type*) [Field K] [Field L] [Field Ω] [Field Ω'] [Algebra K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Algebra K Ω'] [Algebra L Ω']
    [IsScalarTower K L Ω'] [Algebra Ω Ω'] [IsScalarTower L Ω Ω'] : Ω →ₐ[K] Ω' :=
  have : IsScalarTower K Ω Ω' := .to₁₃₄ K L Ω Ω'
  IsScalarTower.toAlgHom K Ω Ω'

/-- The image `ι(M)` as an intermediate field of `Ω' / L`: the image of `M` contains that of
`L`. -/
private def mapOfTowerField : IntermediateField L Ω' :=
  Subfield.toIntermediateField
    (M.toIntermediateField.map (towerAlgHom K L Ω Ω')).toSubfield
    fun c ↦ ⟨algebraMap L Ω c, hLM ⟨c, rfl⟩, (IsScalarTower.algebraMap_apply L Ω Ω' c).symm⟩

variable {Ω'} in
private theorem mem_mapOfTowerField_iff {y : Ω'} :
    y ∈ mapOfTowerField Ω' M hLM ↔ ∃ x ∈ M.toIntermediateField, algebraMap Ω Ω' x = y :=
  IntermediateField.mem_map _

/-- **The image `ι(M)` of a finite Galois level `M ⊇ L` of `Ω / K`** under the embedding
`ι : Ω → Ω'` over `L`, as a finite Galois level of `Ω' / L`. Its elements are described by
`FiniteGaloisIntermediateField.mem_mapOfTower_iff`. -/
def mapOfTower : FiniteGaloisIntermediateField L Ω' where
  toIntermediateField := mapOfTowerField Ω' M hLM
  finiteDimensional := by
    have : FiniteDimensional K (mapOfTowerField Ω' M hLM) :=
      (M.toIntermediateField.equivMap (towerAlgHom K L Ω Ω')).toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  isGalois := by
    have : IsGalois K (mapOfTowerField Ω' M hLM) :=
      .of_algEquiv (M.toIntermediateField.equivMap (towerAlgHom K L Ω Ω'))
    exact .tower_top_of_isGalois K L _

variable {Ω'} in
/-- The elements of `ι(M)` are the images under `ι` of the elements of `M`. -/
@[simp]
theorem mem_mapOfTower_iff {y : Ω'} :
    y ∈ (M.mapOfTower Ω' hLM).toIntermediateField ↔
      ∃ x ∈ M.toIntermediateField, algebraMap Ω Ω' x = y :=
  mem_mapOfTowerField_iff M hLM

/-- **The embedding `ι` restricted to a finite Galois level `M ⊇ L`**, an isomorphism onto the
level `ι(M)` of `Ω' / L`. It is Mathlib's `IntermediateField.equivMap` along `ι`. -/
def equivMapOfTower : M ≃ₐ[K] M.mapOfTower Ω' hLM :=
  M.toIntermediateField.equivMap (towerAlgHom K L Ω Ω')

/-- `M.equivMapOfTower Ω' hLM` is `ι` on elements. -/
@[simp]
theorem coe_equivMapOfTower_apply (x : M) :
    ((M.equivMapOfTower Ω' hLM x : M.mapOfTower Ω' hLM) : Ω') = algebraMap Ω Ω' x :=
  IntermediateField.coe_equivMap_apply _ _ x

variable {Ω'} in
/-- `(M.equivMapOfTower Ω' hLM).symm` is `ι⁻¹` on elements: `ι` carries its value at `y` back
to `y`. -/
@[simp]
theorem algebraMap_equivMapOfTower_symm_apply (y : M.mapOfTower Ω' hLM) :
    algebraMap Ω Ω' ((M.equivMapOfTower Ω' hLM).symm y : M) = y := by
  rw [← coe_equivMapOfTower_apply Ω' M hLM, AlgEquiv.apply_symm_apply]

/-- `ι` carries the image of `c ∈ L` in `M` to the image of `c` in `ι(M)`. -/
theorem equivMapOfTower_algebraMap (c : L) :
    M.equivMapOfTower Ω' hLM ⟨algebraMap L Ω c, hLM ⟨c, rfl⟩⟩ =
      algebraMap L (M.mapOfTower Ω' hLM) c :=
  Subtype.ext <| (coe_equivMapOfTower_apply Ω' M hLM _).trans
    (IsScalarTower.algebraMap_apply L Ω Ω' c).symm

/-- The image of `L` in `ι(M)`, carried back to `M` by `ι⁻¹`, is the image of `L` in `M`. -/
private theorem fieldRange_equivMapOfTower_symm_comp :
    (((M.equivMapOfTower Ω' hLM).symm : M.mapOfTower Ω' hLM →ₐ[K] M).comp
        (IsScalarTower.toAlgHom K L (M.mapOfTower Ω' hLM))).fieldRange =
      IntermediateField.restrict hLM := by
  -- the composite sends `c ∈ L` to the image of `c` in `M`
  have h (c : L) : ((M.equivMapOfTower Ω' hLM).symm : M.mapOfTower Ω' hLM →ₐ[K] M)
      (IsScalarTower.toAlgHom K L (M.mapOfTower Ω' hLM) c) =
        ⟨algebraMap L Ω c, hLM ⟨c, rfl⟩⟩ := by
    rw [IsScalarTower.coe_toAlgHom', ← equivMapOfTower_algebraMap,
      AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  ext x
  simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, h, IntermediateField.mem_restrict]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩

/-- **Conjugation by `ι`**: the automorphisms of `ι(M)` over `L` correspond to the automorphisms
of `M` over `K` fixing the image of `L`, by `g ↦ ι⁻¹ ∘ g ∘ ι`
(`FiniteGaloisIntermediateField.mapOfTowerAutEquiv_apply_apply`). It is
`AlgEquiv.restrictScalarsAutCongr` along `ι⁻¹ : ι(M) ≃ₐ[K] M`. -/
def mapOfTowerAutEquiv :
    (M.mapOfTower Ω' hLM ≃ₐ[L] M.mapOfTower Ω' hLM) ≃*
      (IntermediateField.restrict hLM).fixingSubgroup :=
  have := isAlgebraic_of_fieldRange_le M hLM
  ((M.equivMapOfTower Ω' hLM).symm.restrictScalarsAutCongr L).toMulEquiv.trans
    (MulEquiv.subgroupCongr
      (congrArg IntermediateField.fixingSubgroup
        (fieldRange_equivMapOfTower_symm_comp Ω' M hLM)))

variable {Ω'} in
/-- `M.mapOfTowerAutEquiv Ω' hLM g` acts on `M` as `ι⁻¹ ∘ g ∘ ι`. -/
@[simp]
theorem mapOfTowerAutEquiv_apply_apply
    (g : M.mapOfTower Ω' hLM ≃ₐ[L] M.mapOfTower Ω' hLM) (x : M) :
    (M.mapOfTowerAutEquiv Ω' hLM g : M ≃ₐ[K] M) x =
      (M.equivMapOfTower Ω' hLM).symm (g (M.equivMapOfTower Ω' hLM x)) := by
  have := isAlgebraic_of_fieldRange_le M hLM
  rw [mapOfTowerAutEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
  exact AlgEquiv.restrictScalarsAutCongr_apply_apply L (M.equivMapOfTower Ω' hLM).symm g x

variable {Ω'} in
/-- `ι` intertwines `M.mapOfTowerAutEquiv Ω' hLM g` with `g`. -/
theorem equivMapOfTower_mapOfTowerAutEquiv_apply
    (g : M.mapOfTower Ω' hLM ≃ₐ[L] M.mapOfTower Ω' hLM) (x : M) :
    M.equivMapOfTower Ω' hLM ((M.mapOfTowerAutEquiv Ω' hLM g : M ≃ₐ[K] M) x) =
      g (M.equivMapOfTower Ω' hLM x) := by
  rw [mapOfTowerAutEquiv_apply_apply, AlgEquiv.apply_symm_apply]

variable {Ω'} in
/-- `(M.mapOfTowerAutEquiv Ω' hLM).symm h` acts on `ι(M)` as `ι ∘ h ∘ ι⁻¹`. -/
@[simp]
theorem mapOfTowerAutEquiv_symm_apply_apply
    (h : (IntermediateField.restrict hLM).fixingSubgroup) (y : M.mapOfTower Ω' hLM) :
    (M.mapOfTowerAutEquiv Ω' hLM).symm h y =
      M.equivMapOfTower Ω' hLM
        ((h : M ≃ₐ[K] M) ((M.equivMapOfTower Ω' hLM).symm y)) := by
  obtain ⟨g, rfl⟩ := (M.mapOfTowerAutEquiv Ω' hLM).surjective h
  rw [MulEquiv.symm_apply_apply, equivMapOfTower_mapOfTowerAutEquiv_apply,
    AlgEquiv.apply_symm_apply]

end FiniteGaloisIntermediateField
