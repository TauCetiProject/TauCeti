/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField

/-!
# The subgroups of the global Weil group attached to intermediate fields

Let `K` be a number field with separable closure `Kˢ` and global Weil group `W_K`. For an
intermediate field `E` of `Kˢ/K` let `W_E ⊆ W_K` be the inverse image of `Gal(Kˢ/E)`. For a finite
extension it is an open subgroup of index `[E : K]`. For a finite Galois extension `L/K` it is the
inverse image of `C_L` under `W_K → W_{L/K}`.

## Main definitions

* `IntermediateField.globalWeilSubgroup E`: the subgroup `W_E` of `W_K`.

## Main results

* `IntermediateField.globalWeilSubgroup_bot`, `IntermediateField.globalWeilSubgroup_sup`,
  `IntermediateField.globalWeilSubgroup_antitone`: the dependence on `E`.
* `AlgHom.globalWeilSubgroup_fieldRange_le_comp`: `W_M ⊆ W_L` for `L → M → Kˢ`.
* `IntermediateField.isOpen_globalWeilSubgroup`, `IntermediateField.index_globalWeilSubgroup`: `W_E`
  is open if `E/K` is finite, and its index is `[E : K]`.
* `AlgHom.mem_globalWeilSubgroup_fieldRange_iff`: `W_L` consists of the elements whose image in
  `W_{L/K}` lies over `1 ∈ Gal(L/K)`.
* `AlgHom.map_globalWeilToRelative_globalWeilSubgroup`: the image of `W_L` in `W_{M/K}`.
* `AlgHom.comap_globalWeilToRelative_range_relativeGlobalWeilInclusion`: for `E ⊆ L`, the subgroup
  `W_E` is the inverse image of `W_{L/E} ⊆ W_{L/K}`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-! ### The subgroups of intermediate fields -/

namespace IntermediateField

variable (E F : IntermediateField K (SeparableClosure K))

/-- The subgroup `W_E` of the global Weil group `W_K` for an intermediate field `E` of `Kˢ/K`: the
inverse image of `Gal(Kˢ/E)`. -/
def globalWeilSubgroup : Subgroup (GlobalWeilGroup K) :=
  E.fixingSubgroup.comap (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K)

variable {E} in
/-- An element of `W_K` lies in `W_E` exactly when its image in the absolute Galois group fixes
`E`. -/
@[simp]
theorem mem_globalWeilSubgroup_iff {w : GlobalWeilGroup K} :
    w ∈ E.globalWeilSubgroup ↔ globalWeilToAbsolute K w ∈ E.fixingSubgroup :=
  Iff.rfl

variable (K) in
/-- For `E = K` the subgroup `W_E` is `W_K`. -/
@[simp]
theorem globalWeilSubgroup_bot :
    (⊥ : IntermediateField K (SeparableClosure K)).globalWeilSubgroup = ⊤ := by
  rw [globalWeilSubgroup, fixingSubgroup_bot, Subgroup.comap_top]

/-- The subgroup of a compositum is the intersection of the subgroups. -/
theorem globalWeilSubgroup_sup :
    (E ⊔ F).globalWeilSubgroup = E.globalWeilSubgroup ⊓ F.globalWeilSubgroup := by
  simp only [globalWeilSubgroup, fixingSubgroup_sup, Subgroup.comap_inf]

variable (K) in
/-- A larger field has a smaller subgroup. -/
theorem globalWeilSubgroup_antitone : Antitone (globalWeilSubgroup (K := K)) := fun _ _ h ↦
  Subgroup.comap_mono (fixingSubgroup_le h)

/-- For a normal extension `E/K` the subgroup `W_E` is normal in `W_K`. -/
instance normal_globalWeilSubgroup [Normal K E] : E.globalWeilSubgroup.Normal :=
  E.fixingSubgroup_normal.comap _

/-- For a finite extension `E/K` the subgroup `W_E` is open in `W_K`. -/
theorem isOpen_globalWeilSubgroup [FiniteDimensional K E] :
    IsOpen (E.globalWeilSubgroup : Set (GlobalWeilGroup K)) :=
  E.fixingSubgroup_isOpen.preimage (globalWeilToAbsolute K).continuous

/-- The index of `W_E` in `W_K` is the degree `[E : K]`. Both are `0` if the extension `E/K` is
infinite. -/
theorem index_globalWeilSubgroup : E.globalWeilSubgroup.index = Module.finrank K E := by
  have hfin (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F] :
      F.globalWeilSubgroup.index = Module.finrank K F :=
    (Subgroup.index_comap_of_denseRange (denseRange_globalWeilToAbsolute K)
      F.fixingSubgroup_isOpen).trans (finrank_eq_fixingSubgroup_index _ F).symm
  by_cases hE : FiniteDimensional K E
  · exact hfin E
  · -- `E` has finite subextensions of arbitrarily large degree.
    rw [Module.finrank_of_not_finite hE]
    by_contra h0
    obtain ⟨F, _, hF⟩ :=
      exists_lt_finrank_of_infinite_dimensional hE E.globalWeilSubgroup.index
    have e := (liftAlgEquiv F).toLinearEquiv
    have : FiniteDimensional K (lift F) := e.finiteDimensional
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) <| Subgroup.index_dvd_of_le <|
      globalWeilSubgroup_antitone K (lift_le F)
    rw [hfin, ← e.finrank_eq] at hle
    exact hF.not_ge hle

/-- For a finite extension `E/K` the subgroup `W_E` has finite index in `W_K`. -/
instance finiteIndex_globalWeilSubgroup [FiniteDimensional K E] :
    E.globalWeilSubgroup.FiniteIndex :=
  ⟨by rw [index_globalWeilSubgroup]; exact Module.finrank_pos.ne'⟩

end IntermediateField

/-! ### The subgroups of embedded extensions -/

namespace AlgHom

/-- For `L → M → Kˢ` the subgroup `W_M` is contained in `W_L`. -/
theorem globalWeilSubgroup_fieldRange_le_comp {L M : Type*} [Field L] [Field M]
    [Algebra K L] [Algebra K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M) :
    ι.fieldRange.globalWeilSubgroup ≤ (ι.comp j).fieldRange.globalWeilSubgroup :=
  IntermediateField.globalWeilSubgroup_antitone K (AlgHom.range_comp_le_range j ι)

/-- For a finite extension `L/K` the subgroup `W_L` has finite index in `W_K`. -/
instance finiteIndex_globalWeilSubgroup_fieldRange {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange.globalWeilSubgroup.FiniteIndex :=
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  ι.fieldRange.finiteIndex_globalWeilSubgroup

/-- An element of `W_K` lies in `W_L` exactly when its image in `W_{L/K}` lies over
`1 ∈ Gal(L/K)`. -/
theorem mem_globalWeilSubgroup_fieldRange_iff {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) {w : GlobalWeilGroup K} :
    w ∈ ι.fieldRange.globalWeilSubgroup ↔
      (relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative w) = 1 := by
  rw [IntermediateField.mem_globalWeilSubgroup_iff, ← ι.ker_restrictNormalHom, MonoidHom.mem_ker,
    ι.rightHom_globalWeilToRelative]

/-- The image of `W_L` in `W_{M/K}`, for `L → M → Kˢ`, is the inverse image of the automorphisms of
`M` that fix the image of `L`. The extension `L/K` need not be normal. -/
theorem map_globalWeilToRelative_globalWeilSubgroup {L : Type*} {M : Type} [Field L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [IsGalois K M]
    (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M) :
    (ι.comp j).fieldRange.globalWeilSubgroup.map
        (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M) =
      j.fieldRange.fixingSubgroup.comap (relativeGlobalWeilExtension K M).rightHom := by
  rw [← Subgroup.map_comap_eq_self_of_surjective
    (f := (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M))
    ι.isOpenQuotientMap_globalWeilToRelative.surjective (Subgroup.comap _ _)]
  congr 1
  ext w
  -- An automorphism of `M` fixes `j x` exactly when it does so after applying `ι`.
  simp [← (ι.injective.eq_iff (b := j _))]

/-- For an intermediate field `E` of `L/K`, the inverse image in `W_K` of the relative Weil group
`W_{L/E} ⊆ W_{L/K}` is the subgroup `W_E`. -/
theorem comap_globalWeilToRelative_range_relativeGlobalWeilInclusion {E L : Type} [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K L] [IsGalois E L] (ι : L →ₐ[K] SeparableClosure K) :
    (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range.comap
          (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L) =
      (ι.comp (IsScalarTower.toAlgHom K E L)).fieldRange.globalWeilSubgroup := by
  ext w
  rw [Subgroup.mem_comap, range_relativeGlobalWeilInclusion, Subgroup.mem_comap,
    range_restrictScalarsHom_eq_embeddingSubgroup, mem_embeddingSubgroup_iff]
  -- An automorphism of `L` fixes `y : E` exactly when it does so after applying `ι`.
  simp [← (ι.injective.eq_iff (b := algebraMap E L _))]

end AlgHom
