/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# The relative Weil groups as quotients of the global Weil group

Let `K` be a number field with separable closure `Kˢ` and global Weil group `W_K`. For an
intermediate field `E` of `Kˢ/K` let `W_E ⊆ W_K` be the inverse image of `Gal(Kˢ/E)`. For a finite
extension it is an open subgroup of index `[E : K]`.

Let `L/K` be a finite Galois extension with an embedding `ι : L → Kˢ`. The map `W_K → W_{L/K}` sends
`W_L` onto the idele class group `C_L`. This file proves that the resulting homomorphism
`r_L : W_L → C_L` is an open quotient map whose kernel is the closed commutator subgroup
`closure [W_L, W_L]`, and that this is also the kernel of `W_K → W_{L/K}`. So `W_{L/K}` is the
quotient `W_K / closure [W_L, W_L]`.

The homomorphisms `r_L` have the following properties. They are among Tate's axioms for a Weil
group; the remaining axiom, the compatibility with the Artin map, is not proved here.

* conjugation by `w ∈ W_K` on `W_L` corresponds to the action of the image of `w` in `Gal(L/K)` on
  `C_L`;
* for `L ⊆ M` the inclusion `W_M ⊆ W_L` corresponds to the norm `C_M → C_L`;
* for `L ⊆ M` the transfer from `W_L` to `W_M` corresponds to the inclusion `C_L → C_M`.

A continuous homomorphism from `W_K` to a T₁ group factors through `W_{L/K}` exactly when it is
commutative on `W_L`. If its image has no small subgroups, as for a finite-dimensional complex
representation, there is such an `L`: the homomorphism is potentially abelian.

## Main definitions

* `TauCeti.ClassFieldTheory.globalWeilSubgroup E`: the subgroup `W_E` of `W_K`.
* `AlgHom.globalWeilToIdeleClass ι`: the continuous homomorphism `r_L : W_L → C_L`.
* `AlgHom.globalWeilQuotientEquiv ι`: the isomorphism `W_K / closure [W_L, W_L] ≃ W_{L/K}` of
  topological groups.

## Main results

* `TauCeti.ClassFieldTheory.isOpen_globalWeilSubgroup`,
  `TauCeti.ClassFieldTheory.index_globalWeilSubgroup`: `W_E` is open if `E/K` is finite, and its
  index is `[E : K]`.
* `AlgHom.isOpenQuotientMap_globalWeilToIdeleClass`, `AlgHom.ker_globalWeilToIdeleClass`: `r_L` is
  an open quotient map, and its kernel is the closed commutator subgroup of `W_L`.
* `AlgHom.ker_globalWeilToRelative`: the kernel of `W_K → W_{L/K}` is `closure [W_L, W_L]`.
* `AlgHom.globalWeilToIdeleClass_conjNormal`, `AlgHom.globalWeilToIdeleClass_inclusion`,
  `AlgHom.ideleClassExtension_globalWeilToIdeleClass`: compatibility with conjugation, with the
  norm, and with the transfer.
* `AlgHom.exists_comp_globalWeilToRelative_eq_iff`,
  `TauCeti.ClassFieldTheory.exists_isMulCommutative_map_globalWeilSubgroup`: homomorphisms that
  factor through a relative Weil group.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields Topology
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-! ### The subgroups of intermediate fields -/

section Subgroup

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
    w ∈ globalWeilSubgroup E ↔ globalWeilToAbsolute K w ∈ E.fixingSubgroup :=
  Iff.rfl

variable (K) in
/-- For `E = K` the subgroup `W_E` is `W_K`. -/
@[simp]
theorem globalWeilSubgroup_bot : globalWeilSubgroup (⊥ : IntermediateField K _) = ⊤ := by
  rw [globalWeilSubgroup, IntermediateField.fixingSubgroup_bot, Subgroup.comap_top]

/-- The subgroup of a compositum is the intersection of the subgroups. -/
theorem globalWeilSubgroup_sup :
    globalWeilSubgroup (E ⊔ F) = globalWeilSubgroup E ⊓ globalWeilSubgroup F := by
  simp only [globalWeilSubgroup, IntermediateField.fixingSubgroup_sup, Subgroup.comap_inf]

variable (K) in
/-- A larger field has a smaller subgroup. -/
theorem antitone_globalWeilSubgroup : Antitone (globalWeilSubgroup (K := K)) := fun _ _ h ↦
  Subgroup.comap_mono (IntermediateField.fixingSubgroup_le h)

/-- For `L → M → Kˢ` the subgroup `W_M` is contained in `W_L`. -/
theorem _root_.AlgHom.globalWeilSubgroup_fieldRange_le_comp {L M : Type*} [Field L] [Field M]
    [Algebra K L] [Algebra K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M) :
    globalWeilSubgroup ι.fieldRange ≤ globalWeilSubgroup (ι.comp j).fieldRange :=
  antitone_globalWeilSubgroup K (AlgHom.range_comp_le_range j ι)

/-- For a normal extension `E/K` the subgroup `W_E` is normal in `W_K`. -/
instance normal_globalWeilSubgroup [Normal K E] : (globalWeilSubgroup E).Normal :=
  E.fixingSubgroup_normal.comap _

/-- For a finite extension `E/K` the subgroup `W_E` is open in `W_K`. -/
theorem isOpen_globalWeilSubgroup [FiniteDimensional K E] :
    IsOpen (globalWeilSubgroup E : Set (GlobalWeilGroup K)) :=
  E.fixingSubgroup_isOpen.preimage (globalWeilToAbsolute K).continuous

/-- The index of `W_E` in `W_K` is the degree `[E : K]`. Both are `0` if the extension `E/K` is
infinite. -/
theorem index_globalWeilSubgroup : (globalWeilSubgroup E).index = Module.finrank K E := by
  have hfin (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F] :
      (globalWeilSubgroup F).index = Module.finrank K F :=
    (Subgroup.index_comap_of_denseRange (denseRange_globalWeilToAbsolute K)
      F.fixingSubgroup_isOpen).trans (IntermediateField.finrank_eq_fixingSubgroup_index _ F).symm
  by_cases hE : FiniteDimensional K E
  · exact hfin E
  · -- `E` has finite subextensions of arbitrarily large degree.
    rw [Module.finrank_of_not_finite hE]
    by_contra h0
    obtain ⟨F, _, hF⟩ :=
      IntermediateField.exists_lt_finrank_of_infinite_dimensional hE (globalWeilSubgroup E).index
    have e := (IntermediateField.liftAlgEquiv F).toLinearEquiv
    have : FiniteDimensional K (IntermediateField.lift F) := e.finiteDimensional
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) <| Subgroup.index_dvd_of_le <|
      antitone_globalWeilSubgroup K (IntermediateField.lift_le F)
    rw [hfin, ← e.finrank_eq] at hle
    exact hF.not_ge hle

/-- For a finite extension `E/K` the subgroup `W_E` has finite index in `W_K`. -/
instance finiteIndex_globalWeilSubgroup [FiniteDimensional K E] :
    (globalWeilSubgroup E).FiniteIndex :=
  ⟨by rw [index_globalWeilSubgroup]; exact Module.finrank_pos.ne'⟩

end Subgroup

/-! ### The homomorphism to the idele class group -/

section IdeleClass

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- An element of `W_K` lies in `W_L` exactly when its image in `W_{L/K}` lies over
`1 ∈ Gal(L/K)`. -/
theorem _root_.AlgHom.mem_globalWeilSubgroup_fieldRange_iff {w : GlobalWeilGroup K} :
    w ∈ globalWeilSubgroup ι.fieldRange ↔
      (relativeGlobalWeilExtension K L).rightHom (ι.globalWeilToRelative w) = 1 := by
  rw [mem_globalWeilSubgroup_iff, ← ι.ker_restrictNormalHom, MonoidHom.mem_ker,
    ι.rightHom_globalWeilToRelative]

/-- **The homomorphism `r_L : W_L → C_L`**: the restriction to `W_L` of the map
`W_K → W_{L/K}`. -/
def _root_.AlgHom.globalWeilToIdeleClass :
    globalWeilSubgroup ι.fieldRange →ₜ* IdeleClassGroup (𝓞 L) L where
  toMonoidHom := (MonoidHom.ofInjective
      (relativeGlobalWeilExtension K L).inl_injective).symm.toMonoidHom.comp <|
    ((ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).comp
      (globalWeilSubgroup ι.fieldRange).subtype).codRestrict _ fun w ↦
        (relativeGlobalWeilExtension K L).rightHom_eq_one_iff.1
          (ι.mem_globalWeilSubgroup_fieldRange_iff.1 w.property)
  continuous_toFun := by
    refine (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous_iff.2 ?_
    refine (ι.globalWeilToRelative.continuous.comp continuous_subtypeVal).congr fun w ↦ ?_
    exact (MonoidHom.apply_ofInjective_symm (relativeGlobalWeilExtension K L).inl_injective
      ⟨ι.globalWeilToRelative w, _⟩).symm

/-- The image of `r_L w` in `W_{L/K}` is the image of `w`. -/
@[simp]
theorem _root_.AlgHom.inl_globalWeilToIdeleClass (w : globalWeilSubgroup ι.fieldRange) :
    (relativeGlobalWeilExtension K L).inl (ι.globalWeilToIdeleClass w) =
      ι.globalWeilToRelative w :=
  MonoidHom.apply_ofInjective_symm (relativeGlobalWeilExtension K L).inl_injective _

/-- The idele class `r_L w` is the only one whose image in `W_{L/K}` is the image of `w`. -/
theorem _root_.AlgHom.globalWeilToIdeleClass_eq_iff {w : globalWeilSubgroup ι.fieldRange}
    {c : IdeleClassGroup (𝓞 L) L} :
    ι.globalWeilToIdeleClass w = c ↔
      ι.globalWeilToRelative w = (relativeGlobalWeilExtension K L).inl c := by
  rw [← ι.inl_globalWeilToIdeleClass, (relativeGlobalWeilExtension K L).inl_injective.eq_iff]

/-- **The homomorphism `r_L : W_L → C_L` is an open quotient map.** In particular it is
surjective. -/
theorem _root_.AlgHom.isOpenQuotientMap_globalWeilToIdeleClass :
    IsOpenQuotientMap ι.globalWeilToIdeleClass := by
  have hp := ι.isOpenQuotientMap_globalWeilToRelative
  have hi := isOpenEmbedding_inl_relativeGlobalWeilExtension K L
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  refine ⟨fun c ↦ ?_, ι.globalWeilToIdeleClass.continuous, ?_⟩
  · obtain ⟨w, hw⟩ := hp.surjective ((relativeGlobalWeilExtension K L).inl c)
    refine ⟨⟨w, ι.mem_globalWeilSubgroup_fieldRange_iff.2 ?_⟩,
      ι.globalWeilToIdeleClass_eq_iff.2 hw⟩
    rw [hw, GroupExtension.rightHom_inl]
  · refine (hi.isOpenMap_iff).2 ?_
    have h := hp.isOpenMap.comp (isOpen_globalWeilSubgroup ι.fieldRange).isOpenMap_subtypeVal
    exact (funext ι.inl_globalWeilToIdeleClass :
      (relativeGlobalWeilExtension K L).inl ∘ ι.globalWeilToIdeleClass = _) ▸ h

/-- **Conjugation on `W_L` corresponds to the Galois action on `C_L`**: for `g ∈ W_K` and
`w ∈ W_L`, the class `r_L (g w g⁻¹)` is the image of `r_L w` under the restriction of `g` to `L`. -/
theorem _root_.AlgHom.globalWeilToIdeleClass_conjNormal (g : GlobalWeilGroup K)
    (w : globalWeilSubgroup ι.fieldRange) :
    ι.globalWeilToIdeleClass (MulAut.conjNormal g w) =
      ι.restrictNormalHom (globalWeilToAbsolute K g) • ι.globalWeilToIdeleClass w := by
  rw [ι.globalWeilToIdeleClass_eq_iff, ← ι.rightHom_globalWeilToRelative,
    (inducesAction_relativeGlobalWeilExtension K L).inl_smul, ι.inl_globalWeilToIdeleClass,
    MulAut.conjNormal_apply, map_mul, map_mul, map_inv]

/-- For `L → M → Kˢ`, the map `W_K → W_{M/K} → W_{L/K}` is `r_L` on `W_L`. On all of `W_K` it is
the map `W_K → W_{L/K}` only up to conjugation by an element of `C_L`. -/
theorem _root_.AlgHom.relativeGlobalWeilTransition_globalWeilToRelative_of_mem {M : Type} [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M)
    (w : globalWeilSubgroup (ι.comp j).fieldRange) :
    j.relativeGlobalWeilTransition (ι.globalWeilToRelative w) =
      (relativeGlobalWeilExtension K L).inl ((ι.comp j).globalWeilToIdeleClass w) := by
  obtain ⟨c, hc⟩ := ι.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj j
  rw [hc, ← AlgHom.inl_globalWeilToIdeleClass, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (mul_inv_cancel_comm c _)

/-- The image of `W_L` in `W_{M/K}`, for `L → M → Kˢ`, is the inverse image of the automorphisms of
`M` that fix `L`. -/
theorem _root_.AlgHom.map_globalWeilToRelative_globalWeilSubgroup {M : Type} [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K)
    (j : L →ₐ[K] M) :
    (globalWeilSubgroup (ι.comp j).fieldRange).map
        (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M) =
      j.restrictNormalHom.ker.comap (relativeGlobalWeilExtension K M).rightHom := by
  rw [← Subgroup.map_comap_eq_self_of_surjective
    (f := (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M))
    ι.isOpenQuotientMap_globalWeilToRelative.surjective (Subgroup.comap _ _)]
  congr 1
  ext w
  rw [AlgHom.mem_globalWeilSubgroup_fieldRange_iff]
  simp

/-! ### The closed commutator subgroup -/

/-- For `L → M → Kˢ`, the kernel of `W_K → W_{M/K}` is contained in that of `W_K → W_{L/K}`. -/
theorem _root_.AlgHom.ker_globalWeilToRelative_le_comp {M : Type} [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M) :
    (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M).ker ≤
      ((ι.comp j).globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker := by
  intro w hw
  obtain ⟨c, hc⟩ := ι.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj j
  have h : ι.globalWeilToRelative w = 1 := hw
  exact conj_eq_one_iff.1 ((hc w).symm.trans (by rw [h, map_one]))

/-- An element of the kernel of `W_K → W_{L/K}` is, up to an element of the kernel of
`W_K → W_{M/K}` for a larger field `M`, in the commutator subgroup of `W_L`. -/
private theorem exists_mem_commutator_globalWeilToRelative_eq {M : Type} [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M)
    {w : GlobalWeilGroup K} (hw : (ι.comp j).globalWeilToRelative w = 1) :
    ∃ y ∈ ⁅globalWeilSubgroup (ι.comp j).fieldRange, globalWeilSubgroup (ι.comp j).fieldRange⁆,
      ι.globalWeilToRelative y = ι.globalWeilToRelative w := by
  obtain ⟨c, hc⟩ := ι.exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj j
  have h : ι.globalWeilToRelative w ∈ (j.relativeGlobalWeilTransition :
      RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L).ker :=
    (hc w).trans (by rw [hw, mul_one, mul_inv_cancel])
  rwa [j.ker_relativeGlobalWeilTransition, ← ι.map_globalWeilToRelative_globalWeilSubgroup j,
    ← Subgroup.map_commutator] at h

/-- **The kernel of `W_K → W_{L/K}` is the closed commutator subgroup** `closure [W_L, W_L]`. -/
theorem _root_.AlgHom.ker_globalWeilToRelative :
    (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker =
      ⁅globalWeilSubgroup ι.fieldRange, globalWeilSubgroup ι.fieldRange⁆.topologicalClosure := by
  refine le_antisymm (fun w hw ↦ mem_closure_iff_nhds_one.2 fun U hU ↦ ?_)
    (Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage ι.globalWeilToRelative.continuous))
  · -- Choose a finite Galois `M` that contains `L`, such that `U` contains the kernel of
    -- `W_K → W_{M/K}`.
    obtain ⟨F, hF⟩ := exists_ker_globalWeilToRelative_subset K hU
    have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
    have : IsGalois K ι.fieldRange := .of_algEquiv ι.equivFieldRange
    let L' : FiniteGaloisIntermediateField K (SeparableClosure K) := ⟨ι.fieldRange⟩
    let M := F ⊔ L'
    have hFM : F.toIntermediateField ≤ M.toIntermediateField := le_sup_left (a := F) (b := L')
    have hLM : ι.fieldRange ≤ M.toIntermediateField := le_sup_right (a := F) (b := L')
    have hι : M.toIntermediateField.val.comp
        ((IntermediateField.inclusion hLM).comp ι.equivFieldRange.toAlgHom) = ι :=
      AlgHom.ext fun _ ↦ rfl
    obtain ⟨y, hy, hyw⟩ := exists_mem_commutator_globalWeilToRelative_eq
      M.toIntermediateField.val ((IntermediateField.inclusion hLM).comp ι.equivFieldRange.toAlgHom)
      (w := w) (by rw [hι]; exact hw)
    rw [hι] at hy
    refine ⟨y, hy, hF (M.toIntermediateField.val.ker_globalWeilToRelative_le_comp
      (IntermediateField.inclusion hFM) ?_)⟩
    exact (map_div M.toIntermediateField.val.globalWeilToRelative y w).trans
      (div_eq_one.2 hyw)
  · -- On `W_L` the map is `r_L`, which is trivial on commutators because `C_L` is commutative.
    rw [← Subgroup.map_subtype_commutator, Subgroup.map_le_iff_le_comap]
    refine (Group.Abelianization.commutator_le_ker (ι.globalWeilToIdeleClass :
      globalWeilSubgroup ι.fieldRange →* IdeleClassGroup (𝓞 L) L)).trans fun w hw ↦ ?_
    exact (ι.globalWeilToIdeleClass_eq_iff.1 hw).trans (map_one _)

/-- **The kernel of `r_L : W_L → C_L` is the closed commutator subgroup** of `W_L`. -/
theorem _root_.AlgHom.ker_globalWeilToIdeleClass :
    (ι.globalWeilToIdeleClass :
        globalWeilSubgroup ι.fieldRange →* IdeleClassGroup (𝓞 L) L).ker =
      (commutator (globalWeilSubgroup ι.fieldRange)).topologicalClosure := by
  ext w
  have h : ι.globalWeilToIdeleClass w = 1 ↔ (w : GlobalWeilGroup K) ∈
      (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker := by
    rw [ι.globalWeilToIdeleClass_eq_iff, map_one]
    rfl
  refine h.trans ?_
  rw [ι.ker_globalWeilToRelative, ← Subgroup.map_subtype_commutator, ← SetLike.mem_coe,
    ← SetLike.mem_coe, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    closure_subtype, Subgroup.coe_map, Subgroup.coe_subtype]

/-- For a normal extension `E/K` the closed commutator subgroup of `W_E` is normal in `W_K`. -/
instance normal_topologicalClosure_commutator_globalWeilSubgroup
    (E : IntermediateField K (SeparableClosure K)) [Normal K E] :
    ⁅globalWeilSubgroup E, globalWeilSubgroup E⁆.topologicalClosure.Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- **The relative Weil group is the quotient `W_K / closure [W_L, W_L]`**, as a topological
group. -/
def _root_.AlgHom.globalWeilQuotientEquiv :
    GlobalWeilGroup K ⧸
        ⁅globalWeilSubgroup ι.fieldRange, globalWeilSubgroup ι.fieldRange⁆.topologicalClosure ≃ₜ*
      RelativeGlobalWeilGroup K L :=
  (Subgroup.quotientContinuousMulEquivOfEq ι.ker_globalWeilToRelative.symm).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective
      (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L)
      ι.isOpenQuotientMap_globalWeilToRelative.isQuotientMap.isStrictMap
      ι.isOpenQuotientMap_globalWeilToRelative.surjective

/-- The isomorphism `W_K / closure [W_L, W_L] ≃ W_{L/K}` sends the coset of `w` to the image of
`w`. -/
@[simp]
theorem _root_.AlgHom.globalWeilQuotientEquiv_mk (w : GlobalWeilGroup K) :
    ι.globalWeilQuotientEquiv w = ι.globalWeilToRelative w := by
  rw [AlgHom.globalWeilQuotientEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.quotientContinuousMulEquivOfEq_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, MonoidHom.coe_ofClass]

/-- The inverse isomorphism `W_{L/K} ≃ W_K / closure [W_L, W_L]` sends the image of `w` to the
coset of `w`. -/
@[simp]
theorem _root_.AlgHom.globalWeilQuotientEquiv_symm_globalWeilToRelative (w : GlobalWeilGroup K) :
    ι.globalWeilQuotientEquiv.symm (ι.globalWeilToRelative w) = w := by
  rw [← ι.globalWeilQuotientEquiv_mk, ContinuousMulEquiv.symm_apply_apply]

/-! ### Homomorphisms that factor through a relative Weil group -/

/-- A homomorphism from `W_K` that is trivial on the kernel of `W_K → W_{L/K}` is commutative on
`W_L`. -/
private theorem isMulCommutative_map_globalWeilSubgroup_of_ker_le {H : Type*} [Group H]
    {φ : GlobalWeilGroup K →* H}
    (h : (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker ≤ φ.ker) :
    IsMulCommutative ((globalWeilSubgroup ι.fieldRange).map φ) := by
  rw [← Subgroup.commutator_self_eq_bot_iff, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff]
  exact (Subgroup.le_topologicalClosure _).trans (ι.ker_globalWeilToRelative.symm.le.trans h)

/-- **Homomorphisms that factor through `W_{L/K}`**: a continuous homomorphism from `W_K` to a T₁
group factors through `W_{L/K}` exactly when it is commutative on `W_L`. -/
theorem _root_.AlgHom.exists_comp_globalWeilToRelative_eq_iff {H : Type*} [Group H]
    [TopologicalSpace H] [T1Space H] (φ : GlobalWeilGroup K →ₜ* H) :
    (∃ ψ : RelativeGlobalWeilGroup K L →ₜ* H, ψ.comp ι.globalWeilToRelative = φ) ↔
      IsMulCommutative ((globalWeilSubgroup ι.fieldRange).map (φ : GlobalWeilGroup K →* H)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩
    exact isMulCommutative_map_globalWeilSubgroup_of_ker_le ι fun w hw ↦
      (congrArg ψ hw).trans (map_one ψ)
  · refine ⟨.liftOfIsQuotientMap ι.globalWeilToRelative
      ι.isOpenQuotientMap_globalWeilToRelative.isQuotientMap φ ?_,
      ContinuousMonoidHom.liftOfIsQuotientMap_comp _ _ _ _⟩
    rw [ι.ker_globalWeilToRelative]
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage φ.continuous)
    rwa [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, Subgroup.commutator_self_eq_bot_iff]

end IdeleClass

/-- **Continuous homomorphisms with no small subgroups in their image are potentially abelian**:
they are commutative on `W_L` for some finite Galois extension `L/K`. This applies to all continuous
homomorphisms to `GLₘ(ℂ)`. -/
theorem exists_isMulCommutative_map_globalWeilSubgroup {H : Type*} [Group H] [TopologicalSpace H]
    (φ : GlobalWeilGroup K →ₜ* H)
    (hφ : HasNoSmallSubgroups (φ : GlobalWeilGroup K →* H).range) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      IsMulCommutative ((globalWeilSubgroup L.toIntermediateField).map
        (φ : GlobalWeilGroup K →* H)) := by
  obtain ⟨L, ψ, hψ⟩ := exists_comp_globalWeilToRelative_eq φ hφ
  refine ⟨L, ?_⟩
  have h := isMulCommutative_map_globalWeilSubgroup_of_ker_le L.toIntermediateField.val
    (φ := (φ : GlobalWeilGroup K →* H)) fun w hw ↦
      (hψ w).symm.trans ((congrArg ψ hw).trans (map_one ψ))
  rwa [IntermediateField.fieldRange_val] at h

/-! ### Compatibility with the norm and the transfer -/

section Tower

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M] [Algebra K L]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]

/-- **The inclusion `W_M ⊆ W_L` corresponds to the norm** `C_M → C_L`: for `w ∈ W_M`, the class
`r_L w` is the norm of `r_M w`. -/
theorem _root_.AlgHom.globalWeilToIdeleClass_inclusion (ι : M →ₐ[K] SeparableClosure K)
    (w : globalWeilSubgroup ι.fieldRange) :
    (ι.comp (IsScalarTower.toAlgHom K L M)).globalWeilToIdeleClass
        (Subgroup.inclusion (ι.globalWeilSubgroup_fieldRange_le_comp _) w) =
      ideleClassNormMap L M (ι.globalWeilToIdeleClass w) := by
  refine (relativeGlobalWeilExtension K L).inl_injective ?_
  rw [← AlgHom.relativeGlobalWeilTransition_globalWeilToRelative_of_mem,
    AlgHom.relativeGlobalWeilTransition_toAlgHom, Subgroup.coe_inclusion,
    ← ι.inl_globalWeilToIdeleClass, relativeGlobalWeilTransition_inl]

/-- **The transfer from `W_L` to `W_M` corresponds to the inclusion** `C_L → C_M`: for `w ∈ W_L`,
the extension to `M` of the class `r_L w` is the transfer of `w` to `W_M`, composed with
`r_M : W_M → C_M`. -/
theorem _root_.AlgHom.ideleClassExtension_globalWeilToIdeleClass
    (ι : M →ₐ[K] SeparableClosure K)
    (w : globalWeilSubgroup (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange) :
    haveI : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
    ideleClassExtension L M
        ((ι.comp (IsScalarTower.toAlgHom K L M)).globalWeilToIdeleClass w) =
      MonoidHom.transfer ((ι.globalWeilToIdeleClass :
        globalWeilSubgroup ι.fieldRange →* IdeleClassGroup (𝓞 M) M).comp
          (Subgroup.subgroupOfEquivOfLe
            (ι.globalWeilSubgroup_fieldRange_le_comp _)).toMonoidHom) w := by
  have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  let S := relativeGlobalWeilExtension K M
  let q : Gal(M/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  let T := S.restrict q.ker
  have := T.finiteIndex_range_inl
  -- `f` is the map `W_K → W_{M/K}`, from `W_L` onto the inverse image of `Gal(M/L)`.
  have hmap := ι.map_globalWeilToRelative_globalWeilSubgroup (IsScalarTower.toAlgHom K L M)
  rw [AlgHom.restrictNormalHom_toAlgHom] at hmap
  let f : globalWeilSubgroup (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange →*
      q.ker.comap S.rightHom :=
    ((ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M).comp
      (Subgroup.subtype _)).codRestrict _ fun w ↦ hmap ▸ Subgroup.mem_map_of_mem _ w.property
  have hf : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨w, hw, rfl⟩ := hmap.symm.le hx
    exact ⟨⟨w, hw⟩, rfl⟩
  -- The transition map `W_{M/K} → W_{L/K}` is the transfer on the image of `f`.
  refine ((isTransferHom_relativeGlobalWeilTransition K L M).map_eq_transfer (f w) _ ?_).trans ?_
  · rw [← AlgHom.relativeGlobalWeilTransition_globalWeilToRelative_of_mem,
      AlgHom.relativeGlobalWeilTransition_toAlgHom]
    -- `f w` is by definition the image of `w` in `W_{M/K}`.
    rfl
  · rw [GroupExtension.transfer_def]
    refine (MonoidHom.transfer_apply_of_surjective _ hf (fun w ↦ ?_) _ (fun w ↦ ?_) w).symm
    · rw [GroupExtension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
        ι.mem_globalWeilSubgroup_fieldRange_iff, Subtype.ext_iff,
        GroupExtension.restrict_rightHom, Subgroup.coe_one]
      -- `f w` is by definition the image of `w` in `W_{M/K}`.
      rfl
    · refine (MulEquiv.symm_apply_eq _).2 (Subtype.ext (Subtype.ext ?_))
      rw [MonoidHom.ofInjective_apply, GroupExtension.restrict_inl]
      exact (ι.inl_globalWeilToIdeleClass ⟨w, w.property⟩).symm

end Tower

end TauCeti.ClassFieldTheory
