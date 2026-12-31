/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Subgroup
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# The relative Weil groups as quotients of the global Weil group

Let `K` be a number field with separable closure `Kˢ` and global Weil group `W_K`. For an
intermediate field `E` of `Kˢ/K` let `W_E ⊆ W_K` be the inverse image of `Gal(Kˢ/E)`
(`IntermediateField.globalWeilSubgroup`).

Let `L/K` be a finite Galois extension with an embedding `ι : L → Kˢ`. The map `W_K → W_{L/K}` sends
`W_L` onto the idele class group `C_L`. This file proves that the resulting homomorphism
`r_L : W_L → C_L` is an open quotient map whose kernel is the closed commutator subgroup
`closure [W_L, W_L]`, and that this is also the kernel of `W_K → W_{L/K}`. So `W_{L/K}` is the
quotient `W_K / closure [W_L, W_L]`.

The homomorphisms `r_L` have the following properties.

* conjugation by `w ∈ W_K` on `W_L` corresponds to the action of the image of `w` in `Gal(L/K)` on
  `C_L`;
* for `L ⊆ M` the inclusion `W_M ⊆ W_L` corresponds to the norm `C_M → C_L`;
* for `L ⊆ M` the transfer from `W_L` to `W_M` corresponds to the inclusion `C_L → C_M`.

The first and the third are two of Tate's axioms for a Weil group, and the second is a consequence
of the axioms. Another axiom says that `W_K` is the inverse limit of the quotients
`W_K / closure [W_L, W_L]`. By the result above these quotients are the relative Weil groups, and
`W_K` is constructed as a limit of relative Weil groups. The compatibility of `r_L` with the Artin
map, also an axiom, is not proved here.

A continuous homomorphism from `W_K` to a T₁ group factors through `W_{L/K}` exactly when it is
commutative on `W_L`. If its image has no small subgroups, as for a finite-dimensional complex
representation, there is such an `L`: the homomorphism is potentially abelian.

## Main definitions

* `AlgHom.globalWeilToIdeleClass ι`: the continuous homomorphism `r_L : W_L → C_L`.
* `AlgHom.globalWeilQuotientEquiv ι`: the isomorphism `W_K / closure [W_L, W_L] ≃ W_{L/K}` of
  topological groups.

## Main results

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

/-! ### The homomorphism to the idele class group -/

section IdeleClass

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- The homomorphism `AlgHom.globalWeilToIdeleClass` without its continuity. -/
private def weilToIdeleClass : ι.fieldRange.globalWeilSubgroup →* IdeleClassGroup (𝓞 L) L :=
  MonoidHom.codLift
    ((ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).comp
      (Subgroup.subtype _))
    (relativeGlobalWeilExtension K L).inl (relativeGlobalWeilExtension K L).inl_injective fun w ↦
      (relativeGlobalWeilExtension K L).rightHom_eq_one_iff.1
        (ι.mem_globalWeilSubgroup_fieldRange_iff.1 w.property)

private theorem inl_weilToIdeleClass (w : ι.fieldRange.globalWeilSubgroup) :
    (relativeGlobalWeilExtension K L).inl (weilToIdeleClass ι w) = ι.globalWeilToRelative w :=
  MonoidHom.comp_codLift_apply
    ((ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).comp
      (Subgroup.subtype _))
    _ (relativeGlobalWeilExtension K L).inl_injective _ w

/-- **The homomorphism `r_L : W_L → C_L`**: the restriction to `W_L` of the map
`W_K → W_{L/K}`. -/
def _root_.AlgHom.globalWeilToIdeleClass :
    ι.fieldRange.globalWeilSubgroup →ₜ* IdeleClassGroup (𝓞 L) L where
  toMonoidHom := weilToIdeleClass ι
  continuous_toFun := (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous_iff.2 <|
    (ι.globalWeilToRelative.continuous.comp continuous_subtypeVal).congr fun w ↦
      (inl_weilToIdeleClass ι w).symm

/-- The image of `r_L w` in `W_{L/K}` is the image of `w`. -/
@[simp]
theorem _root_.AlgHom.inl_globalWeilToIdeleClass (w : ι.fieldRange.globalWeilSubgroup) :
    (relativeGlobalWeilExtension K L).inl (ι.globalWeilToIdeleClass w) =
      ι.globalWeilToRelative w :=
  -- `weilToIdeleClass ι` is by definition the homomorphism underlying `ι.globalWeilToIdeleClass`.
  inl_weilToIdeleClass ι w

/-- The idele class `r_L w` is the only one whose image in `W_{L/K}` is the image of `w`. -/
theorem _root_.AlgHom.globalWeilToIdeleClass_eq_iff {w : ι.fieldRange.globalWeilSubgroup}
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
    have h := hp.isOpenMap.comp (ι.fieldRange.isOpen_globalWeilSubgroup).isOpenMap_subtypeVal
    have hcomp : (relativeGlobalWeilExtension K L).inl ∘ ι.globalWeilToIdeleClass =
        ι.globalWeilToRelative ∘ Subtype.val :=
      funext ι.inl_globalWeilToIdeleClass
    rwa [hcomp]

/-- **Conjugation on `W_L` corresponds to the Galois action on `C_L`**: for `g ∈ W_K` and
`w ∈ W_L`, the class `r_L (g w g⁻¹)` is the image of `r_L w` under the restriction of `g` to `L`. -/
@[simp]
theorem _root_.AlgHom.globalWeilToIdeleClass_conjNormal (g : GlobalWeilGroup K)
    (w : ι.fieldRange.globalWeilSubgroup) :
    ι.globalWeilToIdeleClass (MulAut.conjNormal g w) =
      ι.restrictNormalHom (globalWeilToAbsolute K g) • ι.globalWeilToIdeleClass w := by
  rw [ι.globalWeilToIdeleClass_eq_iff, ← ι.rightHom_globalWeilToRelative,
    (inducesAction_relativeGlobalWeilExtension K L).inl_smul, ι.inl_globalWeilToIdeleClass,
    MulAut.conjNormal_apply, map_mul, map_mul, map_inv]

/-- For `L → M → Kˢ`, the map `W_K → W_{M/K} → W_{L/K}` is `r_L` on `W_L`. On all of `W_K` it is
the map `W_K → W_{L/K}` only up to conjugation by an element of `C_L`. -/
theorem _root_.AlgHom.relativeGlobalWeilTransition_globalWeilToRelative_of_mem {M : Type} [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M)
    (w : (ι.comp j).fieldRange.globalWeilSubgroup) :
    j.relativeGlobalWeilTransition (ι.globalWeilToRelative w) =
      (relativeGlobalWeilExtension K L).inl ((ι.comp j).globalWeilToIdeleClass w) := by
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative j
  rw [hc, ← AlgHom.inl_globalWeilToIdeleClass, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (mul_inv_cancel_comm c _)

/-! ### The closed commutator subgroup -/

/-- Membership in the kernel of `W_K → W_{L/K}`, as an equation for the continuous homomorphism. -/
private theorem mem_ker_globalWeilToRelative_iff {w : GlobalWeilGroup K} :
    w ∈ (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker ↔
      ι.globalWeilToRelative w = 1 := by
  rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass]

/-- An element of the kernel of `W_K → W_{L/K}` is, up to an element of the kernel of
`W_K → W_{M/K}` for a larger field `M`, in the commutator subgroup of `W_L`. -/
private theorem exists_mem_commutator_globalWeilToRelative_eq {M : Type} [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (ι : M →ₐ[K] SeparableClosure K) (j : L →ₐ[K] M)
    {w : GlobalWeilGroup K} (hw : (ι.comp j).globalWeilToRelative w = 1) :
    ∃ y ∈ ⁅(ι.comp j).fieldRange.globalWeilSubgroup, (ι.comp j).fieldRange.globalWeilSubgroup⁆,
      ι.globalWeilToRelative y = ι.globalWeilToRelative w := by
  obtain ⟨c, hc⟩ := GroupExtension.isKerConj_iff.1 <|
    ι.isKerConj_relativeGlobalWeilTransition_globalWeilToRelative j
  have h : ι.globalWeilToRelative w ∈ (j.relativeGlobalWeilTransition :
      RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, hc, hw, mul_one, mul_inv_cancel]
  rwa [j.ker_relativeGlobalWeilTransition, j.ker_restrictNormalHom,
    ← ι.map_globalWeilToRelative_globalWeilSubgroup j, ← Subgroup.map_commutator] at h

/-- **The kernel of `W_K → W_{L/K}` is the closed commutator subgroup** `closure [W_L, W_L]`. -/
theorem _root_.AlgHom.ker_globalWeilToRelative :
    (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker =
      ⁅ι.fieldRange.globalWeilSubgroup, ι.fieldRange.globalWeilSubgroup⁆.topologicalClosure := by
  refine le_antisymm (fun w hw ↦ mem_closure_iff_nhds_one.2 fun U hU ↦ ?_)
    (Subgroup.topologicalClosure_minimal _ ?_ ι.globalWeilToRelative.isClosed_ker)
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
      (w := w) (by rw [hι]; exact (mem_ker_globalWeilToRelative_iff ι).1 hw)
    rw [hι] at hy
    refine ⟨y, hy, hF (M.toIntermediateField.val.ker_globalWeilToRelative_le_comp
      (IntermediateField.inclusion hFM) ?_)⟩
    rw [mem_ker_globalWeilToRelative_iff, map_div, hyw, div_self']
  · -- On `W_L` the map is `r_L`, which is trivial on commutators because `C_L` is commutative.
    rw [← Subgroup.map_subtype_commutator, Subgroup.map_le_iff_le_comap]
    refine (Group.Abelianization.commutator_le_ker (ι.globalWeilToIdeleClass :
      ι.fieldRange.globalWeilSubgroup →* IdeleClassGroup (𝓞 L) L)).trans fun w hw ↦ ?_
    rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, ι.globalWeilToIdeleClass_eq_iff, map_one] at hw
    exact (mem_ker_globalWeilToRelative_iff ι).2 hw

/-- **The kernel of `r_L : W_L → C_L` is the closed commutator subgroup** of `W_L`. -/
theorem _root_.AlgHom.ker_globalWeilToIdeleClass :
    (ι.globalWeilToIdeleClass :
        ι.fieldRange.globalWeilSubgroup →* IdeleClassGroup (𝓞 L) L).ker =
      (commutator ι.fieldRange.globalWeilSubgroup).topologicalClosure := by
  have h : (ι.globalWeilToIdeleClass :
      ι.fieldRange.globalWeilSubgroup →* IdeleClassGroup (𝓞 L) L).ker =
        (ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L).ker.subgroupOf
          ι.fieldRange.globalWeilSubgroup := by
    ext w
    rw [Subgroup.mem_subgroupOf, mem_ker_globalWeilToRelative_iff, MonoidHom.mem_ker,
      MonoidHom.coe_ofClass, ι.globalWeilToIdeleClass_eq_iff, map_one]
  rw [h, ι.ker_globalWeilToRelative, ← Subgroup.map_subtype_commutator]
  -- `W_L` has the subspace topology, so closures in `W_L` are inverse images of closures in `W_K`.
  refine SetLike.coe_injective ?_
  simp only [Subgroup.coe_subgroupOf, Subgroup.topologicalClosure_coe, Subgroup.coe_map,
    Subgroup.coe_subtype]
  exact (IsInducing.subtypeVal.closure_eq_preimage_closure_image _).symm

/-- For a normal extension `E/K` the closed commutator subgroup of `W_E` is normal in `W_K`. -/
instance _root_.IntermediateField.normal_topologicalClosure_commutator_globalWeilSubgroup
    (E : IntermediateField K (SeparableClosure K)) [Normal K E] :
    ⁅E.globalWeilSubgroup, E.globalWeilSubgroup⁆.topologicalClosure.Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- **The relative Weil group is the quotient `W_K / closure [W_L, W_L]`**, as a topological
group. -/
def _root_.AlgHom.globalWeilQuotientEquiv :
    GlobalWeilGroup K ⧸
        ⁅ι.fieldRange.globalWeilSubgroup, ι.fieldRange.globalWeilSubgroup⁆.topologicalClosure ≃ₜ*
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
    IsMulCommutative (ι.fieldRange.globalWeilSubgroup.map φ) := by
  rw [← Subgroup.commutator_self_eq_bot_iff, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff]
  exact (Subgroup.le_topologicalClosure _).trans (ι.ker_globalWeilToRelative.symm.le.trans h)

/-- **Homomorphisms that factor through `W_{L/K}`**: a continuous homomorphism from `W_K` to a T₁
group factors through `W_{L/K}` exactly when it is commutative on `W_L`. -/
theorem _root_.AlgHom.exists_comp_globalWeilToRelative_eq_iff {H : Type*} [Group H]
    [TopologicalSpace H] [T1Space H] (φ : GlobalWeilGroup K →ₜ* H) :
    (∃ ψ : RelativeGlobalWeilGroup K L →ₜ* H, ψ.comp ι.globalWeilToRelative = φ) ↔
      IsMulCommutative (ι.fieldRange.globalWeilSubgroup.map (φ : GlobalWeilGroup K →* H)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩
    exact isMulCommutative_map_globalWeilSubgroup_of_ker_le ι fun w hw ↦ by
      rw [mem_ker_globalWeilToRelative_iff] at hw
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, ContinuousMonoidHom.coe_comp,
        Function.comp_apply, hw, map_one]
  · refine ⟨.liftOfIsQuotientMap ι.globalWeilToRelative
      ι.isOpenQuotientMap_globalWeilToRelative.isQuotientMap φ ?_,
      ContinuousMonoidHom.liftOfIsQuotientMap_comp _ _ _ _⟩
    rw [ι.ker_globalWeilToRelative]
    refine Subgroup.topologicalClosure_minimal _ ?_ φ.isClosed_ker
    rwa [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, Subgroup.commutator_self_eq_bot_iff]

end IdeleClass

/-- **Continuous homomorphisms with no small subgroups in their image are potentially abelian**:
they are commutative on `W_L` for some finite Galois extension `L/K`. This applies to all continuous
homomorphisms to `GLₘ(ℂ)`. -/
theorem exists_isMulCommutative_map_globalWeilSubgroup {H : Type*} [Group H] [TopologicalSpace H]
    (φ : GlobalWeilGroup K →ₜ* H)
    (hφ : HasNoSmallSubgroups (φ : GlobalWeilGroup K →* H).range) :
    ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K),
      IsMulCommutative (L.toIntermediateField.globalWeilSubgroup.map
        (φ : GlobalWeilGroup K →* H)) := by
  obtain ⟨L, ψ, hψ⟩ := exists_comp_globalWeilToRelative_eq φ hφ
  refine ⟨L, ?_⟩
  have h := isMulCommutative_map_globalWeilSubgroup_of_ker_le L.toIntermediateField.val
    (φ := (φ : GlobalWeilGroup K →* H)) fun w hw ↦ by
      rw [mem_ker_globalWeilToRelative_iff] at hw
      rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass, ← hψ, hw, map_one]
  rwa [IntermediateField.fieldRange_val] at h

/-! ### Compatibility with the norm and the transfer -/

section Tower

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M] [Algebra K L]
  [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]

/-- **The inclusion `W_M ⊆ W_L` corresponds to the norm** `C_M → C_L`: for `w ∈ W_M`, the class
`r_L w` is the norm of `r_M w`. -/
@[simp]
theorem _root_.AlgHom.globalWeilToIdeleClass_inclusion (ι : M →ₐ[K] SeparableClosure K)
    (w : ι.fieldRange.globalWeilSubgroup) :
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
    (w : (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange.globalWeilSubgroup) :
    ideleClassExtension L M
        ((ι.comp (IsScalarTower.toAlgHom K L M)).globalWeilToIdeleClass w) =
      MonoidHom.transfer ((ι.globalWeilToIdeleClass :
        ι.fieldRange.globalWeilSubgroup →* IdeleClassGroup (𝓞 M) M).comp
          (Subgroup.subgroupOfEquivOfLe
            (ι.globalWeilSubgroup_fieldRange_le_comp _)).toMonoidHom) w := by
  let S := relativeGlobalWeilExtension K M
  let q : Gal(M/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  let T := S.restrict q.ker
  have := T.finiteIndex_range_inl
  -- `f` is the map `W_K → W_{M/K}`, from `W_L` onto the inverse image of `Gal(M/L)`.
  have hmap := ι.map_globalWeilToRelative_globalWeilSubgroup (IsScalarTower.toAlgHom K L M)
  rw [← AlgHom.ker_restrictNormalHom, AlgHom.restrictNormalHom_toAlgHom] at hmap
  let f : (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange.globalWeilSubgroup →*
      q.ker.comap S.rightHom :=
    ((ι.globalWeilToRelative : GlobalWeilGroup K →* RelativeGlobalWeilGroup K M).comp
      (Subgroup.subtype _)).codRestrict _ fun w ↦ hmap ▸ Subgroup.mem_map_of_mem _ w.property
  -- This is the definition of `f`, a composite with a restricted codomain.
  have hf_apply (w) : (f w : RelativeGlobalWeilGroup K M) = ι.globalWeilToRelative w := rfl
  have hf : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    obtain ⟨w, hw, rfl⟩ := hmap.symm.le hx
    exact ⟨⟨w, hw⟩, Subtype.ext (hf_apply _)⟩
  -- The transition map `W_{M/K} → W_{L/K}` is the transfer on the image of `f`.
  refine ((isTransferHom_relativeGlobalWeilTransition K L M).map_eq_transfer (f w) _ ?_).trans ?_
  · rw [← AlgHom.relativeGlobalWeilTransition_globalWeilToRelative_of_mem,
      AlgHom.relativeGlobalWeilTransition_toAlgHom, hf_apply, MonoidHom.coe_ofClass]
  · rw [GroupExtension.transfer_def]
    refine (MonoidHom.transfer_apply_of_surjective_mk _
      (QuotientGroup.mk_surjective.comp hf) (fun w ↦ ?_) _ (fun w ↦ ?_) w).symm
    · simp [S, GroupExtension.range_inl_eq_ker_rightHom, Subgroup.mem_subgroupOf, Subtype.ext_iff,
        hf_apply, ← ι.ker_restrictNormalHom]
    · refine (MulEquiv.symm_apply_eq _).2 (Subtype.ext (Subtype.ext ?_))
      rw [MonoidHom.ofInjective_apply]
      simp [S, hf_apply]

end Tower

end TauCeti.ClassFieldTheory
