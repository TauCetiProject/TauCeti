/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Existence
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Instances.NNReal

/-!
# The identity component of the global Weil group

Let `K` be a number field with global Weil group `W_K`. This file proves that the homomorphism from
`W_K` to the absolute Galois group is an open quotient map whose kernel is the identity component
`W_K⁰`, so that `W_K / W_K⁰ ≃ Gal(Kˢ/K)`.

An element `w` of the kernel has its image in the subgroup `C_L` of `W_{L/K}`, for every finite
Galois extension `L/K`. It is also in the kernel over every larger `M`, so this image is a norm from
`C_M`. By the existence theorem of global class field theory every open subgroup of `C_L` contains
the norm group of some `M`. In a locally compact group the open subgroups intersect in the identity
component, so the image of `w` lies in the identity component of `C_L`. Hence `w` lies in every open
subgroup of `W_K`, and so in the identity component of `W_K`.

The homomorphism has dense image. It is surjective because the elements of norm one already have
dense image, and they form a compact group.

## Main definitions

* `TauCeti.ClassFieldTheory.globalWeilToAbsoluteEquiv K`: the isomorphism of topological groups
  `W_K / W_K⁰ ≃ Gal(Kˢ/K)`.

## Main results

* `TauCeti.ClassFieldTheory.ker_globalWeilToAbsolute`: the kernel of `W_K → Gal(Kˢ/K)` is the
  identity component.
* `TauCeti.ClassFieldTheory.exists_globalWeilAbsNorm_eq_one_and_globalWeilToAbsolute_eq`: every
  element of `Gal(Kˢ/K)` is the image of an element of `W_K` of norm one.
* `TauCeti.ClassFieldTheory.isOpenQuotientMap_globalWeilToAbsolute`: the homomorphism
  `W_K → Gal(Kˢ/K)` is an open quotient map.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters IX and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-! ### The kernel -/

/-- An element of `W_K` with trivial image in the absolute Galois group maps to `C_L` in
`W_{L/K}`. -/
private theorem exists_inl_eq_globalWeilToRelative (ι : L →ₐ[K] SeparableClosure K)
    {w : GlobalWeilGroup K} (hw : globalWeilToAbsolute K w = 1) :
    ∃ c, (relativeGlobalWeilExtension K L).inl c = ι.globalWeilToRelative w :=
  (relativeGlobalWeilExtension K L).rightHom_eq_one_iff.1 <| by
    rw [AlgHom.rightHom_globalWeilToRelative, hw, map_one]

/-- An element of `W_K` with trivial image in the absolute Galois group maps to the identity
component of `C_L` in `W_{L/K}`, for every finite Galois extension `L/K`. -/
theorem _root_.AlgHom.exists_mem_connectedComponentOfOne_inl_eq_globalWeilToRelative
    (ι : L →ₐ[K] SeparableClosure K) {w : GlobalWeilGroup K} (hw : globalWeilToAbsolute K w = 1) :
    ∃ c ∈ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 L) L),
      (relativeGlobalWeilExtension K L).inl c = ι.globalWeilToRelative w := by
  obtain ⟨c, hc⟩ := exists_inl_eq_globalWeilToRelative ι hw
  refine ⟨c, ?_, hc⟩
  refine Subgroup.mem_connectedComponentOfOne_iff_forall_openSubgroup.2 fun U ↦ ?_
  -- The class `c` is a norm from a finite extension `M/L`, Galois over `K`, whose norm group lies
  -- in `U`.
  obtain ⟨M, _, _, _, _, _, _, hM⟩ := exists_isGalois_range_ideleClassNormMap_le K U.isOpen
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (SeparableClosure K) := .of_algHom ι
  let f : M →ₐ[L] SeparableClosure K := IsSepClosed.lift
  have hf : (f.restrictScalars K).comp (IsScalarTower.toAlgHom K L M) = ι :=
    AlgHom.ext f.commutes
  obtain ⟨d, hd⟩ := exists_inl_eq_globalWeilToRelative (f.restrictScalars K) hw
  obtain ⟨b, hb⟩ :=
    (f.restrictScalars K).exists_relativeGlobalWeilTransition_globalWeilToRelative_eq_conj
      (IsScalarTower.toAlgHom K L M)
  have h := hb w
  rw [hf, ← hd, ← hc, AlgHom.relativeGlobalWeilTransition_toAlgHom,
    relativeGlobalWeilTransition_inl, ← map_inv, ← map_mul, ← map_mul,
    (relativeGlobalWeilExtension K L).inl_injective.eq_iff, mul_inv_cancel_comm b c] at h
  exact hM ⟨d, h⟩

variable (K)

/-- **The kernel of the homomorphism from the global Weil group to the absolute Galois group is the
identity component** of the global Weil group. -/
theorem ker_globalWeilToAbsolute :
    (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K).ker =
      Subgroup.connectedComponentOfOne (GlobalWeilGroup K) := by
  refine le_antisymm (fun w hw ↦ ?_) <|
    (globalWeilToAbsolute K).connectedComponentOfOne_le_ker
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  refine Subgroup.mem_connectedComponentOfOne_iff_forall_openSubgroup.2 fun U ↦ ?_
  -- `U` is the inverse image of an open subgroup of some `W_{L/K}`.
  obtain ⟨L, hL⟩ := exists_ker_globalWeilToRelative_subset K U.mem_nhds_one
  let p : GlobalWeilGroup K →* RelativeGlobalWeilGroup K L :=
    L.toIntermediateField.val.globalWeilToRelative
  obtain ⟨c, hc, hcw⟩ :=
    L.toIntermediateField.val.exists_mem_connectedComponentOfOne_inl_eq_globalWeilToRelative hw
  have hopen : IsOpen (U.toSubgroup.map p : Set (RelativeGlobalWeilGroup K L)) :=
    (AlgHom.isOpenQuotientMap_globalWeilToRelative _).isOpenMap _ U.isOpen
  obtain ⟨u, hu, huw⟩ := Subgroup.connectedComponentOfOne_le_of_isOpen hopen
    (Subgroup.map_connectedComponentOfOne_le
      (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous ⟨c, hc, rfl⟩)
  have h : u⁻¹ * w ∈ p.ker := (MonoidHom.eq_iff p).1 (huw.trans hcw).symm
  simpa using mul_mem hu (hL h)

variable {K} in
/-- An element of the global Weil group has trivial image in the absolute Galois group exactly when
it lies in the identity component. -/
theorem globalWeilToAbsolute_eq_one_iff_mem_connectedComponentOfOne {w : GlobalWeilGroup K} :
    globalWeilToAbsolute K w = 1 ↔ w ∈ Subgroup.connectedComponentOfOne (GlobalWeilGroup K) := by
  rw [← ker_globalWeilToAbsolute]
  exact MonoidHom.mem_ker.symm

/-! ### Surjectivity -/

variable {K} in
/-- **The elements of norm one of the global Weil group map onto the absolute Galois group.** -/
theorem exists_globalWeilAbsNorm_eq_one_and_globalWeilToAbsolute_eq (σ : AbsoluteGaloisGroup K) :
    ∃ w, globalWeilAbsNorm K w = 1 ∧ globalWeilToAbsolute K w = σ := by
  have hc : IsClosed (globalWeilToAbsolute K '' (globalWeilAbsNorm K ⁻¹' {1})) :=
    (((isProperMap_globalWeilAbsNorm K).isCompact_preimage isCompact_singleton).image
      (globalWeilToAbsolute K).continuous).isClosed
  suffices h : σ ∈ closure (globalWeilToAbsolute K '' (globalWeilAbsNorm K ⁻¹' {1})) by
    rwa [hc.closure_eq] at h
  refine (mem_closure_iff_nhds_basis
    (NonarchimedeanGroup.nhds_hasBasis_isCompact_openSubgroup σ)).2 fun U _ ↦ ?_
  -- Choose `w` with image in `σ U`, and `z` with image in `U` and the same norm as `w`. Such a `z`
  -- exists because the norm maps open subgroups onto the connected group `ℝ>0`.
  obtain ⟨w, hw⟩ := (denseRange_globalWeilToAbsolute K).exists_mem_open (U.isOpen.smul σ)
    ⟨σ, 1, U.one_mem, mul_one σ⟩
  let V := U.comap (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K)
    (globalWeilToAbsolute K).continuous
  have hV : V.toSubgroup.map (globalWeilAbsNorm K) = ⊤ :=
    top_le_iff.1 <| Subgroup.connectedComponentOfOne_eq_top.ge.trans <|
      Subgroup.connectedComponentOfOne_le_of_isOpen <|
        (isOpenQuotientMap_globalWeilAbsNorm K).isOpenMap _ V.isOpen
  obtain ⟨z, hz, hzw⟩ : globalWeilAbsNorm K w ∈ V.toSubgroup.map (globalWeilAbsNorm K) :=
    hV ▸ Subgroup.mem_top _
  refine ⟨_, ⟨w * z⁻¹, ?_, rfl⟩, ?_⟩
  · simp [hzw]
  · rw [map_mul, map_inv, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← mul_assoc]
    exact U.mul_mem (Set.mem_smul_set_iff_inv_smul_mem.1 hw) (U.inv_mem hz)

/-- **The homomorphism from the global Weil group to the absolute Galois group is surjective.** -/
theorem globalWeilToAbsolute_surjective : Function.Surjective (globalWeilToAbsolute K) := fun σ ↦
  (exists_globalWeilAbsNorm_eq_one_and_globalWeilToAbsolute_eq σ).imp fun _ h ↦ h.2

/-- The homomorphism from the global Weil group to the Galois group of the algebraic closure is
surjective. -/
theorem globalWeilToAbsoluteGaloisGroup_surjective :
    Function.Surjective (globalWeilToAbsoluteGaloisGroup K) := fun σ ↦
  (globalWeilToAbsolute_surjective K (absoluteGaloisGroupRestrictEquiv K σ)).imp fun w h ↦
    (absoluteGaloisGroupRestrictEquiv K).injective (by simp [h])

/-- **The homomorphism from the global Weil group to the absolute Galois group is an open quotient
map.** -/
theorem isOpenQuotientMap_globalWeilToAbsolute : IsOpenQuotientMap (globalWeilToAbsolute K) := by
  have : CompactSpace (globalWeilAbsNorm K ⁻¹' {1}) := isCompact_iff_compactSpace.1 <|
    (isProperMap_globalWeilAbsNorm K).isCompact_preimage isCompact_singleton
  have hcont : Continuous fun w : globalWeilAbsNorm K ⁻¹' {1} ↦ globalWeilToAbsolute K w :=
    (globalWeilToAbsolute K).continuous.comp continuous_subtypeVal
  have hsurj : Function.Surjective fun w : globalWeilAbsNorm K ⁻¹' {1} ↦
      globalWeilToAbsolute K w := fun σ ↦
    let ⟨w, hw, h⟩ := exists_globalWeilAbsNorm_eq_one_and_globalWeilToAbsolute_eq σ
    ⟨⟨w, hw⟩, h⟩
  -- The restriction to the compact group of elements of norm one is already a quotient map.
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_comp continuous_subtypeVal (globalWeilToAbsolute K).continuous
      (hcont.isClosedMap.isQuotientMap hcont hsurj)

/-! ### The quotient by the identity component -/

/-- **The absolute Galois group is the quotient of the global Weil group by its identity
component**, as a topological group. -/
def globalWeilToAbsoluteEquiv :
    GlobalWeilGroup K ⧸ Subgroup.connectedComponentOfOne (GlobalWeilGroup K) ≃ₜ*
      AbsoluteGaloisGroup K :=
  (Subgroup.quotientContinuousMulEquivOfEq (ker_globalWeilToAbsolute K).symm).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective
      (globalWeilToAbsolute K : GlobalWeilGroup K →* AbsoluteGaloisGroup K)
      ((isOpenQuotientMap_globalWeilToAbsolute K).isOpenMap.isStrictMap
        (globalWeilToAbsolute K).continuous)
      (globalWeilToAbsolute_surjective K)

/-- The isomorphism `W_K / W_K⁰ ≃ Gal(Kˢ/K)` sends the coset of `w` to the image of `w`. -/
@[simp]
theorem globalWeilToAbsoluteEquiv_mk (w : GlobalWeilGroup K) :
    globalWeilToAbsoluteEquiv K w = globalWeilToAbsolute K w := by
  rw [globalWeilToAbsoluteEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.quotientContinuousMulEquivOfEq_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, MonoidHom.coe_ofClass]

/-- The inverse isomorphism `Gal(Kˢ/K) ≃ W_K / W_K⁰` sends the image of `w` to the coset of `w`. -/
@[simp]
theorem globalWeilToAbsoluteEquiv_symm_globalWeilToAbsolute (w : GlobalWeilGroup K) :
    (globalWeilToAbsoluteEquiv K).symm (globalWeilToAbsolute K w) = w := by
  rw [← globalWeilToAbsoluteEquiv_mk, ContinuousMulEquiv.symm_apply_apply]

end TauCeti.ClassFieldTheory
