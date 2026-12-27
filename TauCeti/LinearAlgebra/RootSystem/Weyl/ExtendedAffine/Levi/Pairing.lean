/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Face

/-!
# The Iwahori–Weyl group of the root pairing of a standard Levi subgroup

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `J` be a set of simple
roots. The standard Levi subgroup `M_J` has its own root pairing, on the same lattices
(`RootPairing.Base.leviPairing`). This file compares its Iwahori–Weyl group with the group `N ⋊ W`
of `P`. It is the subgroup `N ⋊ W_J` (`RootPairing.Base.leviExtendedAffineWeylGroup`). The inclusion
`RootPairing.Base.leviInclusion` is compatible with the actions on the roots of `M_J`, with the
shifts of the fundamental alcoves, and with the automorphisms of `P` which permute the roots of
`M_J`. So the results on Iwahori–Weyl groups of root data apply to `M_J`.

The fundamental alcove of `M_J` contains that of `P`. An element of `N ⋊ W_J` can preserve the
former and move the latter, so the lengths for `M_J` and for `P` differ.

## Main definitions

* `RootPairing.Base.leviInclusion`: the inclusion of the Iwahori–Weyl group of `M_J` in `N ⋊ W`.

## Main results

* `RootPairing.Base.extendedAffineWeylGroup_leviPairing`: the Iwahori–Weyl group of the root pairing
  of `M_J` is `N ⋊ W_J`.
* `RootPairing.Base.mem_extendedAffineWeylGroup_leviPairing_iff`: if `J` is the set of simple roots
  vanishing on a dominant cocharacter `y`, this group consists of the elements of `N ⋊ W` whose
  linear part fixes `y`.
* `RootPairing.Base.alcoveShift_leviBase`: the shifts of the fundamental alcoves agree along the
  roots of `M_J`.
* `RootPairing.Base.leviInclusion_conjExtendedAffineWeylGroup`: compatibility with automorphisms.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3 (the Iwahori–Weyl group of a standard Levi
  subgroup).
-/

public section

open Function Set TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (b : P.Base) (J : Set b.support)

/-! ### The inclusion in the ambient group -/

/-- The Iwahori–Weyl group of the root pairing of `M_J` is a subgroup of `N ⋊ W`. -/
theorem extendedAffineWeylGroup_leviPairing_le :
    (b.leviPairing J).extendedAffineWeylGroup ≤ P.extendedAffineWeylGroup := fun f hf ↦ by
  rw [mem_extendedAffineWeylGroup_iff, coweightLattice_eq_top] at hf ⊢
  refine ⟨Subgroup.closure_mono ?_ hf.1, hf.2⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i, (b.leviPairing_coreflection J i).symm⟩

/-- **The inclusion of the Iwahori–Weyl group `N ⋊ W_J` of `M_J`** into `N ⋊ W`. -/
def leviInclusion : (b.leviPairing J).extendedAffineWeylGroup →* P.extendedAffineWeylGroup :=
  Subgroup.inclusion (b.extendedAffineWeylGroup_leviPairing_le J)

/-- The inclusion does not change the underlying affine automorphism. -/
@[simp]
theorem coe_leviInclusion (f : (b.leviPairing J).extendedAffineWeylGroup) :
    (b.leviInclusion J f : N ≃ᵃ[ℤ] N) = f :=
  (rfl)

/-- The inclusion of the Iwahori–Weyl group of `M_J` is injective. -/
theorem leviInclusion_injective : Injective (b.leviInclusion J) :=
  Subgroup.inclusion_injective _

variable {b J} in
/-- The image of the inclusion consists of the elements which lie in the subgroup for `M_J`. -/
theorem mem_range_leviInclusion_iff {f : P.extendedAffineWeylGroup} :
    f ∈ (b.leviInclusion J).range ↔ f.val ∈ (b.leviPairing J).extendedAffineWeylGroup :=
  ⟨by rintro ⟨g, rfl⟩; exact g.property, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

section

variable {b J}

/-- An element of `N ⋊ W_J` permutes the roots of `M_J` as it does as an element of `N ⋊ W`. -/
theorem coe_weylGroupToPerm_symm_leviPairing (f : (b.leviPairing J).extendedAffineWeylGroup)
    (i : leviRoots P b J) :
    ((((b.leviPairing J).weylGroupToPerm
      ((b.leviPairing J).extendedAffineWeylGroupToWeylGroup f)).symm i : leviRoots P b J) : ι) =
      (P.weylGroupToPerm
        (P.extendedAffineWeylGroupToWeylGroup (b.leviInclusion J f))).symm i := by
  refine P.root.injective (P.toPerfPair.injective (LinearMap.ext fun x ↦ ?_))
  have h := (b.leviPairing J).root'_linear_extendedAffineWeylGroup f i x
  rw [leviPairing_root', leviPairing_root', ← coe_leviInclusion,
    root'_linear_extendedAffineWeylGroup] at h
  exact h.symm

/-- The inclusion of `N ⋊ W_J` commutes with the action of an automorphism of `P` which permutes
the roots of `M_J`. -/
@[simp]
theorem leviInclusion_conjExtendedAffineWeylGroup {δ : P.Aut}
    (hδ : ∀ i, δ.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    (f : (b.leviPairing J).extendedAffineWeylGroup) :
    b.leviInclusion J ((b.leviPairing J).conjExtendedAffineWeylGroup (leviAut hδ) f) =
      P.conjExtendedAffineWeylGroup δ (b.leviInclusion J f) := by
  have h : (b.leviPairing J).coweightAffineHom (leviAut hδ) = P.coweightAffineHom δ :=
    AffineEquiv.ext fun x ↦ by simp
  exact Subtype.ext (by simp [h])

end

/-! ### The simple coroots of `J` -/

variable [Finite ι]

/-- The coroot lattice of the Levi subgroup of `J` is spanned by the simple coroots of `J`. -/
theorem corootSpan_leviPairing :
    (b.leviPairing J).corootSpan ℤ = Submodule.span ℤ (P.coroot '' (Subtype.val '' J)) := by
  rw [← b.image_coe_support_leviBase J, image_image]
  simpa using (b.leviBase J).span_int_coroot_support.symm

/-- The linear parts of the Iwahori–Weyl group of `M_J` are generated by the simple coreflections of
`J`. -/
theorem closure_range_coreflection_leviPairing :
    Subgroup.closure (range (b.leviPairing J).coreflection) =
      Subgroup.closure (P.coreflection '' (Subtype.val '' J)) := by
  rw [← (b.leviBase J).closure_range_coreflection_support, ← b.image_coe_support_leviBase J,
    image_image, image_eq_range]
  simp

/-- **The Iwahori–Weyl group of the root pairing of `M_J` is `N ⋊ W_J`.** -/
theorem extendedAffineWeylGroup_leviPairing [P.IsReduced] :
    (b.leviPairing J).extendedAffineWeylGroup = b.leviExtendedAffineWeylGroup J := by
  have htop (x : N) : x ∈ P.coweightLattice := P.coweightLattice_eq_top ▸ Submodule.mem_top
  have htop' (x : N) : x ∈ (b.leviPairing J).coweightLattice :=
    (b.leviPairing J).coweightLattice_eq_top ▸ Submodule.mem_top
  apply le_antisymm
  · intro f hf
    -- The simple coreflections of `J` are linear parts of elements of `N ⋊ W_J`.
    have hle : Subgroup.closure (P.coreflection '' (Subtype.val '' J)) ≤
        (b.leviExtendedAffineWeylGroup J).map AffineEquiv.linearHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨P.coweightAffineHom (weylGroup.ofIdx P j), ?_, ?_⟩
      · refine coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff.mpr ?_
        simpa using (weylCoxeterSystem P b).simple_mem_parabolic hj
      · rw [weylGroup.coe_ofIdx, coweightAffineHom_reflection]
        exact LinearEquiv.ext fun x ↦ rfl
    obtain ⟨g, hg, hgf⟩ := hle <| b.closure_range_coreflection_leviPairing J ▸
      ((b.leviPairing J).mem_extendedAffineWeylGroup_iff.mp hf).1
    have h : f = AffineEquiv.constVAdd ℤ N (f 0 - g 0) * g := AffineEquiv.ext fun x ↦ by
      rw [AffineEquiv.linearHom_apply] at hgf
      rw [AffineEquiv.coe_mul, comp_apply, f.apply_eq_linear_add x, g.apply_eq_linear_add x, hgf]
      rw [AffineEquiv.constVAdd_apply, vadd_eq_add]
      abel
    rw [h]
    exact mul_mem (constVAdd_mem_leviExtendedAffineWeylGroup_iff.mpr (htop _)) hg
  · intro f hf
    obtain ⟨x, -, w, hw, rfl⟩ := mem_leviExtendedAffineWeylGroup_iff.mp hf
    refine mul_mem ((b.leviPairing J).constVAdd_mem_extendedAffineWeylGroup_iff.mpr (htop' x)) ?_
    refine (weylCoxeterSystem P b).parabolic_le_iff (H := ((b.leviPairing J).extendedAffineWeylGroup
      |>.comap (P.coweightAffineHom.comp P.weylGroup.subtype))) |>.mpr (fun j hj ↦ ?_) hw
    rw [Subgroup.mem_comap, weylCoxeterSystem_simple, MonoidHom.comp_apply, Subgroup.subtype_apply,
      weylGroup.coe_ofIdx, coweightAffineHom_reflection]
    exact (b.leviPairing J).toAffineEquiv_mem_extendedAffineWeylGroup <|
      Subgroup.subset_closure ⟨⟨j, coe_mem_leviRoots hj⟩, b.leviPairing_coreflection J _⟩

variable {b} in
/-- **The stabilizer of a dominant cocharacter.** Let `y` be a dominant cocharacter and let `J` be
the set of simple roots vanishing on `y`. The elements of `N ⋊ W` whose linear part fixes `y` are
those of the Iwahori–Weyl group of `M_J`. -/
theorem mem_extendedAffineWeylGroup_leviPairing_iff {y : N}
    (hy : y ∈ dominantChamber P.flip b.flip) {f : N ≃ᵃ[ℤ] N} :
    f ∈ (b.leviPairing {j | P.root' j y = 0}).extendedAffineWeylGroup ↔
      f ∈ P.extendedAffineWeylGroup ∧ f.linear y = y := by
  set J : Set b.support := {j | P.root' j y = 0}
  refine ⟨fun hf ↦ ⟨b.extendedAffineWeylGroup_leviPairing_le J hf, ?_⟩, fun ⟨hf, hfy⟩ ↦ ?_⟩
  · -- The coreflections in the roots of `M_J` fix `y`.
    have hle : Subgroup.closure (range (b.leviPairing J).coreflection) ≤
        MulAction.stabilizer (N ≃ₗ[ℤ] N) y := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      have hi := (root'_eq_zero_iff_mem_leviRoots hy i).mpr i.property
      simp [coreflection_apply, hi]
    exact hle ((b.leviPairing J).mem_extendedAffineWeylGroup_iff.mp hf).1
  · have := b.isReduced
    have := b.flip.isReduced
    obtain ⟨w, hw⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
      (P.mem_extendedAffineWeylGroup_iff.mp hf).1
    have hwy : w ∈ MulAction.stabilizer P.flip.weylGroup y := (hw y).trans hfy
    rw [stabilizer_eq_closure_wallReflections P.flip b.flip hy] at hwy
    have hle : Subgroup.closure (wallReflections P.flip b.flip y) ≤
        (Subgroup.closure (range (b.leviPairing J).coreflection)).comap
          ((Equiv.weightHom P.flip).domRestrict P.flip.weylGroup) := by
      rw [Subgroup.closure_le]
      intro v hv
      obtain ⟨j, -, hjy, rfl⟩ := mem_wallReflections.mp hv
      refine Subgroup.subset_closure ⟨⟨j, (root'_eq_zero_iff_mem_leviRoots hy j).mp hjy⟩, ?_⟩
      rw [leviPairing_coreflection, coreflection_eq_flip_reflection]
      simp
    refine (b.leviPairing J).mem_extendedAffineWeylGroup_iff.mpr
      ⟨?_, (b.leviPairing J).coweightLattice_eq_top ▸ Submodule.mem_top⟩
    convert Subgroup.mem_comap.mp (hle hwy)
    exact LinearEquiv.ext fun z ↦ (hw z).symm.trans (Equiv.weightHom_apply_eq_smul P.flip w z).symm

variable {b J} in
/-- **The shifts of the fundamental alcove for `M_J`** are the shifts for `P` along the roots of
`M_J`. -/
@[simp]
theorem alcoveShift_leviBase (f : (b.leviPairing J).extendedAffineWeylGroup)
    (i : leviRoots P b J) :
    (b.leviBase J).alcoveShift f i = b.alcoveShift (b.leviInclusion J f) i := by
  classical
  simp only [alcoveShift_def, coe_weylGroupToPerm_symm_leviPairing, isPos_leviBase_iff,
    leviPairing_root', coe_leviInclusion]

end RootPairing.Base
