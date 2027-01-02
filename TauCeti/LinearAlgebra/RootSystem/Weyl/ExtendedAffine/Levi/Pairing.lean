/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.FiniteWeyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.StandardCoweight

/-!
# The Iwahori–Weyl group of the root pairing of a standard Levi subgroup

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `J` be a set of simple
roots. The standard Levi subgroup `M_J` has its own root pairing, on the same lattices
(`RootPairing.Base.leviPairing`). This file compares its Iwahori–Weyl group with the group `N ⋊ W`
of `P`. It is the subgroup `N ⋊ W_J` (`RootPairing.Base.leviExtendedAffineWeylGroup`). The inclusion
`RootPairing.Base.leviInclusion` is compatible with the actions on the roots of `M_J` and with the
automorphisms of `P` which permute the roots of `M_J`. So the results on Iwahori–Weyl groups of root
data apply to `M_J`. The fundamental alcoves and the twisted norms are compared in
`TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Levi`.

## Main definitions

* `RootPairing.Base.leviInclusion`: the inclusion of the Iwahori–Weyl group of `M_J` in `N ⋊ W`.

## Main results

* `RootPairing.Base.extendedAffineWeylGroup_leviPairing`: the Iwahori–Weyl group of the root pairing
  of `M_J` is `N ⋊ W_J`.
* `RootPairing.Base.mem_extendedAffineWeylGroup_leviPairing_setOf_root'_eq_zero_iff`: if `J` is the
  set of simple roots vanishing on a dominant cocharacter `y`, this group consists of the elements
  of `N ⋊ W` whose linear part fixes `y`.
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

/-- The inclusion carries the translation by a cocharacter to the same translation. -/
@[simp]
theorem leviInclusion_cocharacterTranslation (x : Multiplicative N) :
    b.leviInclusion J ((b.leviPairing J).cocharacterTranslation x) = P.cocharacterTranslation x :=
  Subtype.ext (by simp)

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

/-- The inverse of an element of `N ⋊ W_J` permutes the roots of `M_J` as it does as an element of
`N ⋊ W`.

Not a `simp` lemma: `simp` unfolds `RootPairing.weylGroupToPerm` to `indexEquiv`. -/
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
  simpa only [LinearMap.toPerfPair_apply] using h.symm

/-- An element of `N ⋊ W_J` permutes the roots of `M_J` as it does as an element of `N ⋊ W`.

Not a `simp` lemma: `simp` unfolds `RootPairing.weylGroupToPerm` to `indexEquiv`. -/
theorem coe_weylGroupToPerm_leviPairing (f : (b.leviPairing J).extendedAffineWeylGroup)
    (i : leviRoots P b J) :
    ((b.leviPairing J).weylGroupToPerm
      ((b.leviPairing J).extendedAffineWeylGroupToWeylGroup f) i : ι) =
      P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup (b.leviInclusion J f)) i := by
  rw [← _root_.Equiv.symm_apply_eq, ← coe_weylGroupToPerm_symm_leviPairing,
    _root_.Equiv.symm_apply_apply]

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

/-! ### The subgroup `N ⋊ W_J` -/

variable [Finite ι]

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
        exact LinearEquiv.ext fun x ↦ by
          simpa using ((P.coreflection j).toAffineEquiv.apply_eq_linear_add x).symm
    obtain ⟨g, hg, hgf⟩ := hle <| b.closure_range_coreflection_leviPairing J ▸
      ((b.leviPairing J).mem_extendedAffineWeylGroup_iff.mp hf).1
    rw [AffineEquiv.linearHom_apply] at hgf
    rw [← AffineEquiv.trans_constVAdd_vsub_eq_of_linear_eq hgf.symm 0, ← AffineEquiv.mul_def]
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
theorem mem_extendedAffineWeylGroup_leviPairing_setOf_root'_eq_zero_iff {y : N}
    (hy : y ∈ dominantChamber P.flip b.flip) {f : N ≃ᵃ[ℤ] N} :
    f ∈ (b.leviPairing {j | P.root' j y = 0}).extendedAffineWeylGroup ↔
      f ∈ P.extendedAffineWeylGroup ∧ f.linear y = y := by
  set J : Set b.support := {j | P.root' j y = 0}
  have hJ : b.IsStandardCoweight J (-y) :=
    isStandardCoweight_iff_neg_mem_dominantChamber_and_forall_root'_eq_zero_iff.mpr
      ⟨(neg_neg y).symm ▸ hy, fun i ↦ by rw [map_neg, neg_eq_zero, Set.mem_ofPred_eq]⟩
  refine ⟨fun hf ↦ ⟨b.extendedAffineWeylGroup_leviPairing_le J hf, ?_⟩, fun ⟨hf, hfy⟩ ↦ ?_⟩
  · -- The coreflections in the roots of `M_J` fix `y`.
    have hle : Subgroup.closure (range (b.leviPairing J).coreflection) ≤
        MulAction.stabilizer (N ≃ₗ[ℤ] N) y := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      have hi : P.root' i y = 0 := by
        rw [← neg_eq_zero, ← map_neg]
        exact hJ.root'_eq_zero_iff.mpr i.property
      simp [coreflection_apply, hi]
    exact hle ((b.leviPairing J).mem_extendedAffineWeylGroup_iff.mp hf).1
  · obtain ⟨w, hw, hwf⟩ := P.mem_closure_range_coreflection_iff.mp
      (P.mem_extendedAffineWeylGroup_iff.mp hf).1
    have hpair (x : M) (z : N) :
        P.toLinearMap ((⟨w, hw⟩ : P.weylGroup) • x) (f.linear z) = P.toLinearMap x z := by
      rw [← hwf, ← P.toLinearMap_smul_weylGroupFlipEquiv_smul ⟨w, hw⟩ x z, weylGroupFlipEquiv_smul]
    obtain ⟨v, hv⟩ := (hJ.exists_weylGroup_leviPairing_smul_eq_iff ⟨w, hw⟩).mpr fun x ↦ by
      rw [map_neg, map_neg, ← hpair x y, hfy]
    refine (b.leviPairing J).mem_extendedAffineWeylGroup_iff.mpr
      ⟨(b.leviPairing J).mem_closure_range_coreflection_iff.mpr ⟨v, v.property, ?_⟩,
        (b.leviPairing J).coweightLattice_eq_top ▸ Submodule.mem_top⟩
    -- The elements `v` and `w` agree on the weights, so they agree on the coweights.
    refine LinearEquiv.ext fun z ↦ P.flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := MulAction.surjective v x
    simp only [LinearMap.toPerfPair_apply, flip_toLinearMap, LinearMap.flip_apply]
    rw [← weylGroupFlipEquiv_smul, ← b.leviPairing_toLinearMap J,
      toLinearMap_smul_weylGroupFlipEquiv_smul, b.leviPairing_toLinearMap J, hv, hpair]

end RootPairing.Base
