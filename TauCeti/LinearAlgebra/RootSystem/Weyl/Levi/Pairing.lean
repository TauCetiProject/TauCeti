/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Basic

/-!
# The root pairing of a standard Levi subgroup

Let `b` be a base of a root pairing `P` with weight space `M` and coweight space `N`, and let `J` be
a set of simple roots. The standard Levi subgroup `M_J` has the same maximal torus as the ambient
group, and its roots are the roots in the span of `J` (`TauCeti.leviRoots`). This file defines the
**root pairing of `M_J`** (`RootPairing.Base.leviPairing`): the spaces `M` and `N` and their pairing
are those of `P`, and only the roots and coroots are restricted. Its roots need not span, even if
those of `P` do.

If `P` is finite and crystallographic over a domain of characteristic zero, `J` is a base of this
root pairing (`RootPairing.Base.leviBase`), and a root of `M_J` is positive for it exactly when it
is positive for `b`. An automorphism of `P` which permutes the roots of `M_J` restricts to an
automorphism of the root pairing of `M_J` (`RootPairing.Base.leviAut`).

## Main definitions

* `RootPairing.Base.leviPairing`: the root pairing of `M_J`.
* `RootPairing.Base.leviBase`: its base `J`.
* `RootPairing.Base.leviAut`: the restriction of an automorphism.

## Main results

* `RootPairing.Base.isPos_leviBase_iff`: positivity for `J` is positivity for `b`.
* `RootPairing.Base.leviAut_mem_basedAut`: a based automorphism restricts to a based one.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003), II.1.7–1.8 (the root
  datum of a standard Levi subgroup).
-/

public section

open Function Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) (J : Set b.support)

/-- The reflection in a root of the Levi subgroup of `J` permutes the roots of this subgroup. -/
theorem reflectionPerm_mem_leviRoots_iff {i : ι} (hi : i ∈ leviRoots P b J) (j : ι) :
    P.reflectionPerm i j ∈ leviRoots P b J ↔ j ∈ leviRoots P b J := by
  rw [mem_leviRoots] at hi
  rw [mem_leviRoots, mem_leviRoots, root_reflectionPerm, reflection_apply_root]
  exact Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hi)

/-- **The root pairing of the standard Levi subgroup** of a set `J` of simple roots: the root
pairing on the same weight and coweight spaces, with the same pairing, whose roots are the roots in
the span of `J` and whose coroots are their coroots. -/
def leviPairing : RootPairing (leviRoots P b J) R M N where
  toLinearMap := P.toLinearMap
  root := (Embedding.subtype _).trans P.root
  coroot := (Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm i := Equiv.Perm.subtypePerm (P.reflectionPerm i)
    (b.reflectionPerm_mem_leviRoots_iff J i.property)
  reflectionPerm_root i j := P.reflectionPerm_root i j
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i j

@[simp]
theorem leviPairing_toLinearMap : (b.leviPairing J).toLinearMap = P.toLinearMap :=
  (rfl)

@[simp]
theorem leviPairing_root (i : leviRoots P b J) : (b.leviPairing J).root i = P.root i :=
  (rfl)

@[simp]
theorem leviPairing_coroot (i : leviRoots P b J) : (b.leviPairing J).coroot i = P.coroot i :=
  (rfl)

@[simp]
theorem coe_leviPairing_reflectionPerm (i j : leviRoots P b J) :
    ((b.leviPairing J).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  (rfl)

@[simp]
theorem leviPairing_pairing (i j : leviRoots P b J) :
    (b.leviPairing J).pairing i j = P.pairing i j :=
  (rfl)

@[simp]
theorem leviPairing_root' (i : leviRoots P b J) : (b.leviPairing J).root' i = P.root' i :=
  (rfl)

@[simp]
theorem leviPairing_coroot' (i : leviRoots P b J) : (b.leviPairing J).coroot' i = P.coroot' i :=
  (rfl)

@[simp]
theorem leviPairing_reflection (i : leviRoots P b J) :
    (b.leviPairing J).reflection i = P.reflection i := by
  ext x
  simp [reflection_apply]

@[simp]
theorem leviPairing_coreflection (i : leviRoots P b J) :
    (b.leviPairing J).coreflection i = P.coreflection i := by
  ext x
  simp [coreflection_apply]

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (b.leviPairing J).IsValuedIn S :=
  ⟨fun i j ↦ by simpa using P.exists_value (S := S) i j⟩

instance [P.IsReduced] : (b.leviPairing J).IsReduced :=
  ⟨fun i j hij ↦ IsReduced.eq_or_eq_neg (P := P) i j hij⟩

instance [P.flip.IsReduced] : (b.leviPairing J).flip.IsReduced :=
  ⟨fun i j hij ↦ IsReduced.eq_or_eq_neg (P := P.flip) i j hij⟩

/-! ### The base `J` -/

section Base

private theorem image_coe_preimage_leviRoots {X : Type*} (f : ι → X) :
    (fun i : leviRoots P b J ↦ f i) '' (Subtype.val ⁻¹' (Subtype.val '' J)) =
      f '' (Subtype.val '' J) := by
  have h : Subtype.val '' J ⊆ leviRoots P b J := image_subset_iff.mpr fun _ ↦ coe_mem_leviRoots
  rw [← image_image f, Subtype.image_preimage_coe, inter_eq_right.mpr h]

private theorem linearIndepOn_coe_preimage_leviRoots {X : Type*} [AddCommGroup X] [Module R X]
    {f : ι → X} (hf : LinearIndepOn R f b.support) :
    LinearIndepOn R (fun i : leviRoots P b J ↦ f i) (Subtype.val ⁻¹' (Subtype.val '' J)) := by
  refine LinearIndepOn.comp_of_image (hf.mono ?_) Subtype.val_injective.injOn
  exact (image_preimage_subset _ _).trans (image_subset_iff.mpr fun j _ ↦ j.property)

variable [CharZero R]

variable {b J} in
private theorem root_mem_or_neg_mem_closure_of_mem_leviRoots {i : ι} (hi : i ∈ leviRoots P b J) :
    P.root i ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' (Subtype.val '' J)) := by
  let := P.indexNeg
  refine (IsPos.or_neg b i).imp (root_mem_closure_of_isPos_of_mem_leviRoots · hi) fun h ↦ ?_
  have h' := root_mem_closure_of_isPos_of_mem_leviRoots h (J := J) <|
    (b.reflectionPerm_mem_leviRoots_iff J hi i).mpr hi
  simpa using h'

variable [Finite ι] [IsDomain R] [P.IsCrystallographic]

/-- **The base `J` of the root pairing of the standard Levi subgroup** of `J`. -/
noncomputable def leviBase : (b.leviPairing J).Base where
  support := (toFinite (Subtype.val ⁻¹' (Subtype.val '' J))).toFinset
  linearIndepOn_root := by
    rw [Finite.coe_toFinset]
    exact b.linearIndepOn_coe_preimage_leviRoots J b.linearIndepOn_root
  linearIndepOn_coroot := by
    rw [Finite.coe_toFinset]
    exact b.linearIndepOn_coe_preimage_leviRoots J b.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    have h := root_mem_or_neg_mem_closure_of_mem_leviRoots i.property
    rw [← b.image_coe_preimage_leviRoots J] at h
    rwa [Finite.coe_toFinset]
  coroot_mem_or_neg_mem i := by
    have h := root_mem_or_neg_mem_closure_of_mem_leviRoots (b := b.flip) (J := J)
      ((leviRoots_flip P b J).ge i.property)
    rw [Finite.coe_toFinset]
    exact (b.image_coe_preimage_leviRoots J P.coroot).symm ▸ h

variable {b J} in
/-- The simple roots of the Levi subgroup of `J` are those of `J`. -/
@[simp]
theorem mem_support_leviBase {i : leviRoots P b J} :
    i ∈ (b.leviBase J).support ↔ (i : ι) ∈ Subtype.val '' J := by
  simp [leviBase]

/-- The simple roots of the Levi subgroup of `J`, as roots of `P`. -/
theorem image_coe_support_leviBase :
    Subtype.val '' ((b.leviBase J).support : Set (leviRoots P b J)) = Subtype.val '' J := by
  simpa [leviBase] using b.image_coe_preimage_leviRoots J id

/-- **A root of the Levi subgroup of `J` is positive for the base `J` exactly when it is positive
for `b`.** -/
@[simp]
theorem isPos_leviBase_iff (i : leviRoots P b J) : (b.leviBase J).IsPos i ↔ b.IsPos i := by
  have himage : (b.leviPairing J).root '' (b.leviBase J).support =
      P.root '' (Subtype.val '' J) := by
    rw [← b.image_coe_support_leviBase J, image_image]
    simp
  rw [isPos_iff_root_mem_closure, himage, leviPairing_root]
  refine ⟨fun h ↦ b.isPos_iff_root_mem_closure.mpr (AddSubmonoid.closure_mono ?_ h),
    fun h ↦ root_mem_closure_of_isPos_of_mem_leviRoots h i.property⟩
  exact image_mono (image_subset_iff.mpr fun j _ ↦ j.property)

end Base

/-! ### Automorphisms -/

section Aut

variable {b J} {δ : P.Aut} (hδ : ∀ i, δ.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)

/-- **The restriction to the Levi subgroup of `J`** of an automorphism of `P` which permutes the
roots of this subgroup. It acts as before on the weight and coweight spaces. -/
def leviAut : (b.leviPairing J).Aut where
  weightMap := δ.weightMap
  coweightMap := δ.coweightMap
  indexEquiv := Equiv.Perm.subtypePerm δ.indexEquiv hδ
  weight_coweight_transpose := δ.weight_coweight_transpose
  root_weightMap := funext fun i ↦ congrFun δ.root_weightMap i
  coroot_coweightMap := funext fun i ↦ congrFun δ.coroot_coweightMap i
  bijective_weightMap := δ.bijective_weightMap
  bijective_coweightMap := δ.bijective_coweightMap

@[simp]
theorem weightEquiv_leviAut : (leviAut hδ).weightEquiv = δ.weightEquiv :=
  LinearEquiv.ext fun _ ↦ (rfl)

@[simp]
theorem coweightEquiv_leviAut : (leviAut hδ).coweightEquiv = δ.coweightEquiv :=
  LinearEquiv.ext fun _ ↦ (rfl)

@[simp]
theorem coe_leviAut_indexEquiv (i : leviRoots P b J) :
    ((leviAut hδ).indexEquiv i : ι) = δ.indexEquiv i :=
  (rfl)

@[simp]
theorem coe_leviAut_indexEquiv_symm (i : leviRoots P b J) :
    ((leviAut hδ).indexEquiv.symm i : ι) = δ.indexEquiv.symm i :=
  (rfl)

/-- **A based automorphism restricts to a based automorphism of the Levi subgroup.** -/
theorem leviAut_mem_basedAut [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    (hb : δ ∈ b.basedAut) : leviAut hδ ∈ (b.leviBase J).basedAut := by
  rw [mem_basedAut_iff_forall_mem_support] at hb ⊢
  intro i hi
  obtain ⟨j, -, hj⟩ := mem_support_leviBase.mp hi
  have hmem : δ.indexEquiv i ∈ b.support := hb i (hj ▸ j.property)
  exact mem_support_leviBase.mpr
    ⟨⟨_, hmem⟩, coe_mem_leviRoots_iff.mp ((hδ i).mpr i.property), rfl⟩

end Aut

end RootPairing.Base
