/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Monodromy.Pullback
public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction

/-!
# Mapping classes acting on finite connected covers

Postcomposition of a cover projection by a self-homeomorphism descends to the isotopy class
of the homeomorphism, so `MappingClassGroupFull X` acts on classes of connected `n`-sheeted
covers of `X`. Ambient mapping classes act through `toMappingClassGroupFull`, and mapping
classes relative to a marked set `P` act on covers of the punctured complement `Pᶜ` through
restriction to the complement.

In each case the monodromy class comparison intertwines the action on covers with the matching
action on conjugacy classes of representations into `Equiv.Perm (Fin n)`. This is the
mapping-class action on finite covers of punctured surfaces, read off from their monodromy.

## Main declarations

* `TauCeti.ConnectedCoverClass.mappingClassAction`: the action of `MappingClassGroupFull X`
  on cover classes, also available as a `MulAction` instance.
* `TauCeti.ConnectedCoverClass.monodromyClass_mappingClassGroupFull_smul` and
  `TauCeti.ConnectedCoverClass.monodromyClass_ambientMappingClassGroup_smul`: monodromy is
  equivariant for ordinary and ambient mapping classes.
* `TauCeti.ConnectedCoverClass.punctureMappingClassAction` and
  `TauCeti.ConnectedCoverClass.monodromyClass_punctureMappingClassAction`: the action of marked
  mapping classes on covers of the punctured complement, and its monodromy equivariance.
-/

universe u

public section

namespace TauCeti.ConnectedCoverClass


variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {n : ℕ}

private theorem image_mem_component (f : X ≃ₜ X) : f x ∈ connectedComponent x := by
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

private theorem monodromy_postcompose
    (f : X ≃ₜ X) (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (C.pullbackSelf f.symm (image_mem_component f.symm)).monodromyClass =
      MappingClassGroupFull.mk X f • C.monodromyClass := by
  let δ : Path x (f x) := PathConnectedSpace.somePath x (f x)
  -- `γ` is the image of `δ` under `f.symm`, reversed. Computing the pullback along `f.symm`
  -- with this path lets `homeomorphMulAutOfPath_symm` identify its automorphism as the
  -- inverse of the automorphism of `f` along `δ`.
  let γ : Path x (f.symm x) := ((δ.map f.symm.continuous).cast rfl (f.symm_apply_apply x).symm).symm
  have hγ : f.symm.homeomorphMulAutOfPath γ = (f.homeomorphMulAutOfPath δ)⁻¹ :=
    f.homeomorphMulAutOfPath_symm δ
  obtain ⟨c, rfl⟩ := C.exists_mk_forgetNumbering_eq
  rw [monodromyClass_pullbackSelf _ f.symm γ, hγ, MulAut.inv_def, monodromyClass_mk_forgetNumbering,
    f.mappingClassGroupFull_mk_smul_conjugacyClass δ,
    MonoidHom.ConjugacyClass.pullback_conjugacyClass]

private theorem pullbackSelf_symm_pullbackSelf (f : X ≃ₜ X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (C.pullbackSelf f.symm (image_mem_component f.symm)).pullbackSelf f (image_mem_component f) =
      C := by
  rw [← pullbackSelf_trans]
  simp

/-- Homeomorphisms permute cover classes by postcomposing the covering projection. -/
private noncomputable def postcomposeHom (x : X) (n : ℕ) :
    (X ≃ₜ X) →* Equiv.Perm (ConnectedCoverClass (X := TopCat.of X) x n) where
  toFun f :=
    { toFun C := C.pullbackSelf f.symm (image_mem_component f.symm)
      invFun C := C.pullbackSelf f (image_mem_component f)
      left_inv := pullbackSelf_symm_pullbackSelf f
      right_inv C := by simpa using pullbackSelf_symm_pullbackSelf f.symm C }
  map_one' := Equiv.ext pullbackSelf_refl
  map_mul' f g := Equiv.ext fun C =>
    pullbackSelf_trans C f.symm g.symm (image_mem_component _) (image_mem_component _)

private theorem postcomposeHom_apply (f : X ≃ₜ X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    postcomposeHom x n f C = C.pullbackSelf f.symm (image_mem_component f.symm) :=
  rfl

variable [LocallyPathConnectedSpace X]

/-- A mapping class acts on covers by postcomposition of the covering projection. -/
noncomputable def mappingClassAction (x : X) (n : ℕ) :
    MappingClassGroupFull X →* Equiv.Perm (ConnectedCoverClass (X := TopCat.of X) x n) :=
  MappingClassGroupFull.lift (postcomposeHom x n) fun f hf =>
    Equiv.ext fun C => monodromyClass_injective (by
      rw [postcomposeHom_apply, monodromy_postcompose, MappingClassGroupFull.mk_eq_one_iff.mpr hf,
        one_smul, Equiv.Perm.coe_one, id_eq])

/-- The topological mapping class group acts on cover classes by postcomposition. -/
noncomputable instance : MulAction (MappingClassGroupFull X)
    (ConnectedCoverClass (X := TopCat.of X) x n) :=
  MulAction.compHom _ (mappingClassAction x n)

/-- The mapping class action homomorphism is the scalar action. -/
@[simp]
theorem mappingClassAction_apply (a : MappingClassGroupFull X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    mappingClassAction x n a C = a • C :=
  rfl

/-- A representative homeomorphism postcomposes the projection, equivalently pulling the
cover back along its inverse. -/
@[simp]
theorem mappingClassGroupFull_mk_smul (f : X ≃ₜ X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    MappingClassGroupFull.mk X f • C =
      C.pullbackSelf f.symm (by simp [PreconnectedSpace.connectedComponent_eq_univ]) := by
  rw [← mappingClassAction_apply, mappingClassAction, MappingClassGroupFull.lift_mk,
    postcomposeHom_apply]

/-- The monodromy class comparison is equivariant for the mapping class group. -/
@[simp]
theorem monodromyClass_mappingClassGroupFull_smul (a : MappingClassGroupFull X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (a • C).monodromyClass = a • C.monodromyClass := by
  obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective a
  rw [mappingClassGroupFull_mk_smul]
  exact monodromy_postcompose f C

/-- Ambient mapping classes act on cover classes through ordinary mapping classes. -/
noncomputable instance : MulAction (AmbientMappingClassGroup X)
    (ConnectedCoverClass (X := TopCat.of X) x n) :=
  MulAction.compHom _ (AmbientMappingClassGroup.toMappingClassGroupFull X)

/-- Ambient and ordinary mapping classes act on cover classes in the same way. -/
theorem ambientMappingClassGroup_smul_def (a : AmbientMappingClassGroup X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    a • C = AmbientMappingClassGroup.toMappingClassGroupFull X a • C :=
  rfl

/-- A representative of an ambient mapping class postcomposes the covering projection. -/
@[simp]
theorem ambientMappingClassGroup_mk_smul (f : X ≃ₜ X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (QuotientGroup.mk f : AmbientMappingClassGroup X) • C =
      C.pullbackSelf f.symm (by simp [PreconnectedSpace.connectedComponent_eq_univ]) := by
  rw [ambientMappingClassGroup_smul_def, AmbientMappingClassGroup.toMappingClassGroupFull_mk,
    mappingClassGroupFull_mk_smul]

/-- The monodromy class comparison is equivariant for the ambient mapping class group. -/
@[simp]
theorem monodromyClass_ambientMappingClassGroup_smul (a : AmbientMappingClassGroup X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (a • C).monodromyClass = a • C.monodromyClass := by
  rw [ambientMappingClassGroup_smul_def, TauCeti.ambientMappingClassGroup_smul_def,
    monodromyClass_mappingClassGroupFull_smul]

end TauCeti.ConnectedCoverClass

namespace TauCeti.ConnectedCoverClass

variable {X : Type u} [TopologicalSpace X]
  {P : Set X} [PathConnectedSpace (Pᶜ : Set X)] [LocallyPathConnectedSpace (Pᶜ : Set X)]

/-- Mapping classes relative to a marked set act on covers of the
punctured complement. -/
noncomputable def punctureMappingClassAction
    (x : (Pᶜ : Set X)) (n : ℕ) :
    (homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P) →*
      Equiv.Perm (ConnectedCoverClass (X := TopCat.of (Pᶜ : Set X)) x n) :=
  (MulAction.toPermHom (AmbientMappingClassGroup (Pᶜ : Set X)) _).comp
    (restrictComplAmbientMappingClassHom P)

/-- A marked mapping class acts through its restriction to the punctured complement. -/
@[simp]
theorem punctureMappingClassAction_apply {x : (Pᶜ : Set X)} {n : ℕ}
    (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (C : ConnectedCoverClass (X := TopCat.of (Pᶜ : Set X)) x n) :
    punctureMappingClassAction (P := P) x n a C = restrictComplAmbientMappingClassHom P a • C := by
  rw [punctureMappingClassAction, MonoidHom.comp_apply, MulAction.toPermHom_apply,
    MulAction.toPerm_apply]

/-- A representative acts by postcomposing the projection by its restriction to the complement. -/
theorem punctureMappingClassAction_mk
    {x : (Pᶜ : Set X)} {n : ℕ} (f : homeomorphPreservingSet P)
    (C : ConnectedCoverClass (X := TopCat.of (Pᶜ : Set X)) x n) :
    punctureMappingClassAction (P := P) x n (QuotientGroup.mk f) C =
      C.pullbackSelf (restrictComplHomeomorph P f).symm
        (by simp [PreconnectedSpace.connectedComponent_eq_univ]) := by
  rw [punctureMappingClassAction_apply, restrictComplAmbientMappingClassHom_mk,
    ambientMappingClassGroup_mk_smul]

/-- Monodromy intertwines the action on punctured-complement covers with the action on
representation classes. -/
theorem monodromyClass_punctureMappingClassAction {x : (Pᶜ : Set X)} {n : ℕ}
    (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (C : ConnectedCoverClass (X := TopCat.of (Pᶜ : Set X)) x n) :
    (punctureMappingClassAction (P := P) x n a C).monodromyClass =
      punctureRepresentationAction (P := P) x (Equiv.Perm (Fin n)) a C.monodromyClass := by
  rw [punctureMappingClassAction_apply, punctureRepresentationAction_apply,
    monodromyClass_ambientMappingClassGroup_smul]

end TauCeti.ConnectedCoverClass
