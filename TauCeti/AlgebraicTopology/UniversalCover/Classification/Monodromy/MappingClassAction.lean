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
of the homeomorphism. The monodromy classification intertwines this action with the outer action
on permutation representations. In particular it restricts to a correspondence with transitive
permutation representations of positive degree when the base is semilocally simply connected.
-/

public section

namespace TauCeti.ConnectedCoverClass

universe u

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {n : ℕ}

private theorem image_mem_component (f : X ≃ₜ X) : f x ∈ connectedComponent x := by
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ _

private theorem monodromy_postcompose
    (f : X ≃ₜ X) (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (C.pullbackSelf f.symm (image_mem_component f.symm)).monodromyClass =
      MappingClassGroupFull.mk X f • C.monodromyClass := by
  let δ : Path x (f x) := PathConnectedSpace.somePath x (f x)
  let γ : Path x (f.symm x) :=
    ((δ.map f.symm.continuous).cast rfl (f.symm_apply_apply x).symm).symm
  obtain ⟨c, rfl⟩ := C.exists_mk_forgetNumbering_eq
  rw [monodromyClass_pullbackSelf _ f.symm γ, monodromyClass_mk_forgetNumbering,
    f.mappingClassGroupFull_mk_smul_conjugacyClass δ,
    MonoidHom.ConjugacyClass.pullback_conjugacyClass]
  rw [show f.symm.homeomorphMulAutOfPath γ = (f.homeomorphMulAutOfPath δ).symm from
    f.homeomorphMulAutOfPath_symm δ]

private theorem monodromy_pullback
    (f : X ≃ₜ X) (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (C.pullbackSelf f (image_mem_component f)).monodromyClass =
      MappingClassGroupFull.mk X f.symm • C.monodromyClass := by
  simpa only [Homeomorph.symm_symm] using monodromy_postcompose f.symm C

variable [LocallyPathConnectedSpace X]

private noncomputable def postcomposePerm (f : X ≃ₜ X) :
    Equiv.Perm (ConnectedCoverClass (X := TopCat.of X) x n) where
  toFun C := C.pullbackSelf f.symm (image_mem_component f.symm)
  invFun C := C.pullbackSelf f (image_mem_component f)
  left_inv C := monodromyClass_injective (by
    rw [monodromy_pullback, monodromy_postcompose, ← mul_smul, ← map_mul]
    simp [← Homeomorph.inv_def])
  right_inv C := monodromyClass_injective (by
    rw [monodromy_postcompose, monodromy_pullback, ← mul_smul, ← map_mul]
    simp [← Homeomorph.inv_def])

private theorem postcomposePerm_monodromy (f : X ≃ₜ X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (postcomposePerm f C).monodromyClass = MappingClassGroupFull.mk X f • C.monodromyClass :=
  monodromy_postcompose f C

private noncomputable def postcomposeHom (x : X) (n : ℕ) :
    (X ≃ₜ X) →* Equiv.Perm (ConnectedCoverClass (X := TopCat.of X) x n) where
  toFun := postcomposePerm
  map_one' := Equiv.ext fun C => monodromyClass_injective (by
    rw [postcomposePerm_monodromy]
    simp)
  map_mul' f g := Equiv.ext fun C => monodromyClass_injective (by
    rw [Equiv.Perm.mul_apply, postcomposePerm_monodromy, postcomposePerm_monodromy,
      postcomposePerm_monodromy, map_mul, mul_smul])

/-- A mapping class acts on covers by postcomposition of the covering projection. -/
noncomputable def mappingClassAction (x : X) (n : ℕ) :
    MappingClassGroupFull X →* Equiv.Perm (ConnectedCoverClass (X := TopCat.of X) x n) :=
  MappingClassGroupFull.lift (postcomposeHom x n) fun f hf =>
    Equiv.ext fun C => monodromyClass_injective (by
      have h := MappingClassGroupFull.mk_eq_one_iff.mpr hf
      rw [show postcomposeHom x n f = postcomposePerm f from rfl, postcomposePerm_monodromy, h]
      simp)

/-- A representative homeomorphism postcomposes the projection, equivalently pulling the
cover back along its inverse. -/
@[simp]
theorem mappingClassAction_mk (f : X ≃ₜ X) (C : ConnectedCoverClass (X := TopCat.of X) x n)
    (h : f.symm x ∈ connectedComponent x) :
    mappingClassAction x n (MappingClassGroupFull.mk X f) C = C.pullbackSelf f.symm h := by
  rw [mappingClassAction, MappingClassGroupFull.lift_mk]
  rfl

/-- The monodromy class comparison is equivariant for the mapping class group. -/
theorem monodromyClass_mappingClassAction (a : MappingClassGroupFull X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (mappingClassAction x n a C).monodromyClass = a • C.monodromyClass := by
  obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective a
  rw [mappingClassAction_mk f C (image_mem_component f.symm)]
  exact monodromy_postcompose f C


/-- Ambient mapping classes act on covers through their ordinary topological isotopy classes. -/
noncomputable def ambientMappingClassAction (x : X) (n : ℕ) :
    AmbientMappingClassGroup X →* Equiv.Perm (ConnectedCoverClass (X := TopCat.of X) x n) :=
  (mappingClassAction x n).comp (AmbientMappingClassGroup.toMappingClassGroupFull X)

/-- A representative of an ambient mapping class postcomposes the covering projection. -/
@[simp]
theorem ambientMappingClassAction_mk (f : X ≃ₜ X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n)
    (h : f.symm x ∈ connectedComponent x) :
    ambientMappingClassAction x n (QuotientGroup.mk f) C = C.pullbackSelf f.symm h := by
  rw [ambientMappingClassAction, MonoidHom.comp_apply,
    AmbientMappingClassGroup.toMappingClassGroupFull_mk, mappingClassAction_mk f C h]

/-- The monodromy class comparison is equivariant for the ambient mapping class group. -/
theorem monodromyClass_ambientMappingClassAction (a : AmbientMappingClassGroup X)
    (C : ConnectedCoverClass (X := TopCat.of X) x n) :
    (ambientMappingClassAction x n a C).monodromyClass = a • C.monodromyClass := by
  rw [ambientMappingClassAction, MonoidHom.comp_apply, ambientMappingClassGroup_smul_def,
    monodromyClass_mappingClassAction]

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
  (ambientMappingClassAction x n).comp (restrictComplAmbientMappingClassHom P)

/-- A representative acts by postcomposing the projection by its restriction to the complement. -/
@[simp]
theorem punctureMappingClassAction_mk
    {x : (Pᶜ : Set X)} {n : ℕ} (f : homeomorphPreservingSet P)
    (C : ConnectedCoverClass (X := TopCat.of (Pᶜ : Set X)) x n)
    (h : (restrictComplHomeomorph P f).symm x ∈ connectedComponent x) :
    punctureMappingClassAction (P := P) x n (QuotientGroup.mk f) C =
      C.pullbackSelf (restrictComplHomeomorph P f).symm h := by
  rw [punctureMappingClassAction, MonoidHom.comp_apply,
    restrictComplAmbientMappingClassHom_mk, ambientMappingClassAction_mk _ C h]

/-- Monodromy intertwines the action on punctured-complement covers with the action on
representation classes. -/
theorem monodromyClass_punctureMappingClassAction {x : (Pᶜ : Set X)} {n : ℕ}
    (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (C : ConnectedCoverClass (X := TopCat.of (Pᶜ : Set X)) x n) :
    (punctureMappingClassAction (P := P) x n a C).monodromyClass =
      punctureRepresentationAction (P := P) x (Equiv.Perm (Fin n)) a C.monodromyClass := by
  rw [punctureMappingClassAction, MonoidHom.comp_apply, punctureRepresentationAction_apply,
    monodromyClass_ambientMappingClassAction]

end TauCeti.ConnectedCoverClass
