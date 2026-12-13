/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Relative

/-!
# The mapping class action on conjugacy classes of representations

The outer action of a path-connected space gives an action of its topological mapping
class group on representations up to conjugation. Changing the basepoint gives a canonical
equivariant equivalence. The ambient mapping class group acts through its homomorphism to
the topological mapping class group. For a marked set, restriction to the punctured complement
transports the ambient action to mapping classes relative to the marks.
-/

public noncomputable section

open FundamentalGroup MonoidHom Set

namespace Path

variable {X : Type*} [TopologicalSpace X] {x x' x'' : X}
variable (K : Type*) [Group K]

/-- Changing the basepoint along a path transports representations up to conjugation. -/
def conjugacyClassEquivOfPath (σ : Path x x') :
    ConjugacyClass (FundamentalGroup X x) K ≃ ConjugacyClass (FundamentalGroup X x') K :=
  ConjugacyClass.congr (fundamentalGroupMulEquivOfPath σ)

/-- On representatives, basepoint transport is precomposition with the reverse transport. -/
@[simp]
theorem conjugacyClassEquivOfPath_conjugacyClass (σ : Path x x') (ρ : FundamentalGroup X x →* K) :
    σ.conjugacyClassEquivOfPath K ρ.conjugacyClass =
      (ρ.comp (fundamentalGroupMulEquivOfPath σ).symm.toMonoidHom).conjugacyClass := by
  rw [conjugacyClassEquivOfPath, ConjugacyClass.congr_conjugacyClass]

/-- The constant path acts as identity on representation classes. -/
@[simp]
theorem conjugacyClassEquivOfPath_refl (x : X) :
    (Path.refl x).conjugacyClassEquivOfPath K = Equiv.refl _ := by
  rw [conjugacyClassEquivOfPath, fundamentalGroupMulEquivOfPath_refl, ConjugacyClass.congr_refl]

/-- Transport along concatenation is the composite of the two transports. -/
@[simp]
theorem conjugacyClassEquivOfPath_trans (σ : Path x x') (τ : Path x' x'') :
    (σ.trans τ).conjugacyClassEquivOfPath K =
      (σ.conjugacyClassEquivOfPath K).trans (τ.conjugacyClassEquivOfPath K) := by
  simp only [conjugacyClassEquivOfPath, fundamentalGroupMulEquivOfPath_trans,
    ConjugacyClass.congr_trans]

/-- Reversing a path inverts the equivalence of conjugacy classes. -/
@[simp]
theorem conjugacyClassEquivOfPath_symm (σ : Path x x') :
    σ.symm.conjugacyClassEquivOfPath K = (σ.conjugacyClassEquivOfPath K).symm := by
  simp only [conjugacyClassEquivOfPath, fundamentalGroupMulEquivOfPath_symm,
    ConjugacyClass.congr_symm]

/-- Basepoint transport commutes with homomorphisms of target groups. -/
theorem postcomp_conjugacyClassEquivOfPath {L : Type*} [Group L] (σ : Path x x') (f : K →* L)
    (c : ConjugacyClass (FundamentalGroup X x) K) :
    ConjugacyClass.postcomp f (σ.conjugacyClassEquivOfPath K c) =
      σ.conjugacyClassEquivOfPath L (ConjugacyClass.postcomp f c) := by
  rw [conjugacyClassEquivOfPath, conjugacyClassEquivOfPath, ConjugacyClass.postcomp_congr]

/-- The equivalence of representation classes depends only on the two basepoints. -/
theorem conjugacyClassEquivOfPath_eq (σ τ : Path x x') :
    σ.conjugacyClassEquivOfPath K = τ.conjugacyClassEquivOfPath K := by
  have h : (σ.trans τ.symm).conjugacyClassEquivOfPath K = Equiv.refl _ := by
    rw [conjugacyClassEquivOfPath, fundamentalGroupMulEquivOfPath_eq_conj,
      ConjugacyClass.congr_conj]
  rw [conjugacyClassEquivOfPath_trans, conjugacyClassEquivOfPath_symm] at h
  calc σ.conjugacyClassEquivOfPath K
      = ((σ.conjugacyClassEquivOfPath K).trans (τ.conjugacyClassEquivOfPath K).symm).trans
          (τ.conjugacyClassEquivOfPath K) := by
        rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
    _ = τ.conjugacyClassEquivOfPath K := by rw [h, Equiv.refl_trans]

end Path

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x x' : X}
variable {K : Type*} [Group K]

/-- The topological mapping class group acts on conjugacy classes via the outer action. -/
instance : MulAction (MappingClassGroupFull X) (ConjugacyClass (FundamentalGroup X x) K) :=
  MulAction.compHom _ (mappingClassOuterAction x)

/-- The action of a topological mapping class is the action of its induced outer class. -/
theorem mappingClassGroupFull_smul_def (a : MappingClassGroupFull X)
    (c : ConjugacyClass (FundamentalGroup X x) K) :
    a • c = mappingClassOuterAction x a • c := by
  rfl

/-- On representations, a homeomorphism acts by precomposition with the inverse
fundamental-group automorphism based using the supplied path. -/
theorem _root_.Homeomorph.mappingClassGroupFull_mk_smul_conjugacyClass
    (f : X ≃ₜ X) (δ : Path x (f x))
    (ρ : FundamentalGroup X x →* K) :
    MappingClassGroupFull.mk X f • ρ.conjugacyClass =
      (ρ.comp (f.homeomorphMulAutOfPath δ).symm.toMonoidHom).conjugacyClass := by
  rw [mappingClassGroupFull_smul_def, f.mappingClassOuterAction_mk δ]
  exact (ConjugacyClass.outerAut_coe_smul _ _).trans (ConjugacyClass.smul_conjugacyClass _ _)

/-- If the homeomorphism fixes the basepoint, it acts by the inverse of its based automorphism. -/
theorem mappingClassGroupFull_mk_smul_based (f : MulAction.stabilizer (X ≃ₜ X) x)
    (ρ : FundamentalGroup X x →* K) :
    MappingClassGroupFull.mk X f.val • ρ.conjugacyClass =
      (ρ.comp (basedHomeomorphAction x f).symm.toMonoidHom).conjugacyClass := by
  rw [basedHomeomorphAction_eq_homeomorphMulAutOfPath]
  exact f.val.mappingClassGroupFull_mk_smul_conjugacyClass _ ρ

/-- The topological mapping class action commutes with homomorphisms of target groups. -/
theorem postcomp_mappingClassGroupFull_smul {L : Type*} [Group L] (f : K →* L)
    (a : MappingClassGroupFull X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    ConjugacyClass.postcomp f (a • c) = a • ConjugacyClass.postcomp f c := by
  simp only [mappingClassGroupFull_smul_def, ConjugacyClass.postcomp_outerAut_smul]

/-- Under a basepoint change, the actions of a topological mapping class agree. -/
theorem _root_.Path.conjugacyClassEquivOfPath_mappingClassGroupFull_smul (σ : Path x x')
    (a : MappingClassGroupFull X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    σ.conjugacyClassEquivOfPath K (a • c) = a • σ.conjugacyClassEquivOfPath K c := by
  rw [mappingClassGroupFull_smul_def, mappingClassGroupFull_smul_def,
    Path.conjugacyClassEquivOfPath, ConjugacyClass.congr_outerAut_smul]
  rw [← Path.outerAutMulEquivOfPath_eq_congr, σ.outerAutMulEquivOfPath_mappingClassOuterAction]

/-- Ambient mapping classes act through their ordinary topological isotopy classes. -/
instance : MulAction (AmbientMappingClassGroup X) (ConjugacyClass (FundamentalGroup X x) K) :=
  MulAction.compHom _ (AmbientMappingClassGroup.toMappingClassGroupFull X)

/-- Ambient and ordinary mapping classes induce the same action under the forgetful map. -/
theorem ambientMappingClassGroup_smul_def (a : AmbientMappingClassGroup X)
    (c : ConjugacyClass (FundamentalGroup X x) K) :
    a • c = AmbientMappingClassGroup.toMappingClassGroupFull X a • c := by
  rfl

/-- The action of an ambient mapping class on a representative uses the inverse
fundamental-group automorphism of its homeomorphism. -/
theorem _root_.Homeomorph.ambientMappingClassGroup_mk_smul_conjugacyClass
    (f : X ≃ₜ X) (δ : Path x (f x))
    (ρ : FundamentalGroup X x →* K) :
    (QuotientGroup.mk f : AmbientMappingClassGroup X) • ρ.conjugacyClass =
      (ρ.comp (f.homeomorphMulAutOfPath δ).symm.toMonoidHom).conjugacyClass := by
  rw [ambientMappingClassGroup_smul_def, AmbientMappingClassGroup.toMappingClassGroupFull_mk]
  exact f.mappingClassGroupFull_mk_smul_conjugacyClass δ ρ

/-- The ambient mapping-class action is equivariant under changing the basepoint. -/
theorem _root_.Path.conjugacyClassEquivOfPath_ambientMappingClassGroup_smul (σ : Path x x')
    (a : AmbientMappingClassGroup X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    σ.conjugacyClassEquivOfPath K (a • c) = a • σ.conjugacyClassEquivOfPath K c := by
  simp only [ambientMappingClassGroup_smul_def,
    σ.conjugacyClassEquivOfPath_mappingClassGroupFull_smul]

/-- The ambient action commutes with homomorphisms of target groups. -/
theorem postcomp_ambientMappingClassGroup_smul {L : Type*} [Group L] (f : K →* L)
    (a : AmbientMappingClassGroup X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    ConjugacyClass.postcomp f (a • c) = a • ConjugacyClass.postcomp f c := by
  simp only [ambientMappingClassGroup_smul_def, postcomp_mappingClassGroupFull_smul]

end TauCeti

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {P : Set X}
variable [PathConnectedSpace (Pᶜ : Set X)] {K : Type*} [Group K]

/-- Mapping classes relative to the marks act on representation
classes of the punctured complement, through restriction of ambient mapping classes. -/
noncomputable def punctureRepresentationAction
    (x : (Pᶜ : Set X)) (K : Type*) [Group K] :
    (homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P) →*
      Equiv.Perm (ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :=
  (MulAction.toPermHom (AmbientMappingClassGroup (Pᶜ : Set X)) _).comp
    (restrictComplAmbientMappingClassHom P)

/-- A marked mapping class acts through its restriction to the punctured complement. -/
@[simp]
theorem punctureRepresentationAction_apply {x : (Pᶜ : Set X)}
    (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (c : ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :
    punctureRepresentationAction (P := P) x K a c =
      restrictComplAmbientMappingClassHom P a • c := by
  rw [punctureRepresentationAction, MonoidHom.comp_apply, MulAction.toPermHom_apply,
    MulAction.toPerm_apply]

/-- Compute the action of a marked-space homeomorphism by restricting to the punctured
complement and using its inverse fundamental-group automorphism. -/
theorem punctureRepresentationAction_mk
    {x : (Pᶜ : Set X)} (f : homeomorphPreservingSet P)
    (δ : Path x (restrictComplHomeomorph P f x)) (ρ : FundamentalGroup (Pᶜ : Set X) x →* K) :
    punctureRepresentationAction (P := P) x K (QuotientGroup.mk f) ρ.conjugacyClass =
      MonoidHom.conjugacyClass
        (ρ.comp ((restrictComplHomeomorph P f).homeomorphMulAutOfPath δ).symm.toMonoidHom) := by
  rw [punctureRepresentationAction_apply, restrictComplAmbientMappingClassHom_mk]
  exact (restrictComplHomeomorph P f).ambientMappingClassGroup_mk_smul_conjugacyClass δ ρ

/-- The action of mapping classes relative to the marks commutes with homomorphisms of
target groups. -/
theorem postcomp_punctureRepresentationAction {L : Type*} [Group L] (f : K →* L)
    {x : (Pᶜ : Set X)} (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (c : ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :
    ConjugacyClass.postcomp f (punctureRepresentationAction (P := P) x K a c) =
      punctureRepresentationAction (P := P) x L a (ConjugacyClass.postcomp f c) := by
  rw [punctureRepresentationAction_apply, punctureRepresentationAction_apply,
    postcomp_ambientMappingClassGroup_smul]

/-- Transporting the basepoint inside the punctured complement intertwines the action of
mapping classes relative to the marks. -/
theorem _root_.Path.conjugacyClassEquivOfPath_punctureRepresentationAction
    {x x' : (Pᶜ : Set X)} (σ : Path x x')
    (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (c : ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :
    σ.conjugacyClassEquivOfPath K (punctureRepresentationAction (P := P) x K a c) =
      punctureRepresentationAction (P := P) x' K a (σ.conjugacyClassEquivOfPath K c) := by
  rw [punctureRepresentationAction_apply, punctureRepresentationAction_apply]
  exact σ.conjugacyClassEquivOfPath_ambientMappingClassGroup_smul
    (restrictComplAmbientMappingClassHom P a) c

end TauCeti
