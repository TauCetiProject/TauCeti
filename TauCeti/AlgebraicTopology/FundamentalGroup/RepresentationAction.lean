/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.FinitePunctures

/-!
# The mapping class action on conjugacy classes of representations

The outer action of a path-connected space gives an action of its topological mapping
class group on representations up to conjugation. Changing the basepoint gives a canonical
equivariant equivalence. The ambient mapping class group acts through its homomorphism to
the topological mapping class group. For finite punctures, restriction transports the
ambient action to isotopy classes on the compact space relative to the marks.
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

/-- The equivalence of representation classes depends only on the two basepoints. -/
theorem conjugacyClassEquivOfPath_eq (σ τ : Path x x') :
    σ.conjugacyClassEquivOfPath K = τ.conjugacyClassEquivOfPath K := by
  have h := congrArg (ConjugacyClass.congr (K := K))
    (fundamentalGroupMulEquivOfPath_eq_conj (σ.trans τ.symm))
  simp only [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm,
    ConjugacyClass.congr_trans, ConjugacyClass.congr_symm, ConjugacyClass.congr_conj] at h
  apply Equiv.ext
  intro c
  apply (τ.conjugacyClassEquivOfPath K).symm.injective
  have hc := congrArg (fun e : Equiv (ConjugacyClass (FundamentalGroup X x) K)
    (ConjugacyClass (FundamentalGroup X x) K) ↦ e c) h
  exact hc.trans ((τ.conjugacyClassEquivOfPath K).symm_apply_apply c).symm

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
theorem mappingClassGroupFull_mk_smul_conjugacyClass (f : X ≃ₜ X) (δ : Path x (f x))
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
  rw [mappingClassGroupFull_smul_def, mappingClassOuterAction_mk_based]
  exact (ConjugacyClass.outerAut_coe_smul _ _).trans (ConjugacyClass.smul_conjugacyClass _ _)

/-- The topological mapping class action commutes with homomorphisms of target groups. -/
theorem mappingClassGroupFull_smul_postcomp {L : Type*} [Group L] (f : K →* L)
    (a : MappingClassGroupFull X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    ConjugacyClass.postcomp f (a • c) = a • ConjugacyClass.postcomp f c := by
  simp only [mappingClassGroupFull_smul_def, ConjugacyClass.postcomp_outerAut_smul]

/-- Under a basepoint change, the actions of a topological mapping class agree. -/
theorem _root_.Path.conjugacyClassEquivOfPath_mappingClassGroupFull_smul (σ : Path x x')
    (a : MappingClassGroupFull X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    σ.conjugacyClassEquivOfPath K (a • c) = a • σ.conjugacyClassEquivOfPath K c := by
  rw [mappingClassGroupFull_smul_def, mappingClassGroupFull_smul_def,
    Path.conjugacyClassEquivOfPath, ConjugacyClass.congr_outerAut_smul]
  have h (b : OuterAut (FundamentalGroup X x)) :
      OuterAut.congr (fundamentalGroupMulEquivOfPath σ) b = σ.outerAutMulEquivOfPath b := by
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective b
    rw [OuterAut.congr_mk, Path.outerAutMulEquivOfPath_mk]
  rw [h, σ.outerAutMulEquivOfPath_mappingClassOuterAction]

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
theorem ambientMappingClassGroup_mk_smul_conjugacyClass (f : X ≃ₜ X) (δ : Path x (f x))
    (ρ : FundamentalGroup X x →* K) :
    (QuotientGroup.mk f : AmbientMappingClassGroup X) • ρ.conjugacyClass =
      (ρ.comp (f.homeomorphMulAutOfPath δ).symm.toMonoidHom).conjugacyClass := by
  rw [ambientMappingClassGroup_smul_def, AmbientMappingClassGroup.toMappingClassGroupFull_mk]
  exact mappingClassGroupFull_mk_smul_conjugacyClass f δ ρ

/-- The ambient mapping-class action is equivariant under changing the basepoint. -/
theorem _root_.Path.conjugacyClassEquivOfPath_ambientMappingClassGroup_smul (σ : Path x x')
    (a : AmbientMappingClassGroup X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    σ.conjugacyClassEquivOfPath K (a • c) = a • σ.conjugacyClassEquivOfPath K c := by
  simp only [ambientMappingClassGroup_smul_def,
    σ.conjugacyClassEquivOfPath_mappingClassGroupFull_smul]

/-- The ambient action commutes with homomorphisms of target groups. -/
theorem ambientMappingClassGroup_smul_postcomp {L : Type*} [Group L] (f : K →* L)
    (a : AmbientMappingClassGroup X) (c : ConjugacyClass (FundamentalGroup X x) K) :
    ConjugacyClass.postcomp f (a • c) = a • ConjugacyClass.postcomp f c := by
  simp only [ambientMappingClassGroup_smul_def, mappingClassGroupFull_smul_postcomp]

end TauCeti

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P : Set X}
variable [PathConnectedSpace (Pᶜ : Set X)] {K : Type*} [Group K]

/-- Mapping classes on the compact space relative to the marks act on representation
classes of the punctured complement, through restriction of ambient mapping classes. -/
def punctureRepresentationAction (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (x : (Pᶜ : Set X)) (K : Type*) [Group K] :
    (homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P) →*
      Equiv.Perm (ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :=
  (MulAction.toPermHom (AmbientMappingClassGroup (Pᶜ : Set X)) _).comp
    (restrictComplAmbientMappingClassEquiv hP hloc).toMonoidHom

/-- Compute the action of a marked-space homeomorphism by restricting to the punctured
complement and using its inverse fundamental-group automorphism. -/
theorem punctureRepresentationAction_mk (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    {x : (Pᶜ : Set X)} (f : homeomorphPreservingSet P)
    (δ : Path x (restrictComplHomeomorph P f x)) (ρ : FundamentalGroup (Pᶜ : Set X) x →* K) :
    punctureRepresentationAction hP hloc x K (QuotientGroup.mk f) ρ.conjugacyClass =
      MonoidHom.conjugacyClass
        (ρ.comp ((restrictComplHomeomorph P f).homeomorphMulAutOfPath δ).symm.toMonoidHom) := by
  rw [punctureRepresentationAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    restrictComplAmbientMappingClassEquiv_mk, MulAction.toPermHom_apply]
  exact ambientMappingClassGroup_mk_smul_conjugacyClass (restrictComplHomeomorph P f) δ ρ

/-- Transporting the basepoint inside the punctured complement intertwines the action of
mapping classes on the compact surface relative to the marks. -/
theorem punctureRepresentationAction_basepoint (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    {x x' : (Pᶜ : Set X)} (σ : Path x x')
    (a : homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P)
    (c : ConjugacyClass (FundamentalGroup (Pᶜ : Set X) x) K) :
    σ.conjugacyClassEquivOfPath K (punctureRepresentationAction hP hloc x K a c) =
      punctureRepresentationAction hP hloc x' K a (σ.conjugacyClassEquivOfPath K c) := by
  simp only [punctureRepresentationAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAction.toPermHom_apply]
  exact σ.conjugacyClassEquivOfPath_ambientMappingClassGroup_smul
    (restrictComplAmbientMappingClassEquiv hP hloc a) c

end TauCeti
