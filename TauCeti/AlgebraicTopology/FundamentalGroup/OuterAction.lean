/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.HomeomorphPath
public import TauCeti.GroupTheory.Automorphism.Outer
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup

/-!
# Outer action of the topological mapping class group

For a path-connected space, any self-homeomorphism induces an outer automorphism of the
fundamental group. Its class is independent of the chosen path to the image of the basepoint.
The action descends to isotopy classes and commutes with the path-independent isomorphism
of outer automorphism groups induced by a change of basepoint.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, §8.1.
-/

public section

namespace FundamentalGroup

open TauCeti

variable {X : Type*} [TopologicalSpace X] {x x' : X}

/-- The outer class of the induced automorphism is independent of the chosen path. -/
theorem outerAut_mk_homeomorphMulAutOfPath_eq (f : X ≃ₜ X) (δ δ' : Path x (f x)) :
    OuterAut.mk (homeomorphMulAutOfPath f δ) = OuterAut.mk (homeomorphMulAutOfPath f δ') := by
  have h := congrArg OuterAut.mk (homeomorphMulAutOfPath_change f δ δ')
  have hinner : OuterAut.mk (MulAut.conj
      (fromPath (Path.Homotopic.Quotient.mk (δ.trans δ'.symm)))) = 1 :=
    OuterAut.mk_conj _
  simpa only [map_mul, hinner, one_mul] using h.symm

/-- Transport between outer automorphism groups along a basepoint-change path. -/
noncomputable def outerAutMulEquivOfPath (σ : Path x x') :
    OuterAut (FundamentalGroup X x) ≃* OuterAut (FundamentalGroup X x') :=
  OuterAut.congr (fundamentalGroupMulEquivOfPath σ)

/-- Transport between outer automorphism groups depends only on the two basepoints. -/
theorem outerAutMulEquivOfPath_eq (σ τ : Path x x') :
    outerAutMulEquivOfPath σ = outerAutMulEquivOfPath τ := by
  have he : fundamentalGroupMulEquivOfPath σ =
      (fundamentalGroupMulEquivOfPath (σ.trans τ.symm)).trans
        (fundamentalGroupMulEquivOfPath τ) := by
    ext g : 1
    simp only [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm,
      MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [outerAutMulEquivOfPath, he, OuterAut.congr_trans, fundamentalGroupMulEquivOfPath_eq_conj,
    OuterAut.congr_conj, outerAutMulEquivOfPath]
  rfl

section PathConnected

variable [PathConnectedSpace X]

/-- The induced outer class, using the chosen path from the basepoint to its image. -/
private noncomputable def homeomorphOuterClass (x : X) (f : X ≃ₜ X) :
    OuterAut (FundamentalGroup X x) :=
  OuterAut.mk (homeomorphMulAutOfPath f (PathConnectedSpace.somePath x (f x)))

private theorem homeomorphOuterClass_eq (f : X ≃ₜ X) (δ : Path x (f x)) :
    homeomorphOuterClass x f = OuterAut.mk (homeomorphMulAutOfPath f δ) :=
  outerAut_mk_homeomorphMulAutOfPath_eq f _ δ

/-- The homomorphism from self-homeomorphisms to outer automorphisms of the fundamental group. -/
noncomputable def homeomorphOuterAction (x : X) :
    (X ≃ₜ X) →* OuterAut (FundamentalGroup X x) where
  toFun := homeomorphOuterClass x
  map_one' := by
    rw [homeomorphOuterClass_eq (x := x) (1 : X ≃ₜ X) (Path.refl x),
      homeomorphMulAutOfPath_one, map_one]
  map_mul' f g := by
    let δ := PathConnectedSpace.somePath x (f x)
    let ε := PathConnectedSpace.somePath x (g x)
    rw [homeomorphOuterClass_eq (f * g) (δ.trans (ε.map f.continuous)),
      homeomorphMulAutOfPath_mul, map_mul,
      ← homeomorphOuterClass_eq f δ, ← homeomorphOuterClass_eq g ε]

/-- The outer action can be evaluated along any path from the basepoint to its image. -/
theorem homeomorphOuterAction_apply (f : X ≃ₜ X) (δ : Path x (f x)) :
    homeomorphOuterAction x f = OuterAut.mk (homeomorphMulAutOfPath f δ) :=
  homeomorphOuterClass_eq f δ

/-- Homotopic self-homeomorphisms have the same outer action. -/
theorem homeomorphOuterAction_eq_of_homotopy {f g : X ≃ₜ X}
    (H : (f : C(X, X)).Homotopy (g : C(X, X))) (x : X) :
    homeomorphOuterAction x f = homeomorphOuterAction x g := by
  let δ := PathConnectedSpace.somePath x (f x)
  rw [homeomorphOuterAction_apply f δ, homeomorphOuterAction_apply g (δ.trans (H.evalAt x)),
    homeomorphMulAutOfPath_homotopy H]

/-- The action is trivial on a self-homeomorphism isotopic to the identity. -/
theorem homeomorphOuterAction_eq_one_of_isotopic (f : X ≃ₜ X)
    (h : Isotopic (f : C(X, X)) (ContinuousMap.id X)) :
    homeomorphOuterAction x f = 1 := by
  let H : (f : C(X, X)).Homotopy ((1 : X ≃ₜ X) : C(X, X)) := h.homotopic.some
  exact (homeomorphOuterAction_eq_of_homotopy H x).trans (map_one _)

/-- The action induced by isotopy classes of homeomorphisms on outer automorphisms. -/
noncomputable def mappingClassOuterAction (x : X) :
    MappingClassGroupFull X →* OuterAut (FundamentalGroup X x) :=
  MappingClassGroupFull.lift (homeomorphOuterAction x) fun f hf ↦
    homeomorphOuterAction_eq_one_of_isotopic f hf

/-- A representative homeomorphism acts by its induced outer automorphism. -/
theorem mappingClassOuterAction_mk (f : X ≃ₜ X) (δ : Path x (f x)) :
    mappingClassOuterAction x (MappingClassGroupFull.mk X f) =
      OuterAut.mk (homeomorphMulAutOfPath f δ) := by
  rw [mappingClassOuterAction, MappingClassGroupFull.lift_mk, homeomorphOuterAction_apply f δ]

/-- A basepoint-fixing homeomorphism acts by the outer class of its based action. -/
theorem mappingClassOuterAction_mk_based (x : X) (f : MulAction.stabilizer (X ≃ₜ X) x) :
    mappingClassOuterAction x (MappingClassGroupFull.mk X f.val) =
      OuterAut.mk (basedHomeomorphAction x f) := by
  rw [basedHomeomorphAction_eq_homeomorphMulAutOfPath, mappingClassOuterAction_mk]

/-- The final homeomorphism of an ambient isotopy has trivial outer action. -/
theorem homeomorphOuterAction_finalHomeomorph (x : X) (Φ : AmbientIsotopy X) :
    homeomorphOuterAction x Φ.finalHomeomorph = 1 :=
  homeomorphOuterAction_eq_one_of_isotopic _ <|
    mem_isotopicToIdSubgroup.1 (finalHomeomorph_mem_isotopicToIdSubgroup Φ)

/-- The chosen change of basepoint carries the homeomorphism outer action to the one at the
new basepoint. -/
theorem outerAutMulEquivOfPath_homeomorphOuterAction (σ : Path x x') (f : X ≃ₜ X) :
    outerAutMulEquivOfPath σ (homeomorphOuterAction x f) = homeomorphOuterAction x' f := by
  let δ := PathConnectedSpace.somePath x (f x)
  let σf := σ.map f.continuous
  let ε := (σ.symm.trans δ).trans σf
  rw [homeomorphOuterAction_apply f δ, homeomorphOuterAction_apply f ε, outerAutMulEquivOfPath]
  refine (OuterAut.congr_mk (fundamentalGroupMulEquivOfPath σ) (homeomorphMulAutOfPath f δ)).trans
    (congrArg OuterAut.mk ?_)
  refine MulEquiv.ext fun a ↦ ?_
  have h := map_fundamentalGroupMulEquivOfPath (f : C(X, X)) σ
    ((fundamentalGroupMulEquivOfPath σ).symm a)
  have h' : (fundamentalGroupMulEquivOfPath σf).symm (map (f : C(X, X)) x' a) =
      map (f : C(X, X)) x ((fundamentalGroupMulEquivOfPath σ).symm a) := by
    simpa only [σf, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply] using
      congrArg (fundamentalGroupMulEquivOfPath σf).symm h
  -- Evaluate the transported automorphism using the image and inverse of the basepoint path.
  change fundamentalGroupMulEquivOfPath σ
      (homeomorphMulAutOfPath f δ ((fundamentalGroupMulEquivOfPath σ).symm a)) =
    homeomorphMulAutOfPath f ε a
  simp only [homeomorphMulAutOfPath_apply, ε, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, h']

/-- The mapping class outer action is compatible with change of basepoint. -/
theorem outerAutMulEquivOfPath_mappingClassOuterAction (σ : Path x x')
    (a : MappingClassGroupFull X) :
    outerAutMulEquivOfPath σ (mappingClassOuterAction x a) = mappingClassOuterAction x' a := by
  obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective a
  simpa only [mappingClassOuterAction, MappingClassGroupFull.lift_mk] using
    outerAutMulEquivOfPath_homeomorphOuterAction σ f

end PathConnected

end FundamentalGroup
