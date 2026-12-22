/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient

/-!
# Outer action of the topological mapping class group

For a path-connected space, any self-homeomorphism induces an outer automorphism of the
fundamental group. Its class is independent of the chosen path to the image of the basepoint.
The action descends to isotopy classes, and through them to ambient isotopy classes, and commutes
with the path-independent isomorphism of outer automorphism groups induced by a change of
basepoint.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, §8.1.
-/

public section

namespace FundamentalGroup

open TauCeti

variable {X : Type*} [TopologicalSpace X] {x x' x'' : X}

/-- The outer class of the induced automorphism is independent of the chosen path. -/
theorem _root_.Homeomorph.outerAut_mk_homeomorphMulAutOfPath_eq (f : X ≃ₜ X) (δ δ' : Path x (f x)) :
    OuterAut.mk (f.homeomorphMulAutOfPath δ) = OuterAut.mk (f.homeomorphMulAutOfPath δ') := by
  have h := congrArg OuterAut.mk (Homeomorph.homeomorphMulAutOfPath_change f δ δ')
  have hinner : OuterAut.mk (MulAut.conj
      (fromPath (Path.Homotopic.Quotient.mk (δ.trans δ'.symm)))) = 1 :=
    OuterAut.mk_conj _
  simpa only [map_mul, hinner, one_mul] using h.symm

/-- Transport between outer automorphism groups along a basepoint-change path. -/
noncomputable def _root_.Path.outerAutMulEquivOfPath (σ : Path x x') :
    OuterAut (FundamentalGroup X x) ≃* OuterAut (FundamentalGroup X x') :=
  OuterAut.congr (fundamentalGroupMulEquivOfPath σ)

/-- Path transport of outer automorphisms is transport along the basepoint-change isomorphism. -/
theorem _root_.Path.outerAutMulEquivOfPath_eq_congr (σ : Path x x') :
    Path.outerAutMulEquivOfPath σ = OuterAut.congr (fundamentalGroupMulEquivOfPath σ) := by
  rfl

/-- Path transport evaluates on an outer class by conjugating its representative. -/
@[simp]
theorem _root_.Path.outerAutMulEquivOfPath_mk (σ : Path x x')
    (f : MulAut (FundamentalGroup X x)) :
    Path.outerAutMulEquivOfPath σ (f : OuterAut (FundamentalGroup X x)) =
      (MulAut.congr (fundamentalGroupMulEquivOfPath σ) f : OuterAut (FundamentalGroup X x')) :=
  OuterAut.congr_mk _ _

/-- The constant path induces identity transport on the outer automorphism group. -/
@[simp]
theorem _root_.Path.outerAutMulEquivOfPath_refl (x : X) :
    (Path.refl x).outerAutMulEquivOfPath = MulEquiv.refl (OuterAut (FundamentalGroup X x)) := by
  rw [Path.outerAutMulEquivOfPath, fundamentalGroupMulEquivOfPath_refl, OuterAut.congr_refl]

/-- Transport along concatenated paths is the composite of the two transports. -/
@[simp]
theorem _root_.Path.outerAutMulEquivOfPath_trans (σ : Path x x') (τ : Path x' x'') :
    Path.outerAutMulEquivOfPath (σ.trans τ) =
      (Path.outerAutMulEquivOfPath σ).trans (Path.outerAutMulEquivOfPath τ) := by
  simp only [Path.outerAutMulEquivOfPath, fundamentalGroupMulEquivOfPath_trans,
    OuterAut.congr_trans]

/-- Reversing a path inverts outer automorphism transport. -/
@[simp]
theorem _root_.Path.outerAutMulEquivOfPath_symm (σ : Path x x') :
    Path.outerAutMulEquivOfPath σ.symm = (Path.outerAutMulEquivOfPath σ).symm := by
  simp only [Path.outerAutMulEquivOfPath, fundamentalGroupMulEquivOfPath_symm, OuterAut.congr_symm]

/-- Transport between outer automorphism groups depends only on the two basepoints. -/
theorem _root_.Path.outerAutMulEquivOfPath_eq (σ τ : Path x x') :
    Path.outerAutMulEquivOfPath σ = Path.outerAutMulEquivOfPath τ := by
  have he : fundamentalGroupMulEquivOfPath σ =
      (fundamentalGroupMulEquivOfPath (σ.trans τ.symm)).trans
        (fundamentalGroupMulEquivOfPath τ) := by
    ext g : 1
    simp only [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm,
      MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [Path.outerAutMulEquivOfPath, he, OuterAut.congr_trans, fundamentalGroupMulEquivOfPath_eq_conj,
    OuterAut.congr_conj, Path.outerAutMulEquivOfPath]
  rfl

section PathConnected

variable [PathConnectedSpace X]

/-- The induced outer class, using the chosen path from the basepoint to its image. -/
private noncomputable def homeomorphOuterClass (x : X) (f : X ≃ₜ X) :
    OuterAut (FundamentalGroup X x) :=
  OuterAut.mk (Homeomorph.homeomorphMulAutOfPath f (PathConnectedSpace.somePath x (f x)))

private theorem homeomorphOuterClass_eq (f : X ≃ₜ X) (δ : Path x (f x)) :
    homeomorphOuterClass x f = OuterAut.mk (Homeomorph.homeomorphMulAutOfPath f δ) :=
  Homeomorph.outerAut_mk_homeomorphMulAutOfPath_eq f _ δ

/-- The homomorphism from self-homeomorphisms to outer automorphisms of the fundamental group. -/
noncomputable def _root_.TauCeti.homeomorphOuterAction (x : X) :
    (X ≃ₜ X) →* OuterAut (FundamentalGroup X x) where
  toFun := homeomorphOuterClass x
  map_one' := by
    rw [homeomorphOuterClass_eq (x := x) (1 : X ≃ₜ X) (Path.refl x),
      TauCeti.homeomorphMulAutOfPath_one, map_one]
  map_mul' f g := by
    let δ := PathConnectedSpace.somePath x (f x)
    let ε := PathConnectedSpace.somePath x (g x)
    rw [homeomorphOuterClass_eq (f * g) (δ.trans (ε.map f.continuous)),
      Homeomorph.homeomorphMulAutOfPath_mul, map_mul,
      ← homeomorphOuterClass_eq f δ, ← homeomorphOuterClass_eq g ε]

/-- The outer action can be evaluated along any path from the basepoint to its image. -/
theorem _root_.Homeomorph.homeomorphOuterAction_apply (f : X ≃ₜ X) (δ : Path x (f x)) :
    TauCeti.homeomorphOuterAction x f = OuterAut.mk (Homeomorph.homeomorphMulAutOfPath f δ) :=
  homeomorphOuterClass_eq f δ

/-- Homotopic self-homeomorphisms have the same outer action. -/
theorem _root_.ContinuousMap.Homotopy.homeomorphOuterAction_eq_of_homotopy {f g : X ≃ₜ X}
    (H : f.toContinuousMap.Homotopy g.toContinuousMap) (x : X) :
    TauCeti.homeomorphOuterAction x f = TauCeti.homeomorphOuterAction x g := by
  let δ := PathConnectedSpace.somePath x (f x)
  rw [Homeomorph.homeomorphOuterAction_apply f δ,
    Homeomorph.homeomorphOuterAction_apply g (δ.trans (H.evalAt x)),
    ContinuousMap.Homotopy.homeomorphMulAutOfPath_homotopy H]

/-- The action is trivial on a self-homeomorphism isotopic to the identity. -/
theorem _root_.Homeomorph.homeomorphOuterAction_eq_one_of_isotopic (f : X ≃ₜ X)
    (h : Isotopic f.toContinuousMap (ContinuousMap.id X)) :
    TauCeti.homeomorphOuterAction x f = 1 := by
  let H : f.toContinuousMap.Homotopy (1 : X ≃ₜ X).toContinuousMap := h.homotopic.some
  exact (ContinuousMap.Homotopy.homeomorphOuterAction_eq_of_homotopy H x).trans (map_one _)

/-- The action induced by isotopy classes of homeomorphisms on outer automorphisms. -/
noncomputable def _root_.TauCeti.mappingClassOuterAction (x : X) :
    MappingClassGroupFull X →* OuterAut (FundamentalGroup X x) :=
  MappingClassGroupFull.lift (TauCeti.homeomorphOuterAction x) fun f hf ↦
    Homeomorph.homeomorphOuterAction_eq_one_of_isotopic f hf

/-- The mapping class of a homeomorphism acts by the outer action of that homeomorphism. -/
@[simp]
theorem _root_.TauCeti.mappingClassOuterAction_mk_eq_homeomorphOuterAction (x : X) (f : X ≃ₜ X) :
    TauCeti.mappingClassOuterAction x (MappingClassGroupFull.mk X f) =
      TauCeti.homeomorphOuterAction x f := by
  rw [TauCeti.mappingClassOuterAction, MappingClassGroupFull.lift_mk]

/-- The action of ambient isotopy classes of homeomorphisms on outer automorphisms,
`Ψ_x : Mod^±(X) →* Out(π₁(X, x))`, through ordinary isotopy classes. -/
noncomputable def _root_.TauCeti.ambientMappingClassOuterAction (x : X) :
    AmbientMappingClassGroup X →* OuterAut (FundamentalGroup X x) :=
  (TauCeti.mappingClassOuterAction x).comp (AmbientMappingClassGroup.toMappingClassGroupFull X)

/-- The outer action of ambient mapping classes factors through ordinary mapping classes. -/
theorem _root_.TauCeti.ambientMappingClassOuterAction_eq_comp (x : X) :
    TauCeti.ambientMappingClassOuterAction x =
      (TauCeti.mappingClassOuterAction x).comp
        (AmbientMappingClassGroup.toMappingClassGroupFull X) :=
  (rfl)

/-- The ambient mapping class of a homeomorphism acts by the outer action of that
homeomorphism. -/
@[simp]
theorem _root_.TauCeti.ambientMappingClassOuterAction_mk (x : X) (f : X ≃ₜ X) :
    TauCeti.ambientMappingClassOuterAction x (QuotientGroup.mk f) =
      TauCeti.homeomorphOuterAction x f := by
  rw [TauCeti.ambientMappingClassOuterAction_eq_comp, MonoidHom.comp_apply,
    AmbientMappingClassGroup.toMappingClassGroupFull_mk,
    TauCeti.mappingClassOuterAction_mk_eq_homeomorphOuterAction]

/-- A representative homeomorphism acts by its induced outer automorphism. -/
theorem _root_.Homeomorph.mappingClassOuterAction_mk (f : X ≃ₜ X) (δ : Path x (f x)) :
    TauCeti.mappingClassOuterAction x (MappingClassGroupFull.mk X f) =
      OuterAut.mk (Homeomorph.homeomorphMulAutOfPath f δ) := by
  rw [TauCeti.mappingClassOuterAction, MappingClassGroupFull.lift_mk,
    Homeomorph.homeomorphOuterAction_apply f δ]

/-- A basepoint-fixing homeomorphism acts by the outer class of its based action. -/
theorem _root_.TauCeti.mappingClassOuterAction_mk_based (x : X)
    (f : MulAction.stabilizer (X ≃ₜ X) x) :
    TauCeti.mappingClassOuterAction x (MappingClassGroupFull.mk X f.val) =
      OuterAut.mk (TauCeti.basedHomeomorphAction x f) := by
  rw [TauCeti.basedHomeomorphAction_eq_homeomorphMulAutOfPath,
    Homeomorph.mappingClassOuterAction_mk]

/-- The final homeomorphism of an ambient isotopy has trivial outer action. -/
theorem _root_.TauCeti.homeomorphOuterAction_finalHomeomorph (x : X) (Φ : AmbientIsotopy X) :
    TauCeti.homeomorphOuterAction x Φ.finalHomeomorph = 1 :=
  Homeomorph.homeomorphOuterAction_eq_one_of_isotopic _ <|
    mem_isotopicToIdSubgroup.1 (finalHomeomorph_mem_isotopicToIdSubgroup Φ)

/-- The chosen change of basepoint carries the homeomorphism outer action to the one at the
new basepoint. -/
theorem _root_.Path.outerAutMulEquivOfPath_homeomorphOuterAction (σ : Path x x') (f : X ≃ₜ X) :
    σ.outerAutMulEquivOfPath (TauCeti.homeomorphOuterAction x f) =
      TauCeti.homeomorphOuterAction x' f := by
  let δ := PathConnectedSpace.somePath x (f x)
  let σf := σ.map f.continuous
  let ε := (σ.symm.trans δ).trans σf
  rw [Homeomorph.homeomorphOuterAction_apply f δ, Homeomorph.homeomorphOuterAction_apply f ε]
  simp only [QuotientGroup.mk'_apply, Path.outerAutMulEquivOfPath_mk]
  apply congrArg (fun g : MulAut (FundamentalGroup X x') ↦ (g : OuterAut (FundamentalGroup X x')))
  refine MulEquiv.ext fun a ↦ ?_
  have h := map_fundamentalGroupMulEquivOfPath f.toContinuousMap σ
    ((fundamentalGroupMulEquivOfPath σ).symm a)
  have h' : (fundamentalGroupMulEquivOfPath σf).symm (map f.toContinuousMap x' a) =
      map f.toContinuousMap x ((fundamentalGroupMulEquivOfPath σ).symm a) := by
    have h'' := congrArg (fundamentalGroupMulEquivOfPath σf).symm h
    simp only [σf, MulEquiv.apply_symm_apply] at h''
    -- The two group structures on the target agree only up to unfolding, so `erw` is needed.
    erw [MulEquiv.symm_apply_apply] at h''
    exact h''
  -- Evaluate the transported automorphism using the image and inverse of the basepoint path.
  change fundamentalGroupMulEquivOfPath σ
      (Homeomorph.homeomorphMulAutOfPath f δ ((fundamentalGroupMulEquivOfPath σ).symm a)) =
    Homeomorph.homeomorphMulAutOfPath f ε a
  simp only [Homeomorph.homeomorphMulAutOfPath_apply, ε, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_symm]
  erw [MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, h']

/-- The mapping class outer action is compatible with change of basepoint. -/
theorem _root_.Path.outerAutMulEquivOfPath_mappingClassOuterAction (σ : Path x x')
    (a : MappingClassGroupFull X) :
    σ.outerAutMulEquivOfPath (TauCeti.mappingClassOuterAction x a) =
      TauCeti.mappingClassOuterAction x' a := by
  obtain ⟨f, rfl⟩ := MappingClassGroupFull.mk_surjective a
  simpa only [TauCeti.mappingClassOuterAction, MappingClassGroupFull.lift_mk] using
    Path.outerAutMulEquivOfPath_homeomorphOuterAction σ f

end PathConnected

end FundamentalGroup
