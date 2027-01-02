/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Acyclic.Map
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.CWType.Covering
import TauCeti.AlgebraicTopology.LocalCoefficient.UniversalCover
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
import TauCeti.AlgebraicTopology.Singular.Fibration.SimplyConnectedBase
import TauCeti.AlgebraicTopology.Singular.Twisted.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Twisted.QuotientCovering.QuasiIso
import TauCeti.Topology.Covering.Quotient.Pullback
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated

/-!
# Acyclic maps and homology with local coefficients

A map `f : X → Y` is acyclic if its homotopy fibres are acyclic spaces
(`ContinuousMap.IsAcyclicMap`). This file characterizes acyclic maps by homology.

* If `Y` is simply connected, `f` is acyclic exactly when it induces isomorphisms on integral
  homology (`ContinuousMap.isAcyclicMap_iff_isIso_singularHomologyMap`).
* If `Y` has CW type, `f` is acyclic exactly when its base change to every simply connected covering
  `E → Y` induces isomorphisms on integral homology
  (`ContinuousMap.isAcyclicMap_iff_forall_isIso_singularHomologyMap_pullbackSnd`).
* If `Y` is path-connected, `f` is acyclic exactly when it induces isomorphisms
  `Hₙ(X; f⁎L) ≅ Hₙ(Y; L)` for every ring `R`, every local coefficient system `L` of `R`-modules on
  `Y` and every `n` (`ContinuousMap.isAcyclicMap_iff_isIso_twistedHomologyMap`). It is enough to
  consider local systems of abelian groups
  (`ContinuousMap.isAcyclicMap_iff_isIso_twistedHomologyMap_int`).

Constant coefficients do not suffice when `Y` is not simply connected: the inclusion of a point in
the Poincaré homology sphere with a point removed is an integral homology isomorphism, but not an
acyclic map.

## Proof

Over a simply connected `Y`, one direction is
`ContinuousMap.IsAcyclicMap.isIso_singularHomologyMap`, and the other is the converse comparison
theorem for Serre fibrations over a simply connected base
(`TauCeti.TopCat.isIso_singularHomologyMap_preimageMap_singleton`), applied to the endpoint
fibration of the mapping-path replacement of `f`.

If `Y` is a path-connected CW complex, it has a universal cover `E → Y`, a quotient cover for
`G = π₁(Y)`, and `F = X ×_Y E` is a quotient cover of `X` for the same group. The homotopy fibres of
the projection `f' : F → E` are those of `f`, so `f` is acyclic exactly when `f'` is an integral
homology isomorphism. By `C(Y; L_D) ≅ (D ⊗ C(E))_G`, this implies that `f` is an isomorphism on
homology with coefficients in the local system `L_D` of every representation `D` of `G`, and it
follows from the case `D = ℤ[G]`. Every local system on `Y` is isomorphic to some `L_D`.

Both sides are invariant under weak homotopy equivalences, so the general case follows by pulling
the endpoint fibration of `f` back along a CW approximation of `Y`. So the characterization by local
coefficients needs no hypothesis that the spaces have CW type.

The criterion by simply connected coverings follows from the case of a simply connected target,
since base change along a covering does not change the homotopy fibres. It does assume that `Y` has
CW type, which ensures that every point of `Y` is in the image of a simply connected covering
(`TauCeti.CWType.exists_isCoveringMap_simplyConnectedSpace`).

All spaces and the fibres of all local systems lie in a single universe `u`; the ring `R` may lie in
any universe. Integral homology is taken with coefficients in `ULift ℤ`, as for
`TauCeti.IsAcyclicSpace`.

## References

* J.-C. Hausmann and D. Husemoller, *Acyclic maps*, Enseign. Math. (2) 25 (1979), 53–75, Section 1.
* C. Weibel, *The K-book*, Chapter IV, Section 1.
-/

public section

open CategoryTheory AlgebraicTopology Set TauCeti TauCeti.LocalCoefficientSystem

universe w u

namespace ContinuousMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A map to a simply connected space is acyclic exactly when it is an integral homology
isomorphism.** -/
theorem isAcyclicMap_iff_isIso_singularHomologyMap [SimplyConnectedSpace Y] (f : C(X, Y)) :
    f.IsAcyclicMap ↔ ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  refine ⟨fun hf ↦ hf.isIso_singularHomologyMap, fun h ↦ isAcyclicMap_iff.2 fun y ↦ ?_⟩
  -- The endpoint fibration of `f` is a homology isomorphism to the identity of `Y`, so its fibres,
  -- which are the homotopy fibres of `f`, have the homology of a point.
  let e : TopCat.of (MappingPathSpace f) ⟶ TopCat.of Y := TopCat.ofHom (MappingPathSpace.endpoint f)
  have he (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map e) := by
    have h₁ := (MappingPathSpace.isWeakHomotopyEquivalence_incl f).isIso_singularHomologyMap
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n
    have h₂ := h n
    rw [← MappingPathSpace.endpoint_comp_incl f, TopCat.ofHom_comp, Functor.map_comp] at h₂
    exact (isIso_comp_left_iff (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map
        (TopCat.ofHom (MappingPathSpace.incl f))) _).1 h₂
  have key (n : ℕ) := TauCeti.TopCat.isIso_singularHomologyMap_preimageMap_singleton
    (f := e) (p := e) (p' := 𝟙 (TopCat.of Y))
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
    (MorphismProperty.id_mem _ _) (ULift.{u} ℤ) (Category.comp_id e) n (fun q _ ↦ he q)
    (by have := he (n + 1); infer_instance) n le_rfl y
  have hpt : ContractibleSpace ((𝟙 (TopCat.of Y) : TopCat.of Y ⟶ _) ⁻¹' {y}) := by
    rw [TopCat.coe_id, preimage_id]
    infer_instance
  -- The fibre `e ⁻¹' {y}` is by definition the target of `MappingPathFiber.endpointHomeomorph`, the
  -- subspace of the points `p` with `endpoint f p = y`.
  exact (MappingPathFiber.endpointHomeomorph f y).toHomotopyEquiv.isAcyclicSpace_iff.2
    ((ContinuousMap.isAcyclicSpace_iff_of_isIso_singularHomologyMap _ key).2 inferInstance)

/-- **Acyclicity is detected on simply connected coverings.** A map `f : X → Y` to a space of CW
type is acyclic exactly when, for every covering `q : E → Y` with `E` simply connected, the
projection `X ×_Y E → E` is an integral homology isomorphism. -/
theorem isAcyclicMap_iff_forall_isIso_singularHomologyMap_pullbackSnd [CWType Y] (f : C(X, Y)) :
    f.IsAcyclicMap ↔ ∀ (E : TopCat.{u}) (q : E ⟶ TopCat.of Y) [SimplyConnectedSpace E],
      IsCoveringMap q → ∀ n,
        IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map
            (TopCat.pullbackSnd (TopCat.ofHom f) q)) := by
  have hsq (E : TopCat.{u}) (q : E ⟶ TopCat.of Y) (hq : IsCoveringMap q) :=
    (CommSq.isHomotopyCartesian_iff _).1 <|
      (TopCat.isPullback_pullbackSnd_pullbackFst (TopCat.ofHom f) q).flip.isHomotopyCartesian_of_bot
        hq.mem_serreFibrations
  refine ⟨fun hf E q _ hq ↦ (isAcyclicMap_iff_isIso_singularHomologyMap _).1
    (hf.of_isHomotopyCartesian (hsq E q hq)), fun h ↦ isAcyclicMap_iff.2 fun y ↦ ?_⟩
  obtain ⟨E, q, _, hq, e, rfl⟩ := CWType.exists_isCoveringMap_simplyConnectedSpace y
  -- The homotopy fibre of `f` over `q e` is weakly equivalent to that of the projection over `e`.
  exact ((isHomotopyCartesian_iff_forall_mappingPathFiber _).1 (hsq E q hq) e).isAcyclicSpace_iff.1
    (isAcyclicMap_iff.1 ((isAcyclicMap_iff_isIso_singularHomologyMap _).2 (h E q hq)) e)

/-- The characterization of acyclic maps by local coefficients over a path-connected CW complex, by
passage to the universal cover. -/
private theorem isAcyclicMap_iff_isIso_twistedHomologyMap_of_cwComplex {X Y : TopCat.{u}}
    [T2Space Y] [Topology.CWComplex (univ : Set Y)] [PathConnectedSpace Y] (f : X ⟶ Y) :
    f.hom.IsAcyclicMap ↔ ∀ (L : LocalCoefficientSystem.{u, u, u} (ULift.{u} ℤ) Y) (n : ℕ),
      IsIso (twistedHomologyMap f L n) := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  -- The universal cover `q : E → Y`, and its base change `F → X` along `f`.
  let q := UniversalCover.projTopHom y₀
  have hq := UniversalCover.isQuotientCoveringMap_projTopHom y₀
  -- The projections `TopCat.pullbackFst f q` and `TopCat.pullbackSnd f q` are by definition
  -- `Function.Pullback.fst` and `Function.Pullback.snd` on `f.Pullback q` with the subspace
  -- topology, so the base change of quotient covering maps applies to them.
  let := hq.pullbackMulAction f
  have hp : IsQuotientCoveringMap (TopCat.pullbackFst f q) (FundamentalGroup Y y₀) :=
    hq.pullback_fst f.hom.continuous
  let f' := TopCat.pullbackSnd f q
  have hf' (g : FundamentalGroup Y y₀) (x) : f' (g • x) = g • f' x := hq.snd_pullback_smul g x
  have hsq := TopCat.isPullback_pullbackSnd_pullbackFst f q
  -- `f` is acyclic exactly when `f' : F → E` is, that is, when `f'` is a homology isomorphism.
  have hac : f'.hom.IsAcyclicMap ↔ f.hom.IsAcyclicMap :=
    isAcyclicMap_iff_of_isHomotopyCartesian
      ((CommSq.isHomotopyCartesian_iff _).1 (hsq.flip.isHomotopyCartesian_of_bot
        (IsCoveringMap.mem_serreFibrations hq.isCoveringMap)))
      fun y ↦ let ⟨z, hz⟩ := hq.surjective y; ⟨z, by rw [← hz]⟩
  rw [← hac, isAcyclicMap_iff_isIso_singularHomologyMap]
  -- In terms of singular chains, `f'` is a homology isomorphism when it is a quasi-isomorphism.
  refine (quasiIso_singularChains_map_iff (ULift.{u} ℤ) f').symm.trans ?_
  refine ⟨fun h L n ↦ ?_, fun h ↦ ?_⟩
  · have := hp.quasiIso_twistedChainComplexMap hq (ULift.{u} ℤ) f' hf' f hsq.w.symm
      ((monodromyFunctor (ULift.{u} ℤ) Y y₀).obj L) h
    exact (isIso_twistedHomologyMap_iff_of_iso f
      (UniversalCover.associatedLocalSystemMonodromyIso y₀ (ULift.{u} ℤ) L) n).1
        ((quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance)
  · refine hp.quasiIso_singularChains_map hq (ULift.{u} ℤ) f' hf' f hsq.w.symm ?_
    exact (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 (h _ n)

/-- **Acyclic maps are the isomorphisms on homology with local coefficients in abelian groups**: a
map `f : X → Y` to a path-connected space is acyclic exactly when `Hₙ(X; f⁎L) ⟶ Hₙ(Y; L)` is an
isomorphism for every local system `L` of abelian groups on `Y` and every `n`. -/
theorem isAcyclicMap_iff_isIso_twistedHomologyMap_int [PathConnectedSpace Y] (f : C(X, Y)) :
    f.IsAcyclicMap ↔ ∀ (L : LocalCoefficientSystem.{u, u, u} (ULift.{u} ℤ) (TopCat.of Y)) (n : ℕ),
      IsIso (twistedHomologyMap (TopCat.ofHom f) L n) := by
  -- Replace `f` by its endpoint fibration `e`.
  let i : TopCat.of X ⟶ TopCat.of (MappingPathSpace f) := TopCat.ofHom (MappingPathSpace.incl f)
  let e : TopCat.of (MappingPathSpace f) ⟶ TopCat.of Y := TopCat.ofHom (MappingPathSpace.endpoint f)
  have hi : i.hom.IsWeakHomotopyEquivalence := MappingPathSpace.isWeakHomotopyEquivalence_incl f
  have he : TopCat.serreFibrations e :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
  have hie : i ≫ e = TopCat.ofHom f := by
    rw [← TopCat.ofHom_comp, MappingPathSpace.endpoint_comp_incl]
  -- Pull `e` back along a CW approximation `g : Y' → Y`.
  let g := sigmaCWApproximationMap (TopCat.of Y)
  have hg : g.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_sigmaCWApproximationMap _
  have : PathConnectedSpace (sigmaCWApproximation (TopCat.of Y)) :=
    hg.pathConnectedSpace_iff.2 inferInstance
  have hs := TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd he hg
  have hac : (TopCat.pullbackFst g e).hom.IsAcyclicMap ↔ f.IsAcyclicMap := by
    rw [isAcyclicMap_iff_of_isHomotopyCartesian
      ((CommSq.isHomotopyCartesian_iff _).1
        ((TopCat.isPullback_pullbackSnd_pullbackFst g e).isHomotopyCartesian_of_right he))
      hg.exists_joined, ← hi.isAcyclicMap.precomp_iff, ← TopCat.hom_comp, hie, TopCat.hom_ofHom]
  have key (L : LocalCoefficientSystem.{u, u, u} (ULift.{u} ℤ) (TopCat.of Y)) (n : ℕ) :
      IsIso (twistedHomologyMap (TopCat.pullbackFst g e) ((pullback g.hom).obj L) n) ↔
        IsIso (twistedHomologyMap (TopCat.ofHom f) L n) := by
    rw [← hg.isIso_twistedHomologyMap_comp_right_iff,
      ← (TopCat.isPullback_pullbackSnd_pullbackFst g e).w, ← hie,
      hs.isIso_twistedHomologyMap_comp_left_iff, hi.isIso_twistedHomologyMap_comp_left_iff]
  rw [← hac, isAcyclicMap_iff_isIso_twistedHomologyMap_of_cwComplex]
  refine ⟨fun h L n ↦ (key L n).1 (h _ n), fun h L n ↦ ?_⟩
  -- Every local system on `Y'` is isomorphic to the pullback of one on `Y`.
  have := isEquivalence_pullback (R := ULift.{u} ℤ) hg.isEquivalence_fundamentalGroupoidMap
  exact (isIso_twistedHomologyMap_iff_of_iso _ ((pullback g.hom).objObjPreimageIso L) n).1
    ((key _ n).2 (h _ n))

/-- **Acyclic maps are the isomorphisms on homology with all local coefficients.** A map
`f : X → Y` to a path-connected space is acyclic exactly when, for every ring `R`, every local
coefficient system `L` of `R`-modules on `Y` and every `n`, the map `Hₙ(X; f⁎L) ⟶ Hₙ(Y; L)` is an
isomorphism. The fibres of `L` lie in the universe of the spaces. -/
theorem isAcyclicMap_iff_isIso_twistedHomologyMap [PathConnectedSpace Y] (f : C(X, Y)) :
    f.IsAcyclicMap ↔ ∀ (R : Type w) [Ring R]
      (L : LocalCoefficientSystem.{w, u, u} R (TopCat.of Y)) (n : ℕ),
      IsIso (twistedHomologyMap (TopCat.ofHom f) L n) := by
  rw [isAcyclicMap_iff_isIso_twistedHomologyMap_int]
  refine ⟨fun h R _ L n ↦ (isIso_twistedHomologyMap_restrictScalars_iff _
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) L n).1 (h _ n), fun h L n ↦ ?_⟩
  -- `ULift ℤ` in the universe of `R` and in that of the spaces are isomorphic rings.
  exact (isIso_twistedHomologyMap_restrictScalars_iff _
    (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom : ULift.{w} ℤ →+* ULift.{u} ℤ)
    L n).1 (h _ _ n)

end ContinuousMap
