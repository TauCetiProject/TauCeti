/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.TrivialFibration
public import TauCeti.AlgebraicTopology.Spectra.MappingSpace.LevelSmash
public import TauCeti.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import TauCeti.AlgebraicTopology.Spectra.Colimits
import TauCeti.AlgebraicTopology.Spectra.Limits

/-!
# Lifting tests for mapping spaces of symmetric spectra

Mapping out of a pushout product with a based monomorphism preserves the trivial-fibration
test. A Kan fibration suffices when the based map is anodyne.

For any spectrum map `p` and any class `S` of simplicial maps, it suffices to check the
relative mapping-space lifting test on generators of a left class. The specialization to
terminal `p` and all monomorphisms gives a trivial-fibration test for precomposition. Both
use Joël Riou's `ParametrizedAdjunction.hasLiftingProperty_iff` through the two adjunctions
for the simplicial tensor.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Proposition 3.3.5(1), Corollary 3.3.9 and §3.4.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- Transport the lifting property of the pullback-hom corner along the mapping-space
isomorphism. -/
private lemma rlp_monomorphisms_of_mappingSpacePullbackObjObj
    {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
    (Q : levelSmashBifunctor.PushoutObjObj i j)
    (h : (monomorphisms SSet.{0}).rlp (Q.mappingSpacePullbackObjObj (E := E)).π.right) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map Q.ι.op).app E).right := by
  let W := (monomorphisms SSet.{0}).rlp
  let e := (mappingSpaceLevelSmashIso Y L).inv.app E
  let t := eqToHom (Q.mappingSpacePullbackObjObj_pt (E := E))
  let m := (mappingSpaceBifunctor.map Q.ι.op).app E
  have hπ := congrArg forgetBasepoint.map (Q.mappingSpacePullbackObjObj_π (E := E))
  have square := (forgetBasepoint.map_comp (Q.mappingSpacePullbackObjObj (E := E)).π t).symm.trans
    (hπ.trans (forgetBasepoint.map_comp e m))
  refine (W.cancel_left_of_respectsIso (forgetBasepoint.map e) (forgetBasepoint.map m)).1 ?_
  refine (congrArg (fun f ↦ W f) square).mp ?_
  exact (W.cancel_right_of_respectsIso _ (forgetBasepoint.map t)).2 h

/-- If mapping into `E` sends `i` to a trivial fibration, it does the same for the pushout
product with any based monomorphism. -/
lemma rlp_monomorphisms_mappingSpaceBifunctor_map_app_pushoutObjObjι
    {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
    (hi : (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map i.op).app E).right)
    [Mono j.right] (Q : levelSmashBifunctor.PushoutObjObj i j) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map Q.ι.op).app E).right :=
  rlp_monomorphisms_of_mappingSpacePullbackObjObj Q
    (rlp_monomorphisms_pullbackObjObjπ_of_rlp j ((mappingSpaceBifunctor.map i.op).app E)
      hi Q.mappingSpacePullbackObjObj)

/-- If mapping into `E` sends `i` to a Kan fibration, its pushout product with a based
anodyne extension induces a trivial fibration on mapping spaces. -/
lemma rlp_monomorphisms_mappingSpaceBifunctor_map_app_pushoutObjObjι_of_anodyne
    {X Y E : SymmetricSpectrum} {i : X ⟶ Y} {K L : PointedSSet.{0}} {j : K ⟶ L}
    [Fibration ((mappingSpaceBifunctor.map i.op).app E).right]
    (hj : SSet.anodyneExtensions j.right) (Q : levelSmashBifunctor.PushoutObjObj i j) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map Q.ι.op).app E).right :=
  rlp_monomorphisms_of_mappingSpacePullbackObjObj Q
    (rlp_monomorphisms_pullbackObjObjπ j ((mappingSpaceBifunctor.map i.op).app E)
      hj Q.mappingSpacePullbackObjObj)

/-- Suppose that for each generator in `T`, the relative mapping-space corner against `p`
lifts against every map in `S`. Then the same holds for any map lifting on the left against
every map lifting on the right against the generators. One choice of corner per generator
suffices, and the conclusion applies to every choice. -/
lemma rlp_simplicialMappingSpace_pullbackObjObjπ_of_llp_rlp
    {T : MorphismProperty SymmetricSpectrum} {S : MorphismProperty SSet.{0}}
    {E F : SymmetricSpectrum} {p : E ⟶ F}
    (hT : ∀ ⦃X Y⦄ (i : X ⟶ Y), T i →
      ∃ R : simplicialMappingSpace.PullbackObjObj i p, S.rlp R.π)
    {A B : SymmetricSpectrum} {f : A ⟶ B} (hf : T.rlp.llp f)
    (R : simplicialMappingSpace.PullbackObjObj f p) : S.rlp R.π := by
  refine simplicialTensorCotensorAdjunction₂.rlp_pullbackObjObjπ_of_llp_rlp
    simplicialTensorMappingSpaceAdjunction₂ hT hf R ?_
  intro K L j _
  exact ⟨⟨Functor.PullbackObjObj.ofHasPullback simplicialCotensor j p⟩,
    ⟨Functor.PushoutObjObj.ofHasPushout simplicialTensor j f⟩,
    fun _ _ i _ ↦ ⟨Functor.PushoutObjObj.ofHasPushout simplicialTensor j i⟩⟩

/-- Suppose that mapping into `E` sends each generator in `T` to a trivial fibration of
underlying simplicial sets. Then this also holds for any map with the left lifting property
against every map with the right lifting property against the generators. -/
lemma rlp_monomorphisms_mappingSpaceBifunctor_map_app_of_llp_rlp
    {T : MorphismProperty SymmetricSpectrum} {E : SymmetricSpectrum}
    (hT : ∀ ⦃X Y⦄ (i : X ⟶ Y), T i →
      (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map i.op).app E).right)
    {A B : SymmetricSpectrum} {f : A ⟶ B} (hf : T.rlp.llp f) :
    (monomorphisms SSet.{0}).rlp ((mappingSpaceBifunctor.map f.op).app E).right := by
  let R {X Y : SymmetricSpectrum} (i : X ⟶ Y) :=
    Functor.PullbackObjObj.ofIsTerminal simplicialMappingSpace i
      (terminal.from E) terminalIsTerminal
  have h {X Y : SymmetricSpectrum} (i : X ⟶ Y) :
      (R i).π = ((mappingSpaceBifunctor.map i.op).app E).right := by
    simp only [R, Functor.PullbackObjObj.ofIsTerminal_π, simplicialMappingSpace_map_app,
      mappingSpaceBifunctor_map_app]
    rfl
  rw [← h f]
  refine rlp_simplicialMappingSpace_pullbackObjObjπ_of_llp_rlp ?_ hf (R f)
  intro X Y i hi
  exact ⟨R i, by rw [h]; exact hT i hi⟩

end TauCeti.SymmetricSpectrum
