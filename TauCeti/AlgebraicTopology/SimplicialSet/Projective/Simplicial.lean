/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Projective.Cotensor
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
public import TauCeti.CategoryTheory.Monoidal.Mod.Limits
import TauCeti.CategoryTheory.Adhesive.PullbackHom
import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Simplicial lifting for projective actions

Tensoring a projective cofibration with a simplicial monomorphism gives a
projective cofibration by the pushout-product construction. It lifts against
all underlying Kan fibrations when either input is trivial. By the tensor and
mapping space adjunction, this gives the corresponding corner conditions on
simplicial sets of equivariant maps.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet.Projective

open SimplicialAction

variable {G : SSet.{u}} [MonObj G] {K L : SSet.{u}} {A X E B : Mod SSet G}
  {i : K ⟶ L} {j : A ⟶ X} {p : E ⟶ B}

/-- Forgetting actions carries a cotensor pullback square to the corresponding pullback
square of ordinary mapping simplicial sets, preserving the corner map. -/
abbrev underlyingCotensorPullback (P : cotensorFunctor.PullbackObjObj i p) :
    internalHom.PullbackObjObj i p.hom where
  pt := P.pt.X
  fst := P.fst.hom
  snd := P.snd.hom
  isPullback := P.isPullback.map (Mod.forget G)
  π := P.π.hom
  π_fst := by
    have h := congrArg Mod.Hom.hom P.π_fst
    rw [Mod.comp_hom'] at h
    exact h
  π_snd := by
    have h := congrArg Mod.Hom.hom P.π_snd
    rw [Mod.comp_hom'] at h
    exact h

/-- The pushout-product of a simplicial monomorphism with a projective cofibration
is a projective cofibration. -/
theorem llp_rlp_monomorphisms_tensorFunctor_pushoutObjObjι [Mono i]
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    (Q : tensorFunctor.PushoutObjObj i j) :
    ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp Q.ι := by
  intro E B p hp
  let P := Functor.PullbackObjObj.ofHasPullback cotensorFunctor i p
  rw [cotensorAdjunction₂.hasLiftingProperty_iff Q P]
  exact hj _ ((underlyingCotensorPullback P).rlp_monomorphisms hp)

/-- The pushout-product of a simplicial monomorphism with a projective trivial cofibration
is a projective trivial cofibration. -/
theorem llp_fibrations_tensorFunctor_pushoutObjObjι_of_llp [Mono i]
    (hj : ((fibrations SSet).inverseImage (Mod.forget G)).llp j)
    (Q : tensorFunctor.PushoutObjObj i j) :
    ((fibrations SSet).inverseImage (Mod.forget G)).llp Q.ι := by
  intro E B p hp
  have : Fibration p.hom := (fibration_iff _).mpr hp
  let P := Functor.PullbackObjObj.ofHasPullback cotensorFunctor i p
  rw [cotensorAdjunction₂.hasLiftingProperty_iff Q P]
  exact hj _ ((fibration_iff _).mp (fibration_pullbackObjObjπ (underlyingCotensorPullback P)))

/-- The pushout-product of an anodyne extension with a projective cofibration is a
projective trivial cofibration. -/
theorem llp_fibrations_tensorFunctor_pushoutObjObjι_of_anodyne (hi : anodyneExtensions i)
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    (Q : tensorFunctor.PushoutObjObj i j) :
    ((fibrations SSet).inverseImage (Mod.forget G)).llp Q.ι := by
  intro E B p hp
  have : Fibration p.hom := (fibration_iff _).mpr hp
  let P := Functor.PullbackObjObj.ofHasPullback cotensorFunctor i p
  rw [cotensorAdjunction₂.hasLiftingProperty_iff Q P]
  exact hj _ (rlp_monomorphisms_pullbackObjObjπ hi (underlyingCotensorPullback P))

private lemma mapping_lifting (P : mappingFunctor.PullbackObjObj j p) (i : K ⟶ L)
    (h : ∀ Q : tensorFunctor.PushoutObjObj i j, HasLiftingProperty Q.ι p) :
    HasLiftingProperty i P.π := by
  -- The left action of `G` on simplicial sets is definitionally tensoring on the left.
  have : PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft SSet G) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorLeft G))
  let Q := Functor.PushoutObjObj.ofHasPushout tensorFunctor i j
  exact (mappingAdjunction₂.hasLiftingProperty_iff Q.flip P).mp (h Q)

/-- The corner map of equivariant mapping spaces for a projective cofibration and a map
whose underlying simplicial map is a Kan fibration is a Kan fibration. -/
theorem fibration_mappingFunctor_pullbackObjObjπ
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    [Fibration p.hom] (P : mappingFunctor.PullbackObjObj j p) :
    Fibration P.π := by
  rw [modelCategoryQuillen.fibration_iff]
  intro K L i hi
  exact mapping_lifting P i fun Q ↦
    llp_fibrations_tensorFunctor_pushoutObjObjι_of_anodyne (le_llp_rlp _ i hi) hj Q p
      (mem_fibrations p.hom)

/-- For a projective trivial cofibration and a map whose underlying simplicial map is a
Kan fibration, the mapping space corner lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_mappingFunctor_pullbackObjObjπ_of_llp
    (hj : ((fibrations SSet).inverseImage (Mod.forget G)).llp j)
    [Fibration p.hom] (P : mappingFunctor.PullbackObjObj j p) :
    (monomorphisms SSet).rlp P.π := by
  intro K L i hi
  rw [monomorphisms.iff] at hi
  exact mapping_lifting P i fun Q ↦
    llp_fibrations_tensorFunctor_pushoutObjObjι_of_llp hj Q p (mem_fibrations p.hom)

/-- When the underlying fibration is trivial, the mapping space corner lifts against
every simplicial monomorphism for any projective cofibration. -/
theorem rlp_monomorphisms_mappingFunctor_pullbackObjObjπ_of_rlp
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    (hp : (monomorphisms SSet).rlp p.hom) (P : mappingFunctor.PullbackObjObj j p) :
    (monomorphisms SSet).rlp P.π := by
  intro K L i hi
  rw [monomorphisms.iff] at hi
  exact mapping_lifting P i fun Q ↦ llp_rlp_monomorphisms_tensorFunctor_pushoutObjObjι hj Q p hp

end SSet.Projective
