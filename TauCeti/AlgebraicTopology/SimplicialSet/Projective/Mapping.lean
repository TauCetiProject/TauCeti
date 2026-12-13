/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Projective.Simplicial

/-!
# Mapping out of a projectively cofibrant simplicial action

Mapping out of a projectively cofibrant action preserves Kan fibrations and trivial
fibrations. In particular, equivariant maps into a Kan complex form a Kan complex.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet.Projective

open SimplicialAction

variable {G : SSet.{u}} [MonObj G] {A X E B : Mod SSet G}
  {j : A ⟶ X} {p : E ⟶ B}

/-- The equivariant mapping space from an initial action is terminal. -/
noncomputable def isTerminal_ihom_of_isInitial (hA : IsInitial A) (E : Mod SSet G) :
    IsTerminal ((Mod.ihom A).obj E) := by
  have initial (K : SSet.{u}) : IsInitial ((Mod.tensorLeft A).obj K) := by
    have : (Mod.tensorRight (A := G) K).IsLeftAdjoint := (cotensorAdjunction K).isLeftAdjoint
    exact hA.isInitialObj (Mod.tensorRight K) A
  refine IsTerminal.ofUniqueHom (fun K ↦
    (Mod.ihomAdjunction A).homEquiv K E ((initial K).to E)) ?_
  intro K f
  apply ((Mod.ihomAdjunction A).homEquiv K E).symm.injective
  exact (initial K).hom_ext _ _

private lemma preservesTerminal_mappingFunctor (hA : IsInitial A) (E : Mod SSet G) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (mappingFunctor.flip.obj E) := by
  have : PreservesLimit (Functor.empty.{0} (Mod SSet G)ᵒᵖ) (mappingFunctor.flip.obj E) := by
    apply preservesLimit_of_preserves_limit_cone hA.op
    exact (isLimitMapConeEmptyConeEquiv _ _).symm (isTerminal_ihom_of_isInitial hA E)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal _

private noncomputable abbrev mappingPullbackOfIsInitial (j : A ⟶ X) (p : E ⟶ B)
    (hA : IsInitial A) : mappingFunctor.PullbackObjObj j p := by
  have := preservesTerminal_mappingFunctor hA E
  have := preservesTerminal_mappingFunctor hA B
  exact Functor.PullbackObjObj.ofIsInitial mappingFunctor j p hA

/-- Mapping out of a projectively cofibrant action preserves underlying Kan fibrations. -/
theorem fibration_ihom_map (hA : IsInitial A)
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    [Fibration p.hom] : Fibration ((Mod.ihom X).map p) :=
  fibration_mappingFunctor_pullbackObjObjπ hj (mappingPullbackOfIsInitial j p hA)

/-- Mapping out of a projectively cofibrant action preserves underlying trivial fibrations. -/
theorem rlp_monomorphisms_ihom_map (hA : IsInitial A)
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    (hp : (monomorphisms SSet).rlp p.hom) :
    (monomorphisms SSet).rlp ((Mod.ihom X).map p) :=
  rlp_monomorphisms_mappingFunctor_pullbackObjObjπ_of_rlp hj hp
    (mappingPullbackOfIsInitial j p hA)

/-- Equivariant maps from a projectively cofibrant action to an action with Kan underlying
simplicial set form a Kan complex. -/
theorem kanComplex_ihom (hA : IsInitial A)
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    (E : Mod SSet G) [E.X.KanComplex] : ((Mod.ihom X).obj E).KanComplex := by
  have : (Mod.ihom X).IsRightAdjoint := (Mod.ihomAdjunction X).isRightAdjoint
  have : Fibration (terminal.from E).hom :=
    (isFibrant_iff_of_isTerminal _ (terminalIsTerminal.isTerminalObj (Mod.forget G)
      (⊤_ Mod SSet G))).mp inferInstance
  exact (isFibrant_iff_of_isTerminal ((Mod.ihom X).map (terminal.from E))
    (terminalIsTerminal.isTerminalObj (Mod.ihom X) (⊤_ Mod SSet G))).mpr
      (fibration_ihom_map hA hj)

end SSet.Projective
