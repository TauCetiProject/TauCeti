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

variable {G : SSet.{u}} [MonObj G] {K L : SSet.{u}} {A X E B : Mod SSet G}
  {j : A ⟶ X} {p : E ⟶ B}

private lemma mapping_lifting_of_initial (hA : IsInitial A) (i : K ⟶ L)
    (h : ∀ Q : tensorFunctor.PushoutObjObj i j, HasLiftingProperty Q.ι p) :
    HasLiftingProperty i ((Mod.ihom X).map p) := by
  have : ((tensorFunctor (G := G)).obj K).IsLeftAdjoint := (cotensorAdjunction K).isLeftAdjoint
  have : ((tensorFunctor (G := G)).obj L).IsLeftAdjoint := (cotensorAdjunction L).isLeftAdjoint
  let Q := Functor.PushoutObjObj.ofIsInitialRight tensorFunctor i j hA
  exact ((Mod.ihomAdjunction X).hasLiftingProperty_iff i p).mp (h Q)

/-- Mapping out of a projectively cofibrant action preserves underlying Kan fibrations. -/
theorem fibration_ihom_map (hA : IsInitial A)
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    [Fibration p.hom] : Fibration ((Mod.ihom X).map p) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro K L i hi
  exact mapping_lifting_of_initial (j := j) hA i fun Q ↦
    llp_fibrations_pushout_of_anodyne (le_llp_rlp _ i hi) hj Q p (mem_fibrations p.hom)

/-- Mapping out of a projectively cofibrant action preserves underlying trivial fibrations. -/
theorem rlp_monomorphisms_ihom_map (hA : IsInitial A)
    (hj : ((monomorphisms SSet).rlp.inverseImage (Mod.forget G)).llp j)
    (hp : (monomorphisms SSet).rlp p.hom) :
    (monomorphisms SSet).rlp ((Mod.ihom X).map p) := by
  intro K L i hi
  have : Mono i := hi
  exact mapping_lifting_of_initial (j := j) hA i fun Q ↦ llp_rlp_monomorphisms_pushout hj Q p hp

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
