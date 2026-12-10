/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Gluing.Separated
import TauCeti.AlgebraicGeometry.Morphisms.PseudoProjective

/-!
# Pseudo-projectivity of a doubled scheme

Gluing two copies of a scheme along a nonclosed open gives a pseudo-projective and non-separated
morphism to the original scheme. Taking the punctured affine plane as the open gives the affine
plane with doubled origin.
-/

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

example (S : Scheme.{u}) : IsPseudoProjective (𝟙 S) := inferInstance

example (S : Scheme.{u}) (U : S.Opens) (hU : ¬ IsClosed (U : Set S)) :
    let f : pushout U.ι U.ι ⟶ S := pushout.desc (𝟙 S) (𝟙 S) rfl
    IsPseudoProjective f ∧ ¬ IsSeparated f := by
  let f : pushout U.ι U.ι ⟶ S := pushout.desc (𝟙 S) (𝟙 S) rfl
  have : QuasiCompact f := QuasiCompact.pushout_desc U.ι U.ι (𝟙 S) (𝟙 S) rfl
  have : MorphismProperty.ContainsIdentities @IsLocalIso.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have hi := MorphismProperty.id_mem @IsLocalIso.{u} S
  have : IsLocalIso f := IsZariskiLocalAtSource.pushout_desc U.ι U.ι (𝟙 S) (𝟙 S)
    rfl hi hi
  refine ⟨by simpa only [Category.comp_id] using IsPseudoProjective.of_comp f (𝟙 S), ?_⟩
  intro hf
  have := (IsSeparated.pushout_desc_iff U.ι U.ι (𝟙 S) (𝟙 S) rfl).mp hf
  have hcomp : IsClosedImmersion
      (pullback.lift U.ι U.ι (by rfl) ≫ pullback.fst (𝟙 S) (𝟙 S)) := inferInstance
  have : IsClosedImmersion U.ι := by
    simpa only [pullback.lift_fst] using hcomp
  exact hU (by simpa only [Scheme.Opens.range_ι] using U.ι.isClosedEmbedding.isClosed_range)
