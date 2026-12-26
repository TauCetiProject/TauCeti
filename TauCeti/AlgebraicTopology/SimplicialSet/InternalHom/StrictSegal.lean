/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# Function complexes into strict Segal simplicial sets

If a simplicial map induces an isomorphism of homotopy categories, restriction along
it gives an isomorphism of function complexes into any strict Segal simplicial set.
Indeed, the homotopy category functor preserves binary products, so the nerve adjunction
can be used with an arbitrary parameter simplicial set.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory

universe u

namespace SSet

/-- A function complex with strict Segal target is strict Segal, since the essential
image of the nerve is an exponential ideal. -/
public instance (priority := low) isStrictSegal_ihom (K Q : SSet.{u}) [Q.IsStrictSegal] :
    ((ihom K).obj Q).IsStrictSegal :=
  mem_essImage_nerveFunctor_iff.1
    (ExponentialIdeal.exp_closed ((mem_essImage_nerveFunctor_iff (X := Q)).2 inferInstance) K)

variable {A B : SSet.{u}} (f : A ⟶ B) [IsIso (hoFunctor.map f)]

private lemma isIso_pre_app_nerveFunctor (C : Cat.{u, u}) :
    IsIso ((pre f).app (nerveFunctor.obj C)) := by
  refine isIso_of_yoneda_map_bijective _ fun Y ↦ ?_
  have : IsIso (hoFunctor.map (f ▷ Y)) := by
    have : IsIso (hoFunctor.map (f ▷ Y) ≫ prodComparison hoFunctor B Y) := by
      rw [prodComparison_natural_whiskerRight]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (prodComparison hoFunctor B Y)
  let e (K : SSet.{u}) := ((ihom.adjunction K).homEquiv Y (nerveFunctor.obj C)).symm.trans
    (nerveAdjunction.homEquiv _ C).symm
  have he : (fun g : Y ⟶ (ihom B).obj (nerveFunctor.obj C) ↦
      g ≫ (pre f).app (nerveFunctor.obj C)) =
      ((e B).trans ((asIso (hoFunctor.map (f ▷ Y))).homFromEquiv.symm.trans (e A).symm)) := by
    funext g
    apply (e A).eq_symm_apply.mpr
    exact (congrArg (nerveAdjunction.homEquiv _ C).symm
      (uncurry_pre_app _ g f)).trans (nerveAdjunction.homEquiv_naturality_left_symm _ _)
  rw [he]
  exact Equiv.bijective _

/-- Restriction along a map inducing an isomorphism on homotopy categories is an
isomorphism of function complexes into every strict Segal simplicial set. -/
public theorem isIso_pre_app_of_isIso_hoFunctor_map (Q : SSet.{u}) [Q.IsStrictSegal] :
    IsIso ((pre f).app Q) := by
  obtain ⟨C, ⟨e⟩⟩ := (mem_essImage_nerveFunctor_iff (X := Q)).2 inferInstance
  have := isIso_pre_app_nerveFunctor f C
  have : IsIso ((ihom B).map e.hom ≫ (pre f).app Q) := by
    rw [(pre f).naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((ihom B).map e.hom) _

end SSet
