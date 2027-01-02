/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Covering
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict.Cat
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Base change of covering functors

For a strict pullback, lift the first component of an arrow with prescribed second
component. The comparison isomorphism transfers the result to pullbacks in `Cat`.
See Kerodon §4.2.3, tag 01QN.
-/

public section

open TauCeti StrictCategoricalPullback

namespace CategoryTheory.Functor

variable {E C D : Type*} [Category* E] [Category* C] [Category* D] (U : E ⥤ C)

/-- Pulling back a left covering along any functor gives a left covering. -/
instance isLeftCovering_π₂ (G : D ⥤ C) [U.IsLeftCovering] :
    (π₂ U G).IsLeftCovering where
  star_bijective X := by
    have project {Y : StrictCategoricalPullback U G} (φ : X ⟶ Y) :
        (π₂ U G).toPrefunctor.star X ⟨Y, φ⟩ = ⟨Y.snd, φ.snd⟩ := rfl
    have compatible {Y : StrictCategoricalPullback U G} (φ : X ⟶ Y) :
        U.toPrefunctor.star X.fst ⟨Y.fst, φ.fst⟩ = ⟨G.obj Y.snd, eqToHom X.eq ≫ G.map φ.snd⟩ :=
      (U.star_eq_iff_isHomLift _ _).mpr (IsHomLift.of_commsq _ _ _ rfl Y.eq (by simp))
    constructor
    · rintro ⟨⟨A, B, h⟩, φ⟩ ⟨⟨A', B', h'⟩, ψ⟩ e
      rw [project, project] at e
      obtain rfl := (Sigma.mk.inj e).1
      have hs := eq_of_heq (Sigma.mk.inj e).2
      have hf := (IsLeftCovering.star_bijective (U := U) X.fst).1
        ((compatible φ).trans (by rw [hs]; exact (compatible ψ).symm))
      obtain rfl : A = A' := (Sigma.mk.inj hf).1
      exact Sigma.ext rfl (heq_of_eq (hom_ext (eq_of_heq (Sigma.mk.inj hf).2) hs))
    · rintro ⟨B, g⟩
      obtain ⟨⟨A, f⟩, h⟩ := (U.isLeftCovering_iff.mp inferInstance X.fst
        (eqToHom X.eq ≫ G.map g)).exists
      have he := IsHomLift.codomain_eq U (eqToHom X.eq ≫ G.map g) f
      refine ⟨⟨⟨A, B, he⟩, ⟨f, g, ?_⟩⟩, project _⟩
      simpa using (IsHomLift.commSq U (eqToHom X.eq ≫ G.map g) f).w

/-- Pulling back a right covering along any functor gives a right covering. -/
instance isRightCovering_π₂ (G : D ⥤ C) [U.IsRightCovering] :
    (π₂ U G).IsRightCovering := by
  rw [isRightCovering_iff_bijective_costar]
  intro X
  have project {Y : StrictCategoricalPullback U G} (φ : Y ⟶ X) :
      (π₂ U G).toPrefunctor.costar X ⟨Y, φ⟩ = ⟨Y.snd, φ.snd⟩ := rfl
  have compatible {Y : StrictCategoricalPullback U G} (φ : Y ⟶ X) :
      U.toPrefunctor.costar X.fst ⟨Y.fst, φ.fst⟩ = ⟨G.obj Y.snd, G.map φ.snd ≫ eqToHom X.eq.symm⟩ :=
    (U.costar_eq_iff_isHomLift _ _).mpr (IsHomLift.of_commsq _ _ _ Y.eq rfl (by simp [map_fst_eq]))
  constructor
  · rintro ⟨⟨A, B, h⟩, φ⟩ ⟨⟨A', B', h'⟩, ψ⟩ e
    rw [project, project] at e
    obtain rfl := (Sigma.mk.inj e).1
    have hs := eq_of_heq (Sigma.mk.inj e).2
    have hf := (U.isRightCovering_iff_bijective_costar.mp inferInstance X.fst).1
      ((compatible φ).trans (by rw [hs]; exact (compatible ψ).symm))
    obtain rfl : A = A' := (Sigma.mk.inj hf).1
    exact Sigma.ext rfl (heq_of_eq (hom_ext (eq_of_heq (Sigma.mk.inj hf).2) hs))
  · rintro ⟨B, g⟩
    obtain ⟨⟨A, f⟩, h⟩ := (U.isRightCovering_iff.mp inferInstance X.fst
      (G.map g ≫ eqToHom X.eq.symm)).exists
    have he := IsHomLift.domain_eq U (G.map g ≫ eqToHom X.eq.symm) f
    refine ⟨⟨⟨A, B, he⟩, ⟨f, g, ?_⟩⟩, project _⟩
    apply (comp_eqToHom_iff X.eq _ _).mpr
    rw [IsHomLift.fac' U (G.map g ≫ eqToHom X.eq.symm) f]
    simp
    -- The target of g is the second projection of X by definition.
    rfl

section

universe v u

variable {A B S T : Cat.{v, u}} {top : A ⟶ B} {left : A ⟶ S} {right : B ⟶ T}
  {bottom : S ⟶ T}

/-- Left covering functors are stable under base change in the category of categories. -/
theorem IsLeftCovering.of_isPullback (sq : IsPullback top left right bottom)
    [right.toFunctor.IsLeftCovering] : left.toFunctor.IsLeftCovering := by
  have := (isoOfIsPullback sq).isIso_functor
  rw [← isoOfIsPullback_comp_π₂ sq]
  infer_instance

/-- Right covering functors are stable under base change in the category of categories. -/
theorem IsRightCovering.of_isPullback (sq : IsPullback top left right bottom)
    [right.toFunctor.IsRightCovering] : left.toFunctor.IsRightCovering := by
  -- On underlying functors, Cat.opEquivalence acts definitionally by Functor.op.
  have : (Cat.opEquivalence.functor.map right).toFunctor.IsLeftCovering :=
    IsRightCovering.op (U := right.toFunctor)
  exact ⟨IsLeftCovering.of_isPullback (sq.map Cat.opEquivalence.functor)⟩

end

end CategoryTheory.Functor
