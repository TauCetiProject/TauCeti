/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Projective
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# Module functors preserve projective objects

A projective presentation of the acting unit gives an epimorphism `P ⊙ₗ m → m` when
acting on `m` preserves that particular epimorphism. For projective `m`, this splits.
Every functor preserves the splitting. If the target action is exact and the lineator
at `P, m` is invertible, its middle object is projective, so `F.obj m` is projective.
Neither source exactness nor preservation of epimorphisms by `F` is needed here.

Strong module functors have invertible lineators. For a lax module functor, a right
dual of the presenting object suffices. Enough projectives in the actor supplies a
presentation of the unit. To map a presentation, a projective unit cover acts on its
epimorphism by a split epimorphism in the exact source action. Its functorial image remains
split epic; strong lineators and the faithful target action reflect epimorphy. This needs
only left rigidity and preadditive source and target categories.

These results apply, in particular, to module functors between two finite exact
module categories, with enough projectives in the actor and the stated native
right-exact action hypotheses. This is Corollary 7.11.5 of EGNO with the authors'
2026-12-17 correction to printed p. 154: both module categories are finite.
The retract argument establishes the stronger local statement independently of
finiteness, abelianness, rigidity of the whole actor, or an assumed adjunction.

Target exactness cannot be omitted: finite-dimensional vector spaces act on finite-
dimensional modules over `k[ε]/(ε²)`, and `V ↦ V ⊗ₖ k` is a strong module functor.
It sends the projective unit to the nonprojective simple quotient. A section of
`k[ε]/(ε²) → k` would send `1` to `1 + aε`, killed by ε; but ε times this element
is ε, a contradiction. This target action is consequently not exact.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Lemma 7.6.1, printed p. 139, and Corollary 7.11.5, printed p. 154;
  authors' corrections, 2026-12-17, p. 7.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction

universe v₁ v₂ v₃ u₁ u₂ u₃



namespace TauCeti.ModuleFunctor

variable {R : Type*} [Semiring R]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  [EnoughProjectives C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  [IsExactModule C M] [IsExactModule C N]
  [∀ m : M, (actionRight C m).PreservesEpimorphisms]
  [∀ n : N, (actionRight C n).PreservesEpimorphisms]

/-- A strong module functor between preadditive exact module categories maps projective
presentations when the actor is left rigid with enough projectives and both action-right
families preserve epimorphisms. -/
@[expose] noncomputable def mapProjectivePresentation (F : ModuleFunctor R C M N) {m : M}
    (U : ProjectivePresentation m) : ProjectivePresentation (F.toFunctor.obj m) := by
  have := Functor.LeftLinear.preservesProjectiveObjects F.toFunctor (C := C)
  let W := (EnoughProjectives.presentation (𝟙_ C)).some
  have := IsExactModule.isSplitEpi_actionHomRight (C := C) W.p U.f
  have : Epi (F.toFunctor.map (W.p ⊴ₗ U.f)) := inferInstance
  have : Epi (W.p ⊴ₗ F.toFunctor.map U.f) := by
    have h : W.p ⊴ₗ F.toFunctor.map U.f =
        (Functor.LaxLeftLinear.μₗ F.toFunctor W.p U.p ≫
          F.toFunctor.map (W.p ⊴ₗ U.f)) ≫
          CategoryTheory.inv (Functor.LaxLeftLinear.μₗ F.toFunctor W.p m) := by
      calc
        W.p ⊴ₗ F.toFunctor.map U.f =
            (W.p ⊴ₗ F.toFunctor.map U.f ≫
              Functor.LaxLeftLinear.μₗ F.toFunctor W.p m) ≫
              CategoryTheory.inv (Functor.LaxLeftLinear.μₗ F.toFunctor W.p m) := by
                simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        _ = _ := by rw [Functor.LaxLeftLinear.μₗ_naturality_right]
    rw [h]
    infer_instance
  have := faithful_actionLeft_of_epi (D := N) W.f
  have : Epi (F.toFunctor.map U.f) :=
    (actionLeft N W.p).epi_of_epi_map (by
      -- Both endpoints occur in the dependent morphism type of the epi predicate;
      -- unfolding the curried action here identifies its objects and its map together.
      simpa only [actionLeft, curriedAction] using
        (inferInstance : Epi (W.p ⊴ₗ F.toFunctor.map U.f)))
  exact { p := F.toFunctor.obj U.p, f := F.toFunctor.map U.f }

@[simp]
theorem mapProjectivePresentation_p (F : ModuleFunctor R C M N) {m : M}
    (U : ProjectivePresentation m) : (F.mapProjectivePresentation U).p = F.toFunctor.obj U.p := by
  rfl

@[simp]
theorem mapProjectivePresentation_f (F : ModuleFunctor R C M N) {m : M}
    (U : ProjectivePresentation m) : (F.mapProjectivePresentation U).f = F.toFunctor.map U.f := by
  rfl

end TauCeti.ModuleFunctor
