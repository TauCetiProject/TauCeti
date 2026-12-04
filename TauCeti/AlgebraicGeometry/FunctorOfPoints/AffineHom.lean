/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Affine morphisms of functors on the algebraic affine site

A morphism `α : G ⟶ F` of presheaves on the algebraic affine site `(CommAlgCat R)ᵒᵖ` is *affine*
(`TauCeti.FunctorOfPoints.IsAffineHom`) if for every point `h_A ⟶ F` the pullback of `α` is
represented by an `R`-algebra, that is, `α` is relatively representable for the Yoneda embedding
(Mathlib's `Functor.relativelyRepresentable`). The definition uses relative representability, not
open or closed subfunctors.

Since `IsAffineHom` is an abbreviation for `yoneda.relativelyRepresentable`, Mathlib's API applies
directly: isomorphisms are affine (`Functor.relativelyRepresentable.of_isIso`), and affine
morphisms are stable under composition (`MorphismProperty.comp_mem`, from the `IsMultiplicative`
instance) and base change (`MorphismProperty.of_isPullback`, from the `IsStableUnderBaseChange`
instance). Every morphism `h_B ⟶ h_A` of representable functors is affine
(`isAffineHom_yoneda_map`), since algebras have pushouts. A morphism to `h_A` is affine exactly when
its source is representable (`isAffineHom_iff_isRepresentable`). In particular, since `h_R` is the
terminal functor (`isTerminalYonedaSelf`), the affine morphisms to the terminal functor are exactly
those from the functors `h_A` of `R`-algebras (`isAffineHom_from_terminal_iff`).

## References

* Demazure–Gabriel, *Groupes algébriques*, I, §2, no. 3.
* [Stacks Project, Section 01LQ](https://stacks.math.columbia.edu/tag/01LQ), for the relative
  spectrum in the locally ringed space setting.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- A morphism `α : G ⟶ F` of presheaves on the algebraic affine site is *affine* if its pullback
along every point `h_A ⟶ F` is represented by an algebra. -/
abbrev IsAffineHom {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : G ⟶ F) : Prop :=
  yoneda.relativelyRepresentable α

/-- A morphism `h_B ⟶ h_A` between representable functors is affine. -/
lemma isAffineHom_yoneda_map {A B : (CommAlgCat.{u} R)ᵒᵖ} (f : B ⟶ A) :
    IsAffineHom (yoneda.map f) :=
  Functor.relativelyRepresentable.map yoneda f

/-- A morphism to a representable functor `h_A` is affine iff its source is representable. -/
lemma isAffineHom_iff_isRepresentable {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    {A : (CommAlgCat.{u} R)ᵒᵖ} (α : G ⟶ yoneda.obj A) : IsAffineHom α ↔ G.IsRepresentable := by
  refine ⟨fun hα ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨B, snd, fst, h⟩ := hα (𝟙 (yoneda.obj A))
    have := h.isIso_fst_of_isIso
    exact .mk' (asIso fst)
  · let e := G.reprW
    have hα : α = e.inv ≫ yoneda.map (yoneda.preimage (e.hom ≫ α)) := by simp
    rw [hα]
    exact (yoneda.relativelyRepresentable).comp_mem _ _
      (Functor.relativelyRepresentable.of_isIso yoneda e.inv) (isAffineHom_yoneda_map _)

variable (R) in
/-- The functor `h_R` of the base ring, represented by the initial `R`-algebra, is terminal. -/
noncomputable def isTerminalYonedaSelf :
    IsTerminal (yoneda.obj (op (CommAlgCat.of R R)) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  IsTerminal.isTerminalObj yoneda _ (CommAlgCat.isInitialSelf (R := R)).op

/-- Over the terminal functor `∗`, the affine morphisms are exactly those from representable
functors `h_A`. -/
lemma isAffineHom_from_terminal_iff {T : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (hT : IsTerminal T)
    (G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : IsAffineHom (hT.from G) ↔ G.IsRepresentable := by
  let e := hT.uniqueUpToIso (isTerminalYonedaSelf R)
  rw [← isAffineHom_iff_isRepresentable ((isTerminalYonedaSelf R).from G),
    ← (isTerminalYonedaSelf R).hom_ext (hT.from G ≫ e.hom) ((isTerminalYonedaSelf R).from G)]
  exact ((yoneda.relativelyRepresentable).cancel_right_of_respectsIso (hT.from G) e.hom).symm

end TauCeti.FunctorOfPoints
