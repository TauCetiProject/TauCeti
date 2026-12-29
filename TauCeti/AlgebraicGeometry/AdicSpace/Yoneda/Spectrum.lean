/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.RationalSite

/-!
# Sheafified spectra of complete Hausdorff Huber pairs

For a complete Hausdorff Huber pair `A`, the sheafified spectrum represents evaluation at `A`
on sheaves for the rational topology. The pair need not be sheafy.

* `TauCeti.YonedaAdicSpace.spaYFunctor` sends `A` contravariantly to its spectrum `spaY A`.
* `TauCeti.YonedaAdicSpace.spaYSection` gives the section induced by a morphism of pairs.
* `TauCeti.YonedaAdicSpace.homSpaYEquiv` identifies maps into any rational sheaf with its
  sections. `homSpaYEquiv_apply` evaluates at the identity section.

## References

* Scholze and Weinstein, *Berkeley Lectures on p-adic Geometry*, Lecture 3, §3.4, pp. 21–22.
* Mathlib's `CategoryTheory.sheafificationAdjunction` and `CategoryTheory.uliftYonedaEquiv`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace TauCeti.YonedaAdicSpace

open CompleteSeparatedHuberPairCat

universe u

/-- Sheafification of the Yoneda functor for the rational topology on complete Hausdorff
Huber pairs, with sheaves valued in the universe of objects. -/
def spaYFunctor : CompleteSeparatedHuberPairCat.{u}ᵒᵖ ⥤ Sheaf rationalTopology (Type (u + 1)) :=
  uliftYoneda.{u + 1} ⋙ presheafToSheaf rationalTopology _

/-- The sheafified spectrum of a complete Hausdorff Huber pair. This abbreviation keeps
the object definitionally equal to the functor value in statements about its maps. -/
abbrev spaY (A : CompleteSeparatedHuberPairCat.{u}) := spaYFunctor.obj (op A)

variable {A B C : CompleteSeparatedHuberPairCat.{u}}
  {G : Sheaf rationalTopology.{u} (Type (u + 1))}

/-- The section of the sheafified spectrum of `A` over `B` induced by `f : A ⟶ B`. -/
def spaYSection (f : A ⟶ B) : (spaY A).obj.obj (op (op B)) :=
  (toSheafify rationalTopology (uliftYoneda.{u + 1}.obj (op A))).app (op (op B)) ⟨f.op⟩

/-- Restricting a section induced by a morphism of pairs amounts to postcomposition. -/
@[simp]
theorem map_spaYSection (f : A ⟶ B) (g : B ⟶ C) :
    (spaY A).obj.map g.op.op (spaYSection f) = spaYSection (f ≫ g) :=
  (NatTrans.naturality_apply (toSheafify rationalTopology (uliftYoneda.{u + 1}.obj (op A)))
    g.op.op ⟨f.op⟩).symm

/-- Maps from the sheafified spectrum to any rational sheaf correspond to its sections. -/
def homSpaYEquiv : (spaY A ⟶ G) ≃ G.obj.obj (op (op A)) :=
  ((sheafificationAdjunction rationalTopology _).homEquiv
    (uliftYoneda.{u + 1}.obj (op A)) G).trans uliftYonedaEquiv.{u + 1}

/-- The section corresponding to a map is its value on the identity section. -/
theorem homSpaYEquiv_apply (f : spaY A ⟶ G) :
    homSpaYEquiv f = f.hom.app (op (op A)) (spaYSection (𝟙 A)) := (rfl)

/-- The map on spectra induced by a morphism of pairs corresponds to its section. -/
@[simp]
theorem homSpaYEquiv_spaYFunctor_map (f : A ⟶ B) :
    homSpaYEquiv (spaYFunctor.map f.op) = spaYSection f := by
  rw [homSpaYEquiv_apply]
  have h := congrArg (fun η ↦ η.app (op (op B)) ⟨(𝟙 B).op⟩)
    (toSheafify_naturality rationalTopology (uliftYoneda.{u + 1}.map f.op))
  change spaYSection (f ≫ 𝟙 B) = _ at h
  rw [Category.comp_id] at h
  exact h.symm

/-- Evaluating a map on the section of a morphism restricts the corresponding section. -/
@[simp]
theorem app_spaYSection (f : spaY A ⟶ G) (g : A ⟶ B) :
    f.hom.app (op (op B)) (spaYSection g) = G.obj.map g.op.op (homSpaYEquiv f) := by
  rw [homSpaYEquiv_apply, ← NatTrans.naturality_apply, map_spaYSection, Category.id_comp]

end TauCeti.YonedaAdicSpace
