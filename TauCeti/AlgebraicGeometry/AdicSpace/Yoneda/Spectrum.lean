/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LeftExact
import TauCeti.CategoryTheory.Sites.SheafifyYoneda
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.RationalSite

/-!
# Sheafified spectra of complete Hausdorff Huber pairs

For a complete Hausdorff Huber pair `A`, the sheafified spectrum represents evaluation at `A`
on sheaves for the rational topology. The pair need not be sheafy.

* `TauCeti.YonedaAdicSpace.spaYFunctor` sends `A` contravariantly to its spectrum `spaY A`.
* `TauCeti.YonedaAdicSpace.spaYSection` gives the section induced by a morphism of pairs.
* `TauCeti.YonedaAdicSpace.homSpaYEquiv` identifies maps into any rational sheaf with its
  sections. `homSpaYEquiv_apply` evaluates at the identity section.
  `homSpaYEquiv_id` computes the section corresponding to the identity map.

* For a rational covering, `spaY_rationalCover_existsUnique` glues compatible maps into any
  rational sheaf. Thus the spectrum maps are jointly epimorphic (`spaY_rationalCover_jointlyEpi`).

## References

* Scholze and Weinstein, *Berkeley Lectures on p-adic Geometry*, Lecture 3, §3.4, pp. 21–22.
* Tau Ceti's `GrothendieckTopology.sheafifyULiftYonedaEquiv` and its evaluation lemmas.
* Mathlib's `CategoryTheory.sheafificationAdjunction` and `CategoryTheory.uliftYonedaEquiv`.
-/

public noncomputable section

open CategoryTheory Opposite GrothendieckTopology

namespace TauCeti.YonedaAdicSpace

open CompleteSeparatedHuberPairCat

universe u

/-- Sheafification of the Yoneda functor for the rational topology on complete Hausdorff
Huber pairs, with sheaves valued in the universe of objects. -/
def spaYFunctor : CompleteSeparatedHuberPairCat.{u}ᵒᵖ ⥤ Sheaf rationalTopology (Type (u + 1)) :=
  uliftYoneda.{u + 1} ⋙ presheafToSheaf rationalTopology _

/-- The sheafified spectrum of a complete Hausdorff Huber pair. This abbreviation keeps
the object definitionally equal to the functor value in statements about its maps. -/
-- The source of a spectrum map must reduce to the corresponding functor value.
abbrev spaY (A : CompleteSeparatedHuberPairCat.{u}) := spaYFunctor.obj (op A)

variable {A B C : CompleteSeparatedHuberPairCat.{u}}
  {G : Sheaf rationalTopology.{u} (Type (u + 1))}

/-- The section of the sheafified spectrum of `A` over `B` induced by `f : A ⟶ B`. -/
def spaYSection (f : A ⟶ B) : (spaY A).obj.obj (op (op B)) :=
  (CategoryTheory.toSheafify rationalTopology (uliftYoneda.{u + 1}.obj (op A))).app
    (op (op B)) ⟨f.op⟩

/-- Restricting a section induced by a morphism of pairs amounts to postcomposition. -/
@[simp]
theorem map_spaYSection (f : A ⟶ B) (g : B ⟶ C) :
    (spaY A).obj.map g.op.op (spaYSection f) = spaYSection (f ≫ g) :=
  (NatTrans.naturality_apply
    (CategoryTheory.toSheafify rationalTopology (uliftYoneda.{u + 1}.obj (op A)))
    g.op.op ⟨f.op⟩).symm

/-- Maps from the sheafified spectrum to any rational sheaf correspond to its sections. -/
def homSpaYEquiv : (spaY A ⟶ G) ≃ G.obj.obj (op (op A)) :=
  sheafifyULiftYonedaEquiv.{u + 1} (J := rationalTopology) (U := op A)

/-- The section corresponding to a map is its value on the identity section. -/
theorem homSpaYEquiv_apply (f : spaY A ⟶ G) :
    homSpaYEquiv f = f.hom.app (op (op A)) (spaYSection (𝟙 A)) :=
  sheafifyULiftYonedaEquiv_apply.{u + 1} (J := rationalTopology) (U := op A) f

/-- The identity map on the spectrum corresponds to the identity section. -/
@[simp]
theorem homSpaYEquiv_id : homSpaYEquiv (𝟙 (spaY A)) = spaYSection (𝟙 A) := by
  rw [homSpaYEquiv_apply]
  -- The identity of a sheaf has the identity natural transformation as its underlying map.
  rfl

/-- The map on spectra induced by a morphism of pairs corresponds to its section. -/
@[simp]
theorem homSpaYEquiv_spaYFunctor_map (f : A ⟶ B) :
    homSpaYEquiv (spaYFunctor.map f.op) = spaYSection f :=
  sheafifyULiftYonedaEquiv_map_uliftYoneda_map.{u + 1} (J := rationalTopology) f.op

/-- Evaluating a map on the section of a morphism restricts the corresponding section. -/
@[simp]
theorem app_spaYSection (f : spaY A ⟶ G) (g : A ⟶ B) :
    f.hom.app (op (op B)) (spaYSection g) = G.obj.map g.op.op (homSpaYEquiv f) := by
  conv_lhs => rw [← homSpaYEquiv.symm_apply_apply f]
  exact sheafifyULiftYonedaEquiv_symm_app_apply.{u + 1} (J := rationalTopology)
    (U := op A) (F := G) (homSpaYEquiv f) g.op

variable {ι : Type*} {Y : ι → CompleteSeparatedHuberPairCat.{u}} {φ : ∀ i, A ⟶ Y i}

/-- For a rational covering of a complete Hausdorff Huber pair, maps from the local spectra
to a rational sheaf glue uniquely if they agree on every common refinement. -/
theorem spaY_rationalCover_existsUnique (hφ : IsRationalCovering φ)
    (f : ∀ i, spaY (Y i) ⟶ G)
    (hf : ∀ i j (Z : CompleteSeparatedHuberPairCat.{u}) (g : Y i ⟶ Z) (k : Y j ⟶ Z),
      φ i ≫ g = φ j ≫ k → spaYFunctor.map g.op ≫ f i = spaYFunctor.map k.op ≫ f j) :
    ∃! t : spaY A ⟶ G, ∀ i, spaYFunctor.map (φ i).op ≫ t = f i := by
  have nat {X Z : CompleteSeparatedHuberPairCat.{u}} (g : X ⟶ Z) (t : spaY X ⟶ G) :
      homSpaYEquiv (spaYFunctor.map g.op ≫ t) = G.obj.map g.op.op (homSpaYEquiv t) :=
    sheafifyULiftYonedaEquiv_naturality.{u + 1} (J := rationalTopology) g.op t
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp G.property
  have h := hs _ hφ.generate_mem_rationalTopology
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at h
  have hc : Presieve.Arrows.Compatible G.obj (fun i ↦ (φ i).op)
      (fun i ↦ homSpaYEquiv (f i)) := by
    intro i j Z g k e
    have he := congrArg (homSpaYEquiv (A := Z.unop))
      (hf i j Z.unop g.unop k.unop (congrArg Quiver.Hom.unop e))
    rw [nat, nat] at he
    exact he
  obtain ⟨x, hx, hu⟩ := h _ hc
  refine ⟨homSpaYEquiv.symm x, fun i ↦ homSpaYEquiv.injective ?_, fun y hy ↦ ?_⟩
  · rw [nat, Equiv.apply_symm_apply, hx]
  · apply homSpaYEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact hu _ fun i ↦ by rw [← nat, hy]

/-- A rational covering induces a jointly epimorphic family of maps of sheafified spectra. -/
theorem spaY_rationalCover_jointlyEpi (hφ : IsRationalCovering φ) {f g : spaY A ⟶ G}
    (h : ∀ i, spaYFunctor.map (φ i).op ≫ f = spaYFunctor.map (φ i).op ≫ g) : f = g := by
  refine (spaY_rationalCover_existsUnique hφ (fun i ↦ spaYFunctor.map (φ i).op ≫ g)
    ?_).unique h (fun _ ↦ rfl)
  intro i j Z a b e
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, e]

end TauCeti.YonedaAdicSpace
