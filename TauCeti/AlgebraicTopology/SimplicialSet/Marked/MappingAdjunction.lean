/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Tensor adjunctions for marked mapping simplicial sets

The mapping spaces `Map♭(X, Y)` and `Map♯(X, Y)` represent maps into `Y` from tensors
`K♭ ⊗ X` and `K♯ ⊗ X`, respectively. We prove that both tensor functors preserve
colimits by lifting the underlying colimit and checking that the marked edges come
from the diagram. The adjunctions then follow from the restricted Yoneda construction.

## Main results

* `mapFlat.adjunction` and `mapSharp.adjunction` provide the two tensor adjunctions.
* `mapFlat.objEquiv_homEquiv` and `mapSharp.objEquiv_homEquiv` compute the transposes
  at an arbitrary simplex.
* `mapSharp.homEquiv_mapSharpToMapFlat` identifies the inclusion of sharp into flat
  mapping spaces with restriction along the marking change `K♭ ⟶ K♯`.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u v w

namespace TauCeti.MarkedSSet

variable {J : Type w} [Category.{v} J] {F : J ⥤ MarkedSSet.{u}} {c : Cocone F}

/-- Every marked edge of a colimit is the image of a marked edge in the diagram,
including the degenerate edges. -/
theorem exists_marked_of_isColimit (hc : IsColimit c) {e : c.pt.toSSet _⦋1⦌}
    (he : e ∈ c.pt.marked) : ∃ j, ∃ e' ∈ (F.obj j).marked, (c.ι.app j).hom.app _ e' = e := by
  rcases (mem_marked_iff_of_isColimit hc e).1 he with ⟨x, rfl⟩ | h
  · have h₀ := isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌))
      (isColimitOfPreserves forget hc)
    obtain ⟨j, x', hx'⟩ := Types.jointly_surjective_of_isColimit h₀ x
    refine ⟨j, _, (F.obj j).σ_mem_marked x', ?_⟩
    exact (SSet.σ_naturality_apply (c.ι.app j).hom 0 x').trans
      (congrArg (c.pt.toSSet.σ 0) hx')
  · exact h

/-- An underlying colimit cocone is a colimit of marked simplicial sets as soon as its
marked edges come from marked edges in the diagram. -/
def isColimitOfForget (hc : IsColimit (forget.mapCocone c))
    (h : ∀ e ∈ c.pt.marked, ∃ j, ∃ e' ∈ (F.obj j).marked, (c.ι.app j).hom.app _ e' = e) :
    IsColimit c := by
  refine IsColimit.ofIsoColimit (isColimitColimitCocone hc) (Cocone.ext ?_ ?_)
  · exact { hom := ⟨𝟙 _, by
              rintro _ (⟨x, rfl⟩ | ⟨j, e', he', rfl⟩)
              · exact c.pt.σ_mem_marked x
              · exact map_mem_marked (c.ι.app j) he'⟩
            inv := ⟨𝟙 _, fun e he ↦ Or.inr (h _ he)⟩
            hom_inv_id := hom_ext (Category.id_comp _)
            inv_hom_id := hom_ext (Category.id_comp _) }
  · intro j
    exact hom_ext (Category.comp_id _)

instance : PreservesColimitsOfSize.{v, w} sharp.{u} where
  preservesColimitsOfShape := ⟨⟨fun {c} hc ↦ ⟨isColimitOfForget hc fun e _ ↦ by
    obtain ⟨j, e', he⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌)) hc) e
    exact ⟨j, e', mem_sharp_marked e', he⟩⟩⟩⟩

instance : PreservesColimitsOfSize.{v, w} flat.{u} :=
  flatForgetAdj.leftAdjoint_preservesColimits

instance (X : MarkedSSet.{u}) : PreservesColimitsOfSize.{v, w} (tensorRight X) where
  preservesColimitsOfShape := ⟨⟨fun {c} hc ↦ ⟨isColimitOfForget
    (isColimitOfPreserves (tensorRight X.toSSet) (isColimitOfPreserves forget hc)) fun e he ↦ by
      obtain ⟨e, x⟩ := e
      obtain ⟨j, e', he', hj⟩ := exists_marked_of_isColimit hc he.1
      exact ⟨j, (e', x), ⟨he', he.2⟩, Prod.ext hj rfl⟩⟩⟩⟩

variable (X : MarkedSSet.{u})

/-- Tensoring with `X` after flat marking is left adjoint to `Map♭(X, -)`. -/
noncomputable def mapFlat.adjunction : flat ⋙ tensorRight X ⊣ mapFlat X :=
  Presheaf.restrictedULiftYonedaAdjunction.{0} (L := flat ⋙ tensorRight X)
    (A := uliftYoneda.{u} ⋙ flat ⋙ tensorRight X) (𝟙 _)

/-- Tensoring with `X` after sharp marking is left adjoint to `Map♯(X, -)`. -/
noncomputable def mapSharp.adjunction : sharp ⋙ tensorRight X ⊣ mapSharp X :=
  Presheaf.restrictedULiftYonedaAdjunction.{0} (L := sharp ⋙ tensorRight X)
    (A := uliftYoneda.{u} ⋙ sharp ⋙ tensorRight X) (𝟙 _)

instance : (mapFlat X).IsRightAdjoint := (mapFlat.adjunction X).isRightAdjoint

instance : (mapSharp X).IsRightAdjoint := (mapSharp.adjunction X).isRightAdjoint

variable {X} {Y : MarkedSSet.{u}} {K : SSet.{u}}

/-- The flat transpose at a simplex is restriction along that simplex. -/
@[simp]
lemma mapFlat.objEquiv_homEquiv {n : ℕ} (f : flat.obj K ⊗ X ⟶ Y) (z : K _⦋n⦌) :
    dsimp% objEquiv (((adjunction X).homEquiv K Y f).app _ z) =
      flat.map (SSet.yonedaEquiv.symm z) ▷ X ≫ f := by
  unfold adjunction
  erw [Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0} (L := flat ⋙ tensorRight X)
    (A := uliftYoneda.{u} ⋙ flat ⋙ tensorRight X) (𝟙 _) f z]
  simp only [NatTrans.id_app, Category.id_comp]
  rfl

/-- The sharp transpose at a simplex is restriction along that simplex. -/
@[simp]
lemma mapSharp.objEquiv_homEquiv {n : ℕ} (f : sharp.obj K ⊗ X ⟶ Y) (z : K _⦋n⦌) :
    dsimp% objEquiv (((adjunction X).homEquiv K Y f).app _ z) =
      sharp.map (SSet.yonedaEquiv.symm z) ▷ X ≫ f := by
  unfold adjunction
  erw [Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0} (L := sharp ⋙ tensorRight X)
    (A := uliftYoneda.{u} ⋙ sharp ⋙ tensorRight X) (𝟙 _) f z]
  simp only [NatTrans.id_app, Category.id_comp]
  rfl

/-- The inclusion from the sharp to the flat mapping space is adjoint to restriction
along `K♭ ⟶ K♯`. -/
@[reassoc]
lemma mapSharp.homEquiv_mapSharpToMapFlat (f : sharp.obj K ⊗ X ⟶ Y) :
    (adjunction X).homEquiv K Y f ≫ (mapSharpToMapFlat X).app Y =
      (mapFlat.adjunction X).homEquiv K Y (flatToSharp.app K ▷ X ≫ f) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro z
  apply mapFlat.objEquiv.injective
  rw [NatTrans.comp_app_apply, mapFlat.objEquiv_mapSharpToMapFlat, objEquiv_homEquiv,
    mapFlat.objEquiv_homEquiv, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    flatToSharp.naturality]

end TauCeti.MarkedSSet
