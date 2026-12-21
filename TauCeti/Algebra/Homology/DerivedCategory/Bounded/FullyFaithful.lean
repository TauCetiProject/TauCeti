/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.Algebra.Homology.DerivedCategory.Ext.FullyFaithful
import TauCeti.CategoryTheory.Triangulated.MapBijective.Basic

/-!
# Bounded derived embeddings

An exact functor of abelian categories which is fully faithful and preserves projectives
induces a fully faithful functor from the bounded derived category of the source into
the derived category of the target, assuming enough projectives in the source.

The essential image calculation only needs fullness on bounded complexes. The key point
is to lift a bounded complex one cohomology object at a time, using closure of the image
under extensions.

The argument uses `Functor.map_bijective_of_triangEnvelope` for full faithfulness and
`DerivedCategory.homologyIn_mapDerivedCategory_obj` for the cohomology comparison.
-/

public section

namespace CategoryTheory.Functor

open Limits _root_.DerivedCategory

universe t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Comparison on arbitrary bounded objects by generation from degree-zero stalks. -/
theorem map_bijective_of_bounded [F.Full] [F.Faithful] [EnoughProjectives C]
    [F.PreservesProjectiveObjects] {X Y : DerivedCategory C}
    (hX : TStructure.t.bounded X) (hY : TStructure.t.bounded Y) :
    Function.Bijective (F.mapDerivedCategory.map : (X ⟶ Y) → _) := by
  refine F.mapDerivedCategory.map_bijective_of_triangEnvelope ?_
    (bounded_le_triangEnvelope_singleFunctor X hX)
    (bounded_le_triangEnvelope_singleFunctor Y hY)
  rintro _ _ ⟨M, ⟨e⟩⟩ ⟨N, ⟨e'⟩⟩ n
  exact (F.mapDerivedCategory.map_bijective_iff_of_iso e ((shiftFunctor _ n).mapIso e')).2
    (F.map_bijective_single_shift M N n)

/-- Full faithfulness of the derived functor restricted to the bounded source. -/
noncomputable def fullyFaithfulBoundedιCompMapDerivedCategory [F.Full] [F.Faithful]
    [EnoughProjectives C] [F.PreservesProjectiveObjects] :
    (Bounded.ι ⋙ F.mapDerivedCategory).FullyFaithful :=
  ((FullyFaithful.nonempty_iff_map_bijective (Bounded.ι ⋙ F.mapDerivedCategory)).2 fun X Y ↦
    (F.map_bijective_of_bounded X.property Y.property).comp
      ((FullyFaithful.ofFullyFaithful Bounded.ι).map_bijective X Y)).some

/-- Full faithfulness when both source and target are restricted to bounded complexes. -/
noncomputable def fullyFaithfulMapBoundedDerivedCategory [F.Full] [F.Faithful]
    [EnoughProjectives C] [F.PreservesProjectiveObjects] :
    F.mapBoundedDerivedCategory.FullyFaithful :=
  FullyFaithful.ofCompFaithful (G := Bounded.ι)
    (F.fullyFaithfulBoundedιCompMapDerivedCategory.ofIso F.mapBoundedDerivedCategoryCompιIso.symm)

/-- The essential image of a derived functor full on the bounded source consists of
bounded objects with cohomology in the essential image of the original functor. -/
theorem essImage_boundedι_comp_mapDerivedCategory
    [(Bounded.ι ⋙ F.mapDerivedCategory).Full] :
    (Bounded.ι ⋙ F.mapDerivedCategory).essImage =
      TStructure.t.bounded ⊓ homologyIn F.essImage := by
  let G := Bounded.ι ⋙ F.mapDerivedCategory
  apply le_antisymm
  · rintro _ ⟨X, ⟨e⟩⟩
    exact ⟨TStructure.t.bounded.prop_of_iso e (F.bounded_mapDerivedCategory X.obj X.property),
      (homologyIn F.essImage).prop_of_iso e (homologyIn_mapDerivedCategory_obj F
        (P := ⊤) (fun A _ ↦ F.obj_mem_essImage A) ((homologyIn_iff _).2 fun _ ↦ trivial))⟩
  · rintro X ⟨hX, h⟩
    apply G.essImage.prop_of_bounded_of_homology hX
    intro i
    obtain ⟨Y, ⟨e⟩⟩ := (homologyIn_iff X).1 h i
    exact ⟨(TauCeti.DerivedCategory.Bounded.singleFunctor C i).obj Y,
      ⟨(F.mapDerivedCategorySingleFunctor i).app Y ≪≫ (singleFunctor D i).mapIso e⟩⟩

end CategoryTheory.Functor
