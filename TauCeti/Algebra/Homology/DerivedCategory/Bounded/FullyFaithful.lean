/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.FullyFaithful
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.CategoryTheory.Triangulated.MapBijective.Basic

/-!
# Bounded derived embeddings

An exact functor of abelian categories inducing bijections on all Ext groups gives
a fully faithful functor from the bounded derived category of the source into
the derived category of the target.

If this restricted functor has extension-closed essential image, that image consists
precisely of the bounded objects whose cohomology belongs to the original image.

The extension-closure hypothesis in the image statement matters even for exact
fully faithful functors of abelian categories. For a field `k`, restrict scalars
along `A = k[ε]/(ε²) → k`. The two-term complex `A → A` given by multiplication
by `ε` has cohomology `k` in both degrees. It is perfect, whereas the direct sum
of its cohomology stalks is not, since `k` has infinite projective dimension over
`A`. Every bounded complex over `k` splits into its cohomology stalks, so this
complex lies outside the derived image.

## References

* For the module case of this criterion, see H. Krause,
  *Homological Theory of Representations* (2021), Proposition 9.2.10.
-/

public section

namespace CategoryTheory.Functor

open Limits _root_.DerivedCategory

universe w w' t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section

variable [HasExt.{w} C] [HasExt.{w'} D]
  (h : ∀ (M N : C) (n : ℕ), Function.Bijective (F.mapExtAddHom M N n))

include h in
/-- If all Ext comparisons are bijective, the derived functor induces a bijection on
morphisms between any two cohomologically bounded objects. -/
theorem mapDerivedCategory_map_bijective_of_bounded {X Y : DerivedCategory C}
    (hX : TStructure.t.bounded X) (hY : TStructure.t.bounded Y) :
    Function.Bijective (F.mapDerivedCategory.map : (X ⟶ Y) → _) := by
  refine F.mapDerivedCategory.map_bijective_of_triangEnvelope ?_
    (TauCeti.DerivedCategory.bounded_le_triangEnvelope_singleFunctor X hX)
    (TauCeti.DerivedCategory.bounded_le_triangEnvelope_singleFunctor Y hY)
  rintro _ _ ⟨M, ⟨e⟩⟩ ⟨N, ⟨e'⟩⟩ n
  exact (F.mapDerivedCategory.map_bijective_iff_of_iso e ((shiftFunctor _ n).mapIso e')).2
    (F.mapDerivedCategory_map_bijective_singleFunctor_shift M N (h M N) n)

/-- If all Ext comparisons of `F` are bijective, the derived functor restricted to the bounded
source is fully faithful. -/
noncomputable def fullyFaithfulBoundedιCompMapDerivedCategory :
    (Bounded.ι ⋙ F.mapDerivedCategory).FullyFaithful :=
  ((FullyFaithful.nonempty_iff_map_bijective (Bounded.ι ⋙ F.mapDerivedCategory)).2 fun X Y ↦
    (F.mapDerivedCategory_map_bijective_of_bounded h X.property Y.property).comp
      ((FullyFaithful.ofFullyFaithful Bounded.ι).map_bijective X Y)).some

/-- If all Ext comparisons of `F` are bijective, the induced functor between the bounded
derived categories is fully faithful. -/
noncomputable def fullyFaithfulMapBoundedDerivedCategory :
    F.mapBoundedDerivedCategory.FullyFaithful :=
  FullyFaithful.ofCompFaithful (G := Bounded.ι)
    ((F.fullyFaithfulBoundedιCompMapDerivedCategory h).ofIso
      F.mapBoundedDerivedCategoryCompιIso.symm)

end

/-- If the essential image of the derived functor on the bounded source is extension-closed,
it consists of bounded objects with cohomology in the essential image of the original functor. -/
theorem essImage_boundedι_comp_mapDerivedCategory
    [(Bounded.ι ⋙ F.mapDerivedCategory).essImage.IsTriangulatedClosed₂] :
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
