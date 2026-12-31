/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Applying an additive functor to a flag complex

The flag inclusions give a natural comparison with the complex of the image diagram.
It is an isomorphism when the functor preserves the coproduct over flags in each degree,
in particular for finite posets.
-/

public section

noncomputable section

open CategoryTheory Limits Finset Opposite

universe w v v' u u'

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S]

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D]
  (A : IntervalDiagram S C) (F : C ⥤ D) [F.Additive]

/-- The comparison from the flag complex after applying an additive functor to the image
of the flag complex. On each summand it is the image of the flag inclusion. -/
def flagComplexComp :
    flagComplex (A ⋙ F) ⟶ (F.mapHomologicalComplex (.down ℕ)).obj A.flagComplex where
  f p := flagComplexDesc (A ⋙ F) fun _ hs hp ↦ F.map (A.flagComplexι hs hp)
  comm' := by
    rintro _ p rfl
    refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
    simp only [flagComplexι_d_assoc _ hs hp, Preadditive.sum_comp, Preadditive.zsmul_comp,
      Category.assoc, flagComplexι_flagComplexDesc, Functor.mapHomologicalComplex_obj_d,
      Functor.comp_map]
    rw [← Category.assoc, flagComplexι_flagComplexDesc, ← F.map_comp, flagComplexι_d _ hs hp]
    simp only [Functor.map_sum, Functor.map_zsmul, Functor.map_comp]

@[reassoc (attr := simp)]
theorem flagComplexι_flagComplexComp_f {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι (A ⋙ F) hs hp ≫ (A.flagComplexComp F).f p =
      F.map (A.flagComplexι hs hp) :=
  flagComplexι_flagComplexDesc _ _ _ _

/-- The flag comparison is natural for morphisms of interval diagrams. -/
@[reassoc]
theorem flagComplexComp_naturality {A B : IntervalDiagram S C} (f : A ⟶ B) :
    flagComplexMap (Functor.whiskerRight f F) ≫ B.flagComplexComp F =
      A.flagComplexComp F ≫ (F.mapHomologicalComplex (.down ℕ)).map (flagComplexMap f) := by
  ext p : 1
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  simp only [HomologicalComplex.comp_f, flagComplexι_flagComplexMap_f_assoc,
    flagComplexι_flagComplexComp_f, flagComplexι_flagComplexComp_f_assoc,
    Functor.mapHomologicalComplex_map_f, ← F.map_comp, flagComplexι_flagComplexMap_f,
    Functor.whiskerRight_app]

/-- Flag complexes commute with additive functors preserving the coproducts indexed
by flags of each length. -/
instance isIso_flagComplexComp
    [∀ p : ℕ, PreservesColimit (Discrete.functor
      fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = p + 1} ↦
        A.obj (op (flagInterval s.property.1))) F] :
    IsIso (A.flagComplexComp F) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro p
  let hc := isColimitMapCoconeCofanMkEquiv F _ _
    (isColimitOfPreserves F (A.isColimitFlagComplexCofan p))
  let e := (isColimitFlagComplexCofan (A ⋙ F) p).coconePointUniqueUpToIso hc
  have he : (A.flagComplexComp F).f p = e.hom := by
    refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
    rw [flagComplexι_flagComplexComp_f]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitFlagComplexCofan (A ⋙ F) p) hc ⟨⟨s, hs, hp⟩⟩).symm
  rw [he]
  infer_instance

/-- On a finite poset additivity alone suffices to preserve the flag coproducts. -/
instance [Finite S] : IsIso (A.flagComplexComp F) := by
  have := Fintype.ofFinite (LinearExtension S)
  exact A.isIso_flagComplexComp F

end TauCeti.IntervalDiagram
