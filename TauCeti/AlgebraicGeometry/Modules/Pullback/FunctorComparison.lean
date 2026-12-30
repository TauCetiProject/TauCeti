/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.CategoryTheory.Functor.ReflectsIso.Additive
import TauCeti.CategoryTheory.Functor.ReflectsIso.Limits

/-!
# Exactness of functors that agree on an fpqc covering

Let `A B : C ⥤ S.Modules` be functors to the modules on a scheme `S` whose pullbacks to every member
of an fpqc covering family are naturally isomorphic. For instance, `A` may send a representation
to its twist by a torsor and `B` to the underlying module. Then the images of a short complex
under the two functors are exact simultaneously if both functors preserve zero morphisms.
Under the same hypothesis, short exactness is equivalent and preservation of homology passes
from `B` to `A`. Additivity and preservation of finite limits pass from `B` to `A` independently.
Preservation of a colimit passes to `A` when the diagram mapped by `A` has a colimit.

The covering arrows need not be flat, so their pullbacks need not preserve exactness. To compare
two short complexes that do not come from functors, use
`AlgebraicGeometry.Scheme.Modules.exact_iff_of_fpqc` and
`AlgebraicGeometry.Scheme.Modules.shortExact_iff_of_fpqc`.

## Main results

* `CategoryTheory.ShortComplex.exact_map_iff_of_fpqc` and
  `CategoryTheory.ShortComplex.shortExact_map_iff_of_fpqc`: comparison on one sequence.
* `CategoryTheory.Functor.preservesLimit_of_fpqc`,
  `CategoryTheory.Functor.preservesColimit_of_fpqc` and
  `CategoryTheory.Functor.preservesHomology_of_fpqc`: comparison of the functors.
* `CategoryTheory.Functor.additive_of_fpqc`: `A` is additive if `B` is.

## References

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}} {C : Type*} [Category* C]
  {A B : C ⥤ S.Modules}

section Sequence

variable [HasZeroMorphisms C] [A.PreservesZeroMorphisms] [B.PreservesZeroMorphisms]

/-- Suppose two functors to modules on `S` preserve zero morphisms and are naturally isomorphic
after pullback to each member of an fpqc covering. The image of a short complex under one
is exact if and only if its image under the other is exact. -/
theorem _root_.CategoryTheory.ShortComplex.exact_map_iff_of_fpqc
    (K : ShortComplex C) (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (e : ∀ i, A ⋙ pullback (f i) ≅ B ⋙ pullback (f i)) :
    (K.map A).Exact ↔ (K.map B).Exact :=
  exact_iff_of_fpqc f hf fun i ↦ by
    simpa only [ShortComplex.map_comp] using K.mapNatIso (e i)

/-- Suppose two functors to modules on `S` preserve zero morphisms and are naturally isomorphic
after pullback to each member of an fpqc covering. The image of a short complex under one
is short exact if and only if its image under the other is short exact. -/
theorem _root_.CategoryTheory.ShortComplex.shortExact_map_iff_of_fpqc
    (K : ShortComplex C) (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (e : ∀ i, A ⋙ pullback (f i) ≅ B ⋙ pullback (f i)) :
    (K.map A).ShortExact ↔ (K.map B).ShortExact :=
  shortExact_iff_of_fpqc f hf fun i ↦ by
    simpa only [ShortComplex.map_comp] using K.mapNatIso (e i)

end Sequence

/-- A functor from a preadditive category to modules on `S` is additive if it agrees on an fpqc
covering with an additive functor. -/
theorem _root_.CategoryTheory.Functor.additive_of_fpqc [Preadditive C]
    (A : C ⥤ S.Modules) {B : C ⥤ S.Modules} [B.Additive] (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (e : ∀ i, A ⋙ pullback (f i) ≅ B ⋙ pullback (f i)) : A.Additive :=
  have (i : ι) : (A ⋙ pullback (f i)).Additive := Functor.additive_of_iso (e i).symm
  (jointlyFaithful_pullback_of_mem_fpqcTopology f hf).additive_of_comp A

-- The next two theorems bind `A` and `B` after `K`, so that `K.preservesLimit_of_fpqc` elaborates.

/-- A functor to modules on `S` preserves a finite limit if it agrees on an fpqc covering with a
functor preserving it. -/
theorem _root_.CategoryTheory.Functor.preservesLimit_of_fpqc
    {J : Type*} [SmallCategory J] [FinCategory J] (K : J ⥤ C) {A B : C ⥤ S.Modules}
    [PreservesLimit K B] (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (e : ∀ i, A ⋙ pullback (f i) ≅ B ⋙ pullback (f i)) : PreservesLimit K A := by
  -- Pullback along the given arrows need not preserve finite limits, so pass to a flat refinement.
  obtain ⟨Y, g, _, hfaith, hfactor⟩ :=
    exists_flat_jointlyFaithful_pullback_of_mem_fpqcTopology f hf
  have (x : S) : PreservesLimit K (A ⋙ pullback (g x)) := by
    obtain ⟨i, a, h⟩ := hfactor x
    let c : pullback (f i) ⋙ pullback a ≅ pullback (g x) := pullbackCompIsoOfEq h.symm
    exact preservesLimit_of_natIso K <| (Functor.isoWhiskerLeft B c).symm ≪≫
      (Functor.associator B _ _).symm ≪≫ Functor.isoWhiskerRight (e i).symm (pullback a) ≪≫
      Functor.associator A _ _ ≪≫ Functor.isoWhiskerLeft A c
  exact hfaith.jointlyReflectsIsomorphisms.preservesLimit_of_comp K A

/-- Suppose functors `A` and `B` to modules on `S` agree on an fpqc covering and `K ⋙ A` has a
colimit. If `B` preserves the colimit of `K`, so does `A`. -/
theorem _root_.CategoryTheory.Functor.preservesColimit_of_fpqc
    {J : Type*} [Category* J] (K : J ⥤ C) {A B : C ⥤ S.Modules}
    [HasColimit (K ⋙ A)]
    [PreservesColimit K B] (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (e : ∀ i, A ⋙ pullback (f i) ≅ B ⋙ pullback (f i)) : PreservesColimit K A :=
  have (i : ι) : PreservesColimit K (A ⋙ pullback (f i)) :=
    preservesColimit_of_natIso K (e i).symm
  have hF := (jointlyFaithful_pullback_of_mem_fpqcTopology f hf).jointlyReflectsIsomorphisms
  hF.preservesColimit_of_comp K A

/-- Suppose two functors to modules on `S` preserve zero morphisms and are naturally isomorphic
after pullback to each member of an fpqc covering. If `B` preserves homology, so does `A`. -/
theorem _root_.CategoryTheory.Functor.preservesHomology_of_fpqc [HasZeroMorphisms C]
    (A : C ⥤ S.Modules) {B : C ⥤ S.Modules} [A.PreservesZeroMorphisms]
    [B.PreservesZeroMorphisms] [B.PreservesHomology] (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S)
    (e : ∀ i, A ⋙ pullback (f i) ≅ B ⋙ pullback (f i)) : A.PreservesHomology where
  preservesKernels _ _ φ :=
    have := Functor.PreservesHomology.preservesKernel B φ
    Functor.preservesLimit_of_fpqc _ f hf e
  preservesCokernels _ _ φ :=
    have := Functor.PreservesHomology.preservesCokernel B φ
    Functor.preservesColimit_of_fpqc _ f hf e

end AlgebraicGeometry.Scheme.Modules
