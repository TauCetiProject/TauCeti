/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
public import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Ken Brown's lemma

Let `F` be a functor from a model category `C` to a category `D` with a class of morphisms `W`.
If `F` sends the trivial cofibrations between cofibrant objects into `W`, and `W` is stable under
composition and contains `g` whenever it contains `f` and `f ≫ g`, then `F` sends all weak
equivalences between cofibrant objects into `W`. The proof is the factorization lemma of
K. S. Brown, which Mathlib provides as `HomotopicalAlgebra.CofibrantBrownFactorization`. The dual
statement about fibrant objects is proved in the same way.

When `L : D ⥤ H` inverts `W`, it follows that `F ⋙ L` inverts the weak equivalences between
cofibrant objects, which is the input for its left derived functor: the localizer morphism
`CofibrantObject.localizerMorphism C` derives `F ⋙ L`.

## Main results

* `CategoryTheory.Functor.map_mem_of_isCofibrant`,
  `CategoryTheory.Functor.map_mem_of_isFibrant`: Ken Brown's lemma and its dual.
* `CategoryTheory.Functor.cofibrantObject_localizerMorphism_derives`,
  `CategoryTheory.Functor.fibrantObject_localizerMorphism_derives`: a functor which inverts trivial
  cofibrations between cofibrant objects (trivial fibrations between fibrant objects) is derived
  by the inclusion of cofibrant (fibrant) objects.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.2.7.
* M. Hovey, *Model categories*, Lemma 1.1.12.
-/

public section

open HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {C D H : Type*} [Category* C] [ModelCategory C] [Category* D] [Category* H]

/-- **Ken Brown's lemma.** Let `W` be a class of morphisms which is stable under composition and
contains `g` whenever it contains `f` and `f ≫ g`. If a functor `F` sends every trivial cofibration
between cofibrant objects into `W`, then it sends every weak equivalence between cofibrant objects
into `W`. -/
theorem map_mem_of_isCofibrant (F : C ⥤ D) (W : MorphismProperty D)
    [W.IsStableUnderComposition] [W.HasOfPrecompProperty W]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [Cofibration f]
      [WeakEquivalence f], W (F.map f))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    W (F.map f) := by
  let h : CofibrantBrownFactorization f := Classical.arbitrary _
  have : IsCofibrant h.Z := isCofibrant_of_cofibration h.s
  have hp : W (F.map h.p) := W.of_precomp _ _ (hF h.s) (by
    rw [← F.map_comp, h.s_p]
    exact hF (𝟙 Y))
  rw [← h.fac, F.map_comp]
  exact W.comp_mem _ _ (hF h.i) hp

/-- **Ken Brown's lemma**, dual form. Let `W` be a class of morphisms which is stable under
composition and contains `f` whenever it contains `g` and `f ≫ g`. If a functor `F` sends every
trivial fibration between fibrant objects into `W`, then it sends every weak equivalence between
fibrant objects into `W`. -/
theorem map_mem_of_isFibrant (F : C ⥤ D) (W : MorphismProperty D)
    [W.IsStableUnderComposition] [W.HasOfPostcompProperty W]
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration f]
      [WeakEquivalence f], W (F.map f))
    {X Y : C} (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [WeakEquivalence f] :
    W (F.map f) := by
  let h : FibrantBrownFactorization f := Classical.arbitrary _
  have : IsFibrant h.Z := isFibrant_of_fibration h.r
  have hi : W (F.map h.i) := W.of_postcomp _ _ (hF h.r) (by
    rw [← F.map_comp, h.i_r]
    exact hF (𝟙 X))
  rw [← h.fac, F.map_comp]
  exact W.comp_mem _ _ hi (hF h.p)

/-- A functor which inverts the trivial cofibrations between cofibrant objects is derived by the
inclusion of cofibrant objects: it inverts all weak equivalences between cofibrant objects. -/
theorem cofibrantObject_localizerMorphism_derives (F : C ⥤ H)
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [Cofibration f]
      [WeakEquivalence f], IsIso (F.map f)) :
    (CofibrantObject.localizerMorphism C).Derives F := by
  intro X Y f hf
  have : WeakEquivalence f.hom := (weakEquivalence_iff _).2 hf
  exact map_mem_of_isCofibrant F (.isomorphisms H) hF f.hom

/-- A functor which inverts the trivial fibrations between fibrant objects is derived by the
inclusion of fibrant objects: it inverts all weak equivalences between fibrant objects. -/
theorem fibrantObject_localizerMorphism_derives (F : C ⥤ H)
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration f]
      [WeakEquivalence f], IsIso (F.map f)) :
    (FibrantObject.localizerMorphism C).Derives F := by
  intro X Y f hf
  have : WeakEquivalence f.hom := (weakEquivalence_iff _).2 hf
  exact map_mem_of_isFibrant F (.isomorphisms H) hF f.hom

/-- If `F` sends the trivial cofibrations between cofibrant objects into `W`, and `L` inverts `W`,
for example because `L` is a localization functor for `W`, then `F ⋙ L` is derived by the inclusion
of cofibrant objects. -/
theorem cofibrantObject_localizerMorphism_derives_comp (F : C ⥤ D) {W : MorphismProperty D}
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [Cofibration f]
      [WeakEquivalence f], W (F.map f))
    {L : D ⥤ H} (hL : W.IsInvertedBy L) :
    (CofibrantObject.localizerMorphism C).Derives (F ⋙ L) :=
  cofibrantObject_localizerMorphism_derives _ fun _ _ f _ _ _ _ ↦ hL _ (hF f)

/-- If `F` sends the trivial fibrations between fibrant objects into `W`, and `L` inverts `W`,
for example because `L` is a localization functor for `W`, then `F ⋙ L` is derived by the inclusion
of fibrant objects. -/
theorem fibrantObject_localizerMorphism_derives_comp (F : C ⥤ D) {W : MorphismProperty D}
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration f]
      [WeakEquivalence f], W (F.map f))
    {L : D ⥤ H} (hL : W.IsInvertedBy L) :
    (FibrantObject.localizerMorphism C).Derives (F ⋙ L) :=
  fibrantObject_localizerMorphism_derives _ fun _ _ f _ _ _ _ ↦ hL _ (hF f)

end CategoryTheory.Functor
