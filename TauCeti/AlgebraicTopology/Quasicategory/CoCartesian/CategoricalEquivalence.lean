/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange

/-!
# Change of base and categorical equivalences of product transports

A family of coCartesian transports with a common source gives a map to the product of its target
fibres. Change of base conjugates this map by isomorphisms of fibres, so it preserves and reflects
the condition that the map is a categorical equivalence. Only the original source fibre and the
original product need to be assumed quasicategories: the pulled-back ones are isomorphic to them.

## Main results

* `SSet.fiber.quasicategory_of_isPullback`, `SSet.fiber.quasicategory_piObj_of_isPullback`: the
  fibres of a pulled-back map, and their products, are quasicategories when the original ones are.
* `SSet.CoCartesianTransport.isCategoricalEquivalence_piFunctor_baseChange_iff`:
  preservation and reflection of the categorical-equivalence condition on those products.
* `SSet.CoCartesianTransport.isCategoricalEquivalence_piFunctor_ofEdgeEq_baseChange_iff`:
  the same for transports along edges only propositionally equal to the images of the new ones.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.9.
* J. Lurie, *Higher Algebra*, §§4.1.1 and 4.2.1.
-/

public section

universe u v

open CategoryTheory Limits Simplicial

namespace SSet

variable {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}

/-- A fibre of a pulled-back map is a quasicategory when the corresponding original fibre is. -/
lemma fiber.quasicategory_of_isPullback (sq : IsPullback t p' p b) (s : S' _⦋0⦌)
    [Quasicategory (fiber p (b.app _ s) : SSet)] : Quasicategory (fiber p' s : SSet) :=
  quasicategory_of_iso (fiber.isoOfIsPullback sq s)

/-- A product of fibres of a pulled-back map is a quasicategory when the product of the
corresponding original fibres is. -/
lemma fiber.quasicategory_piObj_of_isPullback (sq : IsPullback t p' p b) {ι : Type v}
    (r : ι → S' _⦋0⦌) [HasProduct fun i ↦ (fiber p' (r i) : SSet)]
    [HasProduct fun i ↦ (fiber p (b.app _ (r i)) : SSet)]
    [Quasicategory (∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet))] :
    Quasicategory (∏ᶜ fun i ↦ (fiber p' (r i) : SSet)) :=
  let d : (∏ᶜ fun i ↦ (fiber p' (r i) : SSet)) ≅
      ∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet) :=
    HasLimit.isoOfNatIso (Discrete.natIso fun i ↦ fiber.isoOfIsPullback sq (r i.as))
  quasicategory_of_iso d

namespace CoCartesianTransport

/-- Change of base preserves and reflects the assertion that a family of chosen transports
gives a categorical equivalence to the product of its target fibres. Only the original source
fibre and the original product are assumed to be quasicategories, which holds for an inner
fibration `p` and a product of its fibres. -/
lemma isCategoricalEquivalence_piFunctor_baseChange_iff
    {ι : Type v} {s : S' _⦋0⦌} {r : ι → S' _⦋0⦌} {e : ∀ i, Edge s (r i)}
    (T : ∀ i, CoCartesianTransport p ((e i).map b)) (sq : IsPullback t p' p b)
    [HasProduct fun i ↦ (fiber p' (r i) : SSet)]
    [HasProduct fun i ↦ (fiber p (b.app _ (r i)) : SSet)]
    [Quasicategory (fiber p (b.app _ s) : SSet)]
    [Quasicategory (∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet))] :
    QCat.IsCategoricalEquivalence
        (X := ⟨fiber p' s, fiber.quasicategory_of_isPullback sq s⟩)
        (Y := ⟨∏ᶜ fun i ↦ (fiber p' (r i) : SSet), fiber.quasicategory_piObj_of_isPullback sq r⟩)
        (ObjectProperty.homMk (piFunctor (fun i ↦ (T i).baseChange sq))) ↔
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber p (b.app _ s), inferInstance⟩)
        (Y := ⟨∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet), inferInstance⟩)
        (ObjectProperty.homMk (piFunctor T)) := by
  let a : (⟨fiber p' s, fiber.quasicategory_of_isPullback sq s⟩ : QCat) ≅
      ⟨fiber p (b.app _ s), inferInstance⟩ :=
    ObjectProperty.isoMk _ (fiber.isoOfIsPullback sq s)
  let d : (∏ᶜ fun i ↦ (fiber p' (r i) : SSet)) ≅ ∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet) :=
    HasLimit.isoOfNatIso (Discrete.natIso fun i ↦ fiber.isoOfIsPullback sq (r i.as))
  have hd : d.inv = Limits.Pi.map fun i ↦ (fiber.isoOfIsPullback sq (r i)).inv :=
    Pi.hom_ext _ _ fun i ↦ by
      rw [Pi.map_π]
      exact HasLimit.isoOfNatIso_inv_π _ (Discrete.mk i)
  let c : (⟨∏ᶜ fun i ↦ (fiber p' (r i) : SSet),
        fiber.quasicategory_piObj_of_isPullback sq r⟩ : QCat) ≅
      ⟨∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet), inferInstance⟩ :=
    ObjectProperty.isoMk _ d
  let f := ObjectProperty.homMk (X := (⟨fiber p (b.app _ s), inferInstance⟩ : QCat))
    (Y := ⟨∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet), inferInstance⟩) (piFunctor T)
  -- The composition of `QCat` found by instance search is that of its bicategory, so the
  -- composition rule of the full subcategory is applied as a term rather than by rewriting.
  have hw : ObjectProperty.homMk (piFunctor (fun i ↦ (T i).baseChange sq)) =
      a.hom ≫ f ≫ c.inv := ObjectProperty.hom_ext _ <| calc
    _ = (fiber.isoOfIsPullback sq s).hom ≫ piFunctor T ≫ d.inv := by
      rw [ObjectProperty.homMk_hom, hd, piFunctor_baseChange]
    _ = a.hom.hom ≫ f.hom ≫ c.inv.hom := by
      simp only [a, c, f, ObjectProperty.isoMk_hom, ObjectProperty.isoMk_inv,
        ObjectProperty.homMk_hom]
    _ = a.hom.hom ≫ (f ≫ c.inv).hom :=
      congrArg (a.hom.hom ≫ ·) (ObjectProperty.FullSubcategory.comp_hom _ f c.inv).symm
    _ = (a.hom ≫ f ≫ c.inv).hom :=
      (ObjectProperty.FullSubcategory.comp_hom _ a.hom (f ≫ c.inv)).symm
  rw [hw]
  constructor
  · intro h
    exact (QCat.IsCategoricalEquivalence.of_isIso c.inv).of_comp_right
      ((QCat.IsCategoricalEquivalence.of_isIso a.hom).of_comp_left h)
  · intro h
    exact (QCat.IsCategoricalEquivalence.of_isIso a.hom).comp
      (h.comp (QCat.IsCategoricalEquivalence.of_isIso c.inv))

/-- When the edges of a family `e'` map to the edges `e` of a family of chosen transports, the
transports reindexed along these equalities and pulled back to `e'` give a categorical
equivalence to the product of the target fibres exactly when the original ones do. -/
theorem isCategoricalEquivalence_piFunctor_ofEdgeEq_baseChange_iff
    {ι : Type v} {s : S' _⦋0⦌} {r : ι → S' _⦋0⦌}
    {e' : ∀ i, Edge s (r i)} {e : ∀ i, Edge (b.app _ s) (b.app _ (r i))}
    (he : ∀ i, e i = (e' i).map b) (T : ∀ i, CoCartesianTransport p (e i))
    (sq : IsPullback t p' p b) [HasProduct fun i ↦ (fiber p' (r i) : SSet)]
    [HasProduct fun i ↦ (fiber p (b.app _ (r i)) : SSet)]
    [Quasicategory (fiber p (b.app _ s) : SSet)]
    [Quasicategory (∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet))] :
    QCat.IsCategoricalEquivalence
        (X := ⟨fiber p' s, fiber.quasicategory_of_isPullback sq s⟩)
        (Y := ⟨∏ᶜ fun i ↦ (fiber p' (r i) : SSet), fiber.quasicategory_piObj_of_isPullback sq r⟩)
        (ObjectProperty.homMk
          (piFunctor fun i ↦ ((T i).ofEdgeEq (he i)).baseChange sq)) ↔
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber p (b.app _ s), inferInstance⟩)
        (Y := ⟨∏ᶜ fun i ↦ (fiber p (b.app _ (r i)) : SSet), inferInstance⟩)
        (ObjectProperty.homMk (piFunctor T)) := by
  rw [isCategoricalEquivalence_piFunctor_baseChange_iff (fun i ↦ (T i).ofEdgeEq (he i)) sq,
    piFunctor_ofEdgeEq]

end CoCartesianTransport

end SSet
