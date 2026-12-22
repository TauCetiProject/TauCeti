/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product

/-!
# Equivalences of fibres and the Segal condition

Consider two inner fibrations over the same base satisfying the Segal condition along the same
family of base edges, and a map between them over the base preserving the coCartesian edges over
the edges of the family. Such a map commutes with the maps to products of transported fibres up to
natural equivalence. Hence, if it is a categorical equivalence on each target fibre, it is one on
the source fibre.

## Main results

* `SSet.IsSegalAlong.isCategoricalEquivalence_fiberMap`: the statement for a map preserving the
  coCartesian edges over the edges of the family.
* `SSet.CoCartesianFunctor.isCategoricalEquivalence_fiberMap_of_isSegalAlong`: the case of a
  coCartesian functor.
-/

public section

universe u v

open CategoryTheory Limits Simplicial

namespace SSet

variable {X Y B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} [InnerFibration p] [InnerFibration q]
  {ι : Type v} {s : B _⦋0⦌} {r : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)}
  [HasProduct fun i ↦ (fiber p (r i) : SSet)] [HasProduct fun i ↦ (fiber q (r i) : SSet)]

/-- Let `p` and `q` be inner fibrations satisfying the Segal condition along a family of base edges
`e i : s ⟶ r i`, and let `f` be a map over the base sending the `p`-coCartesian edges over each
`e i` to `q`-coCartesian edges. If `f` is a categorical equivalence on the fibres over every `r i`,
then it is one on the fibres over `s`. This applies also to a Segal condition with no
projections. -/
theorem IsSegalAlong.isCategoricalEquivalence_fiberMap (hp : IsSegalAlong p e)
    (hq : IsSegalAlong q e) (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfe : ∀ i ⦃x y : X _⦋0⦌⦄ (g : Edge x y), g.IsCoCartesian p → p.app _ g.edge = (e i).edge →
      (g.map f).IsCoCartesian q)
    (h : ∀ i, QCat.IsCategoricalEquivalence (X := ⟨fiber p (r i), inferInstance⟩)
      (Y := ⟨fiber q (r i), inferInstance⟩) (ObjectProperty.homMk (fiber.map f hf (r i)))) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber q s, inferInstance⟩) (ObjectProperty.homMk (fiber.map f hf s)) := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff p e).1 hp
  obtain ⟨U, hU⟩ := (isSegalAlong_iff q e).1 hq
  obtain ⟨α, hα⟩ := CoCartesianTransport.exists_isEquivalence_piFunctor_fiberMap T U f hf hfe
  exact hU.of_comp_right ((hT.comp (QCat.IsCategoricalEquivalence.piMap h)).of_isEquivalence α hα)

/-- A coCartesian functor between inner fibrations satisfying the Segal condition along a family
of base edges is a categorical equivalence on the source fibre if it is one on every target fibre.
This applies also to a Segal condition with no projections. -/
theorem CoCartesianFunctor.isCategoricalEquivalence_fiberMap_of_isSegalAlong
    (F : CoCartesianFunctor p q) (hp : IsSegalAlong p e) (hq : IsSegalAlong q e)
    (h : ∀ i, QCat.IsCategoricalEquivalence (X := ⟨fiber p (r i), inferInstance⟩)
      (Y := ⟨fiber q (r i), inferInstance⟩) (ObjectProperty.homMk (F.fiberMap (r i)))) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber q s, inferInstance⟩) (ObjectProperty.homMk (F.fiberMap s)) :=
  hp.isCategoricalEquivalence_fiberMap hq F.hom F.hom_comp
    (fun _ _ _ g hg _ ↦ F.isCoCartesian_map g hg) h

end SSet
