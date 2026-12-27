/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# The Segal condition along a family of edges

Let `p : X ⟶ S` be an inner fibration and `e i : s ⟶ r i` a family of edges of `S` with a common
source. The Segal condition along the family asks for coCartesian transports along the `e i`
whose product `X_s ⟶ ∏ᵢ X_{r i}` is a categorical equivalence. It does not depend on the choice of
the transports and is stable under base change. A map over the base between two such fibrations
which preserves the coCartesian edges over the `e i` commutes with the maps to the products up to
natural equivalence, so it is a categorical equivalence on the fibres over `s` as soon as it is one
on the fibres over every `r i`.

For the family of inert projections `⟨n⟩ ⟶ ⟨1⟩` of finite pointed sets it is the Segal condition of
symmetric monoidal quasicategories. For the inert morphisms from an object of an `∞`-operad to its
colors it is the condition on a coCartesian fibration of `∞`-operads.

## Main definitions

* `SSet.IsSegalAlong p e`: the Segal condition on `p` along the family of edges `e`.

## Main results

* `SSet.IsSegalAlong.isCategoricalEquivalence_piFunctor`: every choice of transports gives a
  categorical equivalence.
* `SSet.isSegalAlong_iff_isCategoricalEquivalence_piFunctor`: for a fixed choice of transports,
  the Segal condition holds exactly when their product is a categorical equivalence.
* `SSet.IsSegalAlong.isCategoricalEquivalence_fiberMap`: a map preserving the coCartesian edges
  over the family is a categorical equivalence on the source fibre if it is one on every target
  fibre.
* `SSet.IsSegalAlong.of_isPullback`: stability under base change.

## References

* J. Lurie, *Higher Algebra*, Definition 2.0.0.7 and Proposition 2.1.2.12.
-/

public section

universe u v

open CategoryTheory Limits Simplicial

namespace SSet

open CoCartesianTransport (piFunctor)

variable {X S : SSet.{u}} {ι : Type v} {s : S _⦋0⦌}

/-- The Segal condition on an inner fibration `p : X ⟶ S` along a family of edges `e i : s ⟶ r i`
with a common source: there are coCartesian transports along the `e i` whose product
`X_s ⟶ ∏ᵢ X_{r i}` is a categorical equivalence. -/
def IsSegalAlong (p : X ⟶ S) [InnerFibration p] {r : ι → S _⦋0⦌} (e : ∀ i, Edge s (r i))
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] : Prop :=
  ∃ T : ∀ i, CoCartesianTransport p (e i),
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨∏ᶜ fun i ↦ (fiber p (r i) : SSet), inferInstance⟩)
      (ObjectProperty.homMk (piFunctor T))

lemma isSegalAlong_iff (p : X ⟶ S) [InnerFibration p] {r : ι → S _⦋0⦌} (e : ∀ i, Edge s (r i))
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] :
    IsSegalAlong p e ↔ ∃ T : ∀ i, CoCartesianTransport p (e i),
      QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
        (Y := ⟨∏ᶜ fun i ↦ (fiber p (r i) : SSet), inferInstance⟩)
        (ObjectProperty.homMk (piFunctor T)) :=
  Iff.rfl

/-- The Segal condition along a family of edges does not depend on the choice of transports:
under it, the product of any choice of transports is a categorical equivalence. -/
theorem IsSegalAlong.isCategoricalEquivalence_piFunctor {p : X ⟶ S} [InnerFibration p]
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    (h : IsSegalAlong p e) (T : ∀ i, CoCartesianTransport p (e i)) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨∏ᶜ fun i ↦ (fiber p (r i) : SSet), inferInstance⟩)
      (ObjectProperty.homMk (piFunctor T)) := by
  obtain ⟨T', hT'⟩ := h
  obtain ⟨α, hα⟩ := CoCartesianTransport.exists_isEquivalence_piFunctor T' T
  exact hT'.of_isEquivalence α hα

/-- For any choice `T` of coCartesian transports along the family, the Segal condition holds
exactly when the product of `T` is a categorical equivalence. -/
theorem isSegalAlong_iff_isCategoricalEquivalence_piFunctor {p : X ⟶ S} [InnerFibration p]
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    (T : ∀ i, CoCartesianTransport p (e i)) :
    IsSegalAlong p e ↔ QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨∏ᶜ fun i ↦ (fiber p (r i) : SSet), inferInstance⟩)
      (ObjectProperty.homMk (piFunctor T)) :=
  ⟨fun h ↦ h.isCategoricalEquivalence_piFunctor T, fun h ↦ ⟨T, h⟩⟩

/-- Let `p` and `q` be inner fibrations satisfying the Segal condition along a family of base edges
`e i : s ⟶ r i`, and let `f` be a map over the base sending the `p`-coCartesian edges over each
`e i` to `q`-coCartesian edges. If `f` is a categorical equivalence on the fibres over every `r i`,
then it is one on the fibres over `s`. This applies also to a Segal condition with no
projections. -/
theorem IsSegalAlong.isCategoricalEquivalence_fiberMap {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    [InnerFibration p] [InnerFibration q] {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)}
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] [HasProduct fun i ↦ (fiber q (r i) : SSet)]
    (hp : IsSegalAlong p e) (hq : IsSegalAlong q e) (f : X ⟶ Y) (hf : f ≫ q = p)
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

/-- The Segal condition along a family of edges only depends on their underlying `1`-simplices. -/
lemma IsSegalAlong.of_edge_eq {p : X ⟶ S} [InnerFibration p] {r r' : ι → S _⦋0⦌}
    {e : ∀ i, Edge s (r i)} {e' : ∀ i, Edge s (r' i)}
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] [HasProduct fun i ↦ (fiber p (r' i) : SSet)]
    (h : IsSegalAlong p e) (he : ∀ i, (e i).edge = (e' i).edge) : IsSegalAlong p e' := by
  obtain rfl : r = r' := funext fun i ↦ by rw [← (e i).tgt_eq, he i, (e' i).tgt_eq]
  obtain rfl : e = e' := funext fun i ↦ Edge.ext (he i)
  exact h

/-- The Segal condition along a family of edges is stable under base change. -/
theorem IsSegalAlong.of_isPullback {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S}
    {b : S' ⟶ S} [InnerFibration p] [InnerFibration p'] (sq : IsPullback t p' p b) {s : S' _⦋0⦌}
    {r : ι → S' _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p' (r i) : SSet)]
    [HasProduct fun i ↦ (fiber p (b.app _ (r i)) : SSet)]
    (h : IsSegalAlong p fun i ↦ (e i).map b) : IsSegalAlong p' e := by
  obtain ⟨T, hT⟩ := h
  exact ⟨fun i ↦ (T i).baseChange sq,
    (CoCartesianTransport.isCategoricalEquivalence_piFunctor_baseChange_iff T sq).2 hT⟩

/-- An isomorphism satisfies the Segal condition along every family of edges: its fibers are
points, and so are their products. -/
lemma isSegalAlong_of_isIso (p : X ⟶ S) [IsIso p] {r : ι → S _⦋0⦌} (e : ∀ i, Edge s (r i))
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] : IsSegalAlong p e := by
  refine ⟨fun i ↦ .ofIsIso p _, ?_⟩
  let hX := fiber.isTerminalOfIsIso p s
  let hY : IsTerminal (∏ᶜ fun i ↦ (fiber p (r i) : SSet)) :=
    IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun _ ↦ (fiber.isTerminalOfIsIso p _).from _)
      fun _ _ ↦ Pi.hom_ext _ _ fun _ ↦ (fiber.isTerminalOfIsIso p _).hom_ext _ _
  exact @QCat.IsCategoricalEquivalence.of_isIso ⟨_, inferInstance⟩ ⟨_, inferInstance⟩ _
    ⟨ObjectProperty.homMk (hX.from _), ObjectProperty.hom_ext _ (hX.hom_ext _ _),
      ObjectProperty.hom_ext _ (hY.hom_ext _ _)⟩

end SSet
