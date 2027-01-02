/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.Data.Setoid.Basic

/-!
# Closure properties, the cardinality bound of analytic sets, and continuous images of Baire space

Mathlib's analytic sets (`MeasureTheory.AnalyticSet`) are closed under countable unions and
intersections, continuous images and continuous preimages from Polish spaces. This file adds the
finite and relational closure properties used to manipulate analytic relations and analytic
equivalence relations: binary intersections and unions, intersections with Borel sets, products
and their images under jointly continuous binary maps, continuous preimages taken inside an
analytic set, off-diagonals, projections, and images and preimages of an analytic set under an
analytic relation `R : SetRel α β`. In a Hausdorff space the last of these show that the saturation
`Quotient.mk E ⁻¹' (Quotient.mk E '' A)` of an analytic set `A` under an equivalence relation `E`
with analytic graph is analytic, and so is the neighbourhood
`{x | ∃ y ∈ A, (x, y) ∈ G ∨ (y, x) ∈ G}` of `A` under an analytic relation `G`, which is
`(G ∪ G.inv).preimage A` and is analytic by `(hG.union hG.relInv).relPreimage hA`. Combined with
Lusin separation (`MeasureTheory.AnalyticSet.measurablySeparable`), these are the inputs of
separation arguments that alternate between Borel separators and their saturations or
neighbourhoods.

For a continuous action of a Polish group `G`, the saturation `⋃ g, g • A` of an analytic set is
analytic (`MeasureTheory.AnalyticSet.iUnion_smul`): it is the image of `univ ×ˢ A` under the
action. When the space acted on is also Polish, the orbit relation is analytic
(`MeasureTheory.analyticSet_setOf_orbitRel`): it is the range of `(g, x) ↦ (g • x, x)`.

As the continuous image of the Baire space `ℕ → ℕ`, an analytic set has at most continuum many
points (`MeasureTheory.AnalyticSet.mk_le_continuum`).

Conversely, a nonempty analytic set is the range of a continuous map on Baire space. So a nonempty
space that is analytic in itself is a continuous image of Baire space. This holds when the space
carries a reflexive relation with analytic graph, such as an analytic equivalence relation, since
the graph projects onto the space. In a continuous measurable image of a Polish space every
measurable set is analytic, and in the product of two continuous images of Polish spaces every set
of the product σ-algebra is analytic. These make the graph of a Borel equivalence relation analytic
even when only the product σ-algebra is known to contain it.

Binary intersections are proved in a Hausdorff ambient space, as Mathlib's
`MeasureTheory.AnalyticSet.iInter` is. Intersection with a Borel set needs no separation axiom: an
analytic set is the continuous image of a Polish space, and the preimage of a Borel set there is
Borel, hence analytic.

## Main results

* `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.union`: binary intersections (in a
  Hausdorff space) and unions of analytic sets are analytic.
* `MeasureTheory.AnalyticSet.inter_measurableSet`: the intersection of an analytic set with a Borel
  set is analytic.
* `MeasureTheory.AnalyticSet.prod`, `MeasureTheory.AnalyticSet.offDiag`: products of analytic
  sets, and off-diagonals of analytic sets in a Hausdorff space, are analytic.
* `MeasureTheory.AnalyticSet.image2`: the image of a product of analytic sets under a jointly
  continuous binary map is analytic.
* `MeasureTheory.AnalyticSet.inter_preimage`: within an analytic set, the preimage of an analytic
  subset of a Hausdorff space under a continuous map is analytic.
* `MeasureTheory.AnalyticSet.relImage`, `MeasureTheory.AnalyticSet.relPreimage`: the image and
  preimage of an analytic set under an analytic relation are analytic.
* `MeasureTheory.AnalyticSet.relImage_measurableSet`,
  `MeasureTheory.AnalyticSet.relPreimage_measurableSet`: the image and preimage of a Borel set
  under an analytic relation are analytic, with no separation axiom.
* `MeasureTheory.AnalyticSet.setoidGraph_comap`: continuous pullback from a Hausdorff target
  to a Polish source preserves analyticity of the graph of an equivalence relation.
* `MeasureTheory.AnalyticSet.preimage_image_quotientMk`,
  `MeasureTheory.AnalyticSet.preimage_image_quotientMk_measurableSet`: the saturation of an analytic
  set (in a Hausdorff space) or of a Borel set under an equivalence relation with analytic graph is
  analytic.
* `MeasureTheory.AnalyticSet.iUnion_smul`: under a continuous action of a Polish group, the
  saturation of an analytic set is analytic.
* `MeasureTheory.analyticSet_setOf_orbitRel`: the orbit relation of a continuous action of a Polish
  group on a Polish space is analytic.
* `MeasureTheory.AnalyticSet.exists_nat_nat_continuous_range_eq`: a nonempty analytic set is the
  range of a continuous map on Baire space.
* `MeasureTheory.AnalyticSet.mk_le_continuum`: an analytic set has at most `𝔠` points.
* `MeasureTheory.AnalyticSet.exists_nat_nat_continuous_surjective_of_univ` and
  `MeasureTheory.exists_nat_nat_continuous_surjective_of_analyticSet`: a nonempty space that is
  analytic in itself, for instance one carrying a reflexive relation with analytic graph, is a
  continuous image of Baire space.
* `MeasurableSet.analyticSet_of_continuous_surjective` and
  `MeasurableSet.analyticSet_of_continuous_surjective_prod`: in a continuous measurable image of a
  Polish space every measurable set is analytic, and in the product of two continuous images of
  Polish spaces so is every set of the product σ-algebra.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Proposition 14.4 (closure properties of analytic sets).
* `inter`, `inter_measurableSet`, `prod` and `offDiag` are adapted from
  `InfinitaryLogic/Descriptive/AnalyticClosure.lean` in `cameronfreer/infinitary-logic`
  (Apache-2.0); the proofs of `inter` and `prod` follow it, and `inter_measurableSet` is stated
  there for Polish spaces only.
-/

public section

open Set Cardinal

open scoped Pointwise

namespace MeasureTheory

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- The intersection of two analytic sets in a Hausdorff space is analytic. -/
protected theorem AnalyticSet.inter [T2Space α] {s t : Set α} (hs : AnalyticSet s)
    (ht : AnalyticSet t) : AnalyticSet (s ∩ t) := by
  rw [inter_eq_iInter]
  exact AnalyticSet.iInter (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- The union of two analytic sets is analytic. -/
protected theorem AnalyticSet.union {s t : Set α} (hs : AnalyticSet s) (ht : AnalyticSet t) :
    AnalyticSet (s ∪ t) := by
  rw [union_eq_iUnion]
  exact AnalyticSet.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- The intersection of an analytic set with a Borel set is analytic, in any topological space
with its Borel σ-algebra. -/
theorem AnalyticSet.inter_measurableSet [MeasurableSpace α] [BorelSpace α]
    {s t : Set α} (hs : AnalyticSet s) (ht : MeasurableSet t) : AnalyticSet (s ∩ t) := by
  obtain ⟨γ, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  borelize γ
  rw [← image_preimage_eq_range_inter]
  exact (hf.measurable ht).analyticSet.image_of_continuous hf

/-- The product of two analytic sets is analytic. -/
protected theorem AnalyticSet.prod {s : Set α} {t : Set β} (hs : AnalyticSet s)
    (ht : AnalyticSet t) : AnalyticSet (s ×ˢ t) := by
  obtain ⟨γ, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  obtain ⟨δ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 ht
  rw [← range_prodMap]
  exact analyticSet_range_of_polishSpace (hf.prodMap hg)

/-- The image of a product of analytic sets under a jointly continuous binary map is analytic. -/
protected theorem AnalyticSet.image2 {γ : Type*} [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous (Function.uncurry f)) {s : Set α} {t : Set β} (hs : AnalyticSet s)
    (ht : AnalyticSet t) : AnalyticSet (image2 f s t) := by
  rw [← image_uncurry_prod]
  exact (hs.prod ht).image_of_continuous hf

/-- The points of an analytic set at which a continuous map into a Hausdorff space takes values
in an analytic set form an analytic set. -/
theorem AnalyticSet.inter_preimage [T2Space β] {s : Set α} (hs : AnalyticSet s) {f : α → β}
    (hf : Continuous f) {t : Set β} (ht : AnalyticSet t) : AnalyticSet (s ∩ f ⁻¹' t) := by
  obtain ⟨γ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  rw [← image_preimage_eq_range_inter, ← preimage_comp]
  exact (ht.preimage (hf.comp hg)).image_of_continuous hg

/-- The set of pairs of distinct points of an analytic set in a Hausdorff space is analytic. -/
protected theorem AnalyticSet.offDiag [T2Space α] {s : Set α} (hs : AnalyticSet s) :
    AnalyticSet s.offDiag := by
  borelize (α × α)
  rw [offDiag_eq_sep_prod]
  exact (hs.prod hs).inter_measurableSet isClosed_diagonal.isOpen_compl.measurableSet

/-- The first projection of an analytic subset of a product is analytic. -/
theorem AnalyticSet.image_fst {s : Set (α × β)} (hs : AnalyticSet s) :
    AnalyticSet (Prod.fst '' s) :=
  hs.image_of_continuous continuous_fst

/-- The second projection of an analytic subset of a product is analytic. -/
theorem AnalyticSet.image_snd {s : Set (α × β)} (hs : AnalyticSet s) :
    AnalyticSet (Prod.snd '' s) :=
  hs.image_of_continuous continuous_snd

/-- The inverse of an analytic relation is analytic. -/
theorem AnalyticSet.relInv {R : SetRel α β} (hR : AnalyticSet R) : AnalyticSet R.inv := by
  rw [SetRel.inv, ← image_swap_eq_preimage_swap]
  exact hR.image_of_continuous continuous_swap

/-- The image of an analytic set under an analytic relation is analytic, when the domain is
Hausdorff. -/
theorem AnalyticSet.relImage [T2Space α] {R : SetRel α β} (hR : AnalyticSet R) {s : Set α}
    (hs : AnalyticSet s) : AnalyticSet (R.image s) := by
  obtain ⟨γ, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hR
  have : SetRel.image (range g) s = (fun c ↦ (g c).2) '' ((fun c ↦ (g c).1) ⁻¹' s) := by
    ext b
    simp only [SetRel.mem_image, mem_range, mem_image, mem_preimage]
    constructor
    · rintro ⟨a, ha, c, hc⟩
      exact ⟨c, by simpa [hc] using ha, by simp [hc]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(g c).1, hc, c, rfl⟩
  rw [this]
  exact (hs.preimage hg.fst).image_of_continuous hg.snd

/-- The preimage of an analytic set under an analytic relation is analytic, when the codomain is
Hausdorff. -/
theorem AnalyticSet.relPreimage [T2Space β] {R : SetRel α β} (hR : AnalyticSet R) {t : Set β}
    (ht : AnalyticSet t) : AnalyticSet (R.preimage t) := by
  rw [← SetRel.image_inv]
  exact hR.relInv.relImage ht

/-- The preimage of a Borel set under an analytic relation is analytic. No separation axiom is
needed: the preimage is the first projection of the intersection of the relation with a Borel
set. -/
theorem AnalyticSet.relPreimage_measurableSet [MeasurableSpace β] [BorelSpace β] {R : SetRel α β}
    (hR : AnalyticSet R) {t : Set β} (ht : MeasurableSet t) : AnalyticSet (R.preimage t) := by
  borelize (α × β)
  have : R.preimage t = Prod.fst '' (R ∩ Prod.snd ⁻¹' t) := by
    ext a
    simp [and_comm]
  rw [this]
  exact (hR.inter_measurableSet (continuous_snd.measurable ht)).image_fst

/-- The image of a Borel set under an analytic relation is analytic. -/
theorem AnalyticSet.relImage_measurableSet [MeasurableSpace α] [BorelSpace α] {R : SetRel α β}
    (hR : AnalyticSet R) {s : Set α} (hs : MeasurableSet s) : AnalyticSet (R.image s) := by
  rw [← SetRel.preimage_inv]
  exact hR.relInv.relPreimage_measurableSet hs

/-- Pulling an equivalence relation back along a continuous map from a Polish space to a
Hausdorff space preserves analyticity of its graph. -/
theorem AnalyticSet.setoidGraph_comap [PolishSpace α] [T2Space β] {E : Setoid β}
    (hE : AnalyticSet E.graph) {f : α → β} (hf : Continuous f) :
    AnalyticSet (E.comap f).graph := by
  rw [E.graph_comap]
  exact hE.preimage (hf.prodMap hf)

/-- The saturation of an analytic set under an equivalence relation with analytic graph, in a
Hausdorff space, is analytic. -/
theorem AnalyticSet.preimage_image_quotientMk [T2Space α] {E : Setoid α}
    (hE : AnalyticSet {p : α × α | E p.1 p.2}) {s : Set α} (hs : AnalyticSet s) :
    AnalyticSet (Quotient.mk E ⁻¹' (Quotient.mk E '' s)) := by
  rw [E.preimage_image_quotientMk_eq_relPreimage]
  exact hE.relPreimage hs

/-- The saturation of a Borel set under an equivalence relation with analytic graph is analytic,
with no separation axiom. -/
theorem AnalyticSet.preimage_image_quotientMk_measurableSet [MeasurableSpace α] [BorelSpace α]
    {E : Setoid α} (hE : AnalyticSet {p : α × α | E p.1 p.2}) {s : Set α} (hs : MeasurableSet s) :
    AnalyticSet (Quotient.mk E ⁻¹' (Quotient.mk E '' s)) := by
  rw [E.preimage_image_quotientMk_eq_relPreimage]
  exact hE.relPreimage_measurableSet hs

/-- Under a continuous action of a Polish group, the saturation `⋃ g, g • s` of an analytic set
is analytic: it is the image of `univ ×ˢ s` under the action. -/
theorem AnalyticSet.iUnion_smul {G : Type*} [TopologicalSpace G] [PolishSpace G] [SMul G α]
    [ContinuousSMul G α] {s : Set α} (hs : AnalyticSet s) : AnalyticSet (⋃ g : G, g • s) := by
  have h : (⋃ g : G, g • s) = image2 (· • ·) (univ : Set G) s := by
    ext x
    simp [mem_smul_set, Set.mem_smul]
  rw [h]
  exact isClosed_univ.analyticSet.image2 continuous_smul hs

/-- The orbit relation of a continuous action of a Polish group on a Polish space is analytic: it
is the range of the continuous map `(g, x) ↦ (g • x, x)`. -/
theorem analyticSet_setOf_orbitRel {G : Type*} [Group G] [TopologicalSpace G] [PolishSpace G]
    [MulAction G α] [ContinuousSMul G α] [PolishSpace α] :
    AnalyticSet {p : α × α | MulAction.orbitRel G α p.1 p.2} := by
  have h : {p : α × α | MulAction.orbitRel G α p.1 p.2} =
      range fun q : G × α => (q.1 • q.2, q.2) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, mem_range,
      Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, y, hg, rfl⟩, fun ⟨g, _, hg, he⟩ => ⟨g, he ▸ hg⟩⟩
  rw [h]
  exact analyticSet_range_of_polishSpace (continuous_smul.prodMk continuous_snd)

/-! ### Continuous images of Baire space -/

/-- A nonempty analytic set is the range of a continuous map on Baire space. -/
theorem AnalyticSet.exists_nat_nat_continuous_range_eq {s : Set α} (hs : AnalyticSet s)
    (hne : s.Nonempty) : ∃ f : (ℕ → ℕ) → α, Continuous f ∧ range f = s := by
  -- `s` is the range of a continuous map from a Polish space, which Baire space maps onto
  obtain ⟨β, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  have : Nonempty β := range_nonempty_iff_nonempty.1 hne
  obtain ⟨k, hk, hks⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  exact ⟨g ∘ k, hg.comp hk, hks.range_comp g⟩

/-- An analytic set has at most continuum many points. -/
theorem AnalyticSet.mk_le_continuum {s : Set α} (hs : AnalyticSet s) : #s ≤ 𝔠 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨f, -, rfl⟩ := hs.exists_nat_nat_continuous_range_eq hne
    simpa [mk_arrow, aleph0_power_aleph0] using mk_range_le_lift (f := f)

/-- A nonempty space that is analytic in itself is a continuous image of Baire space. -/
theorem AnalyticSet.exists_nat_nat_continuous_surjective_of_univ [Nonempty α]
    (h : AnalyticSet (Set.univ : Set α)) :
    ∃ f : (ℕ → ℕ) → α, Continuous f ∧ Function.Surjective f := by
  simpa only [range_eq_univ] using h.exists_nat_nat_continuous_range_eq univ_nonempty

/-- A nonempty space carrying a reflexive relation with analytic graph, such as an analytic
equivalence relation, is a continuous image of Baire space. -/
theorem exists_nat_nat_continuous_surjective_of_analyticSet [Nonempty α] {R : α → α → Prop}
    (hR : ∀ x, R x x) (h : AnalyticSet {p : α × α | R p.1 p.2}) :
    ∃ f : (ℕ → ℕ) → α, Continuous f ∧ Function.Surjective f := by
  -- the first projection maps the graph onto `α`, since every `(x, x)` lies in it
  have himg : Prod.fst '' {p : α × α | R p.1 p.2} = Set.univ :=
    eq_univ_of_forall fun x => ⟨(x, x), hR x, rfl⟩
  exact (himg ▸ h.image_of_continuous continuous_fst).exists_nat_nat_continuous_surjective_of_univ

/-- In a continuous, measurable image of a Polish space, every measurable set is analytic. -/
theorem _root_.MeasurableSet.analyticSet_of_continuous_surjective {P : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P] [MeasurableSpace β]
    {s : Set β} (hs : MeasurableSet s) {f : P → β} (hf : Continuous f) (hfm : Measurable f)
    (hfs : Function.Surjective f) : AnalyticSet s := by
  -- `s` is the image of its preimage, a Borel set of the Polish space
  have h := (hfm hs).analyticSet.image_of_continuous hf
  rwa [image_preimage_eq s hfs] at h

/-- If `α` and `β` are continuous images of Polish spaces, every set in the product of their Borel
σ-algebras is analytic. The product σ-algebra can be smaller than the Borel σ-algebra of the product
topology. -/
theorem _root_.MeasurableSet.analyticSet_of_continuous_surjective_prod {P Q : Type*}
    [TopologicalSpace P] [PolishSpace P] [TopologicalSpace Q] [PolishSpace Q]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [BorelSpace β] {s : Set (α × β)}
    (hs : MeasurableSet s) {f : P → α} {g : Q → β} (hf : Continuous f)
    (hfs : Function.Surjective f) (hg : Continuous g) (hgs : Function.Surjective g) :
    AnalyticSet s := by
  -- through `Prod.map f g` from the Polish space `P × Q`, with its Borel σ-algebra
  borelize P Q
  exact hs.analyticSet_of_continuous_surjective (hf.prodMap hg)
    (hf.measurable.prodMap hg.measurable) (hfs.prodMap hgs)

end MeasureTheory
