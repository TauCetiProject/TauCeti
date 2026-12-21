/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Order
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# The CW structure of a realization ordered by a map to a linear order

The CW structure `AbstractSimplicialComplex.realizationCWComplex` on a weak simplicial realization
uses a linear order on the vertex type to enumerate each face. Often the vertices come instead
with a map `o : ι → α` into a linear order which is injective on every face, such as a height
function or the dimension of the face a vertex of a barycentric subdivision stands for, and each
face should be enumerated increasingly in `o`.

This file refines `o` to a linear order on `ι`, `AbstractSimplicialComplex.refineLinearOrder o`:
lexicographic in `o`, and within a fibre of `o` the well-order pulled back along
`embeddingToCardinal`. On a set where `o` is injective the refined order is the order of `o`
(`AbstractSimplicialComplex.refineLinearOrder_lt_iff_of_injOn`), so the increasing enumeration of
every face in the refined order is its increasing enumeration in `o`
(`AbstractSimplicialComplex.RealizationCell.strictMono_comp_vertexEmbedding_refineLinearOrder`),
and the characteristic maps of the resulting CW structure
`AbstractSimplicialComplex.orderedRealizationCWComplex` do not depend on the order chosen on the
fibres (`AbstractSimplicialComplex.RealizationCell.characteristicMap_refineLinearOrder`).

Every statement about `realizationCWComplex` for a linearly ordered vertex type holds for this
structure, with `refineLinearOrder o` as the order: the cellularity of simplicial maps
(`PreAbstractSimplicialComplex.SimplicialMap.isCellular_realizationMap`), the naturality of
characteristic maps under simplicial maps increasing on faces
(`PreAbstractSimplicialComplex.SimplicialMap.realizationMap_characteristicMap`, whose hypothesis
can be checked in `o` by `refineLinearOrder_lt_iff_of_injOn`) and the identification of the
cellular chain complex with the ordered simplicial chain complex
(`TauCeti.cellularChainComplexRealizationIso`).

## Main definitions

* `AbstractSimplicialComplex.refineLinearOrder`: the linear order refining `o`.
* `AbstractSimplicialComplex.orderedRealizationCWComplex`: the CW structure on `Realization K`
  whose characteristic maps enumerate each face increasingly in `o`.
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

variable {ι α : Type*} [LinearOrder α] (o : ι → α)

/-- The linear order on `ι` refining `o : ι → α`: lexicographic in `o`, and within each fibre of
`o` the well-order of `ι` pulled back along `embeddingToCardinal`. -/
@[instance_reducible]
def refineLinearOrder : LinearOrder ι :=
  LinearOrder.lift' (fun i => toLex (o i, embeddingToCardinal i)) fun _ _ h =>
    embeddingToCardinal.injective (congrArg Prod.snd (toLex.injective h))

/-- Strict inequality in the refined order compares `o` first, and within a fibre of `o` the
cardinals assigned by `embeddingToCardinal`. -/
theorem refineLinearOrder_lt_iff {i j : ι} :
    (refineLinearOrder o).lt i j ↔
      o i < o j ∨ (o i = o j ∧ embeddingToCardinal i < embeddingToCardinal j) :=
  Prod.Lex.toLex_lt_toLex

/-- The refined order extends the order of `o`. -/
theorem refineLinearOrder_lt_of_lt {i j : ι} (h : o i < o j) : (refineLinearOrder o).lt i j :=
  (refineLinearOrder_lt_iff o).2 (.inl h)

/-- On a set where `o` is injective, the refined order is the order of `o`. -/
theorem refineLinearOrder_lt_iff_of_injOn {s : Set ι} (hs : InjOn o s) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) : (refineLinearOrder o).lt i j ↔ o i < o j := by
  refine ⟨fun h => ?_, refineLinearOrder_lt_of_lt o⟩
  rcases (refineLinearOrder_lt_iff o).1 h with h | ⟨h, hlt⟩
  · exact h
  · exact absurd (congrArg embeddingToCardinal (hs hi hj h)) hlt.ne

/-- A map on a set where `o` is injective which is increasing when read in `o` and `o'` is strictly
increasing for the refined orders. This is the hypothesis on faces under which realization carries
characteristic maps to characteristic maps
(`PreAbstractSimplicialComplex.SimplicialMap.realizationMap_characteristicMap`). -/
theorem strictMonoOn_refineLinearOrder {β γ : Type*} [LinearOrder γ] {o' : β → γ} {f : ι → β}
    {s : Set ι} (hs : InjOn o s) (h : ∀ a ∈ s, ∀ b ∈ s, o a < o b → o' (f a) < o' (f b)) :
    letI := refineLinearOrder o
    letI := refineLinearOrder o'
    StrictMonoOn f s := by
  -- `o'` separates the images of points that `o` separates, so it is injective on `f '' s`.
  have hfs : InjOn o' (f '' s) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rcases lt_trichotomy (o a) (o b) with hlt | heq | hgt
    · exact absurd hab (h a ha b hb hlt).ne
    · rw [hs ha hb heq]
    · exact absurd hab (h b hb a ha hgt).ne'
  intro a ha b hb hab
  exact (refineLinearOrder_lt_iff_of_injOn o' hfs (mem_image_of_mem f ha)
    (mem_image_of_mem f hb)).2 (h a ha b hb ((refineLinearOrder_lt_iff_of_injOn o hs ha hb).1 hab))

/-- The CW structure on `Realization K` ordered by `o`: the CW structure of
`realizationCWComplex` for the linear order `refineLinearOrder o`. When `o` is injective on every
face, its characteristic maps enumerate each face increasingly in `o`
(`RealizationCell.characteristicMap_refineLinearOrder`). -/
@[instance_reducible]
def orderedRealizationCWComplex (K : AbstractSimplicialComplex ι) :
    Topology.CWComplex (univ : Set (Realization K)) :=
  letI := refineLinearOrder o
  realizationCWComplex K

namespace RealizationCell

variable {o} {K : AbstractSimplicialComplex ι} {n : ℕ}

/-- If `o` is injective on every face, the increasing enumeration of a face in the refined order
is increasing in `o`. -/
theorem strictMono_comp_vertexEmbedding_refineLinearOrder (ho : ∀ σ ∈ K, InjOn o σ)
    (c : RealizationCell K n) :
    StrictMono (o ∘ @vertexEmbedding ι (refineLinearOrder o) K n c) := by
  let := refineLinearOrder o
  intro i j hij
  exact (refineLinearOrder_lt_iff_of_injOn o (ho _ c.val.property) (c.vertexEmbedding_mem i)
    (c.vertexEmbedding_mem j)).1 (c.strictMono_vertexEmbedding hij)

/-- **The ordered characteristic maps.** In the refined order, the characteristic map of a cell is
the simplex characteristic map of any enumeration `e` of its face that is increasing in `o`. So
it does not depend on the order chosen on the fibres of `o`. -/
theorem characteristicMap_refineLinearOrder (c : RealizationCell K n) (e : Fin (n + 1) ↪ ι)
    (he : StrictMono (o ∘ e)) :
    letI := refineLinearOrder o
    ∀ himg : Finset.univ.image e = c.val.val,
      c.characteristicMap = simplexCharacteristicMap K e (himg.symm ▸ c.val.property) := by
  let := refineLinearOrder o
  intro himg
  have hmono : StrictMono e := fun i j hij => refineLinearOrder_lt_of_lt o (he hij)
  have hmem (i : Fin (n + 1)) : e i ∈ c.val.val :=
    himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)
  have heq : c.vertexEmbedding = e := DFunLike.coe_injective <|
    (Finset.orderEmbOfFin_unique c.property c.vertexEmbedding_mem
      c.strictMono_vertexEmbedding).trans (Finset.orderEmbOfFin_unique c.property hmem hmono).symm
  subst heq
  exact c.characteristicMap_def

end RealizationCell

end AbstractSimplicialComplex
