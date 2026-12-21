/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Extension.Refine
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# The CW structure of a realization ordered by a map to a linear order

The CW structure `AbstractSimplicialComplex.realizationCWComplex` on a weak simplicial realization
uses a linear order on the vertex type to enumerate each face. Often the vertices come instead
with a map `o : ι → α` into a linear order which is injective on every face, such as a height
function or the dimension of the face a vertex of a barycentric subdivision stands for, and each
face should be enumerated increasingly in `o`.

This file uses the refinement of `o` to a linear order on `ι`, `TauCeti.refineLinearOrder o` from
`TauCeti.Order.Extension.Refine`. On a face where `o` is injective the refined order is the order
of `o`, so the increasing enumeration of the face in the refined order is its increasing
enumeration in `o` (`AbstractSimplicialComplex.RealizationCell.strictMono_comp_vertexEmbedding`,
with `TauCeti.refineLinearOrder_lt_iff_of_injOn`). The characteristic maps of the resulting CW
structure `AbstractSimplicialComplex.orderedRealizationCWComplex`, which is `realizationCWComplex`
for the refined order (`AbstractSimplicialComplex.orderedRealizationCWComplex_def`), therefore do
not depend on the order chosen on the fibres
(`AbstractSimplicialComplex.RealizationCell.characteristicMap_refineLinearOrder`).

Every statement about `realizationCWComplex` for a linearly ordered vertex type holds for this
structure, with `refineLinearOrder o` as the order: the cellularity of simplicial maps
(`PreAbstractSimplicialComplex.SimplicialMap.isCellular_realizationMap`), the naturality of
characteristic maps under simplicial maps increasing on faces
(`PreAbstractSimplicialComplex.SimplicialMap.realizationMap_characteristicMap`, whose hypothesis
can be checked in `o` by `TauCeti.refineLinearOrder_lt_iff_of_injOn` or
`TauCeti.strictMonoOn_refineLinearOrder`) and the identification of the
cellular chain complex with the ordered simplicial chain complex
(`TauCeti.cellularChainComplexRealizationIso`).

## Main definitions

* `AbstractSimplicialComplex.orderedRealizationCWComplex`: the CW structure on `Realization K`
  whose characteristic maps enumerate each face increasingly in `o`.
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

open TauCeti

variable {ι α : Type*} [LinearOrder α] (o : ι → α)

/-- The CW structure on `Realization K` ordered by `o`: the CW structure of
`realizationCWComplex` for the linear order `refineLinearOrder o`. When `o` is injective on every
face, its characteristic maps enumerate each face increasingly in `o`
(`RealizationCell.characteristicMap_refineLinearOrder`). -/
@[instance_reducible]
def orderedRealizationCWComplex (K : AbstractSimplicialComplex ι) :
    Topology.CWComplex (univ : Set (Realization K)) :=
  letI := refineLinearOrder o
  realizationCWComplex K

/-- The ordered CW structure is `realizationCWComplex` for the refined order. -/
theorem orderedRealizationCWComplex_def (K : AbstractSimplicialComplex ι) :
    orderedRealizationCWComplex o K = @realizationCWComplex ι (refineLinearOrder o) K :=
  (rfl)

namespace RealizationCell

variable {o} {K : AbstractSimplicialComplex ι} {n : ℕ}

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
