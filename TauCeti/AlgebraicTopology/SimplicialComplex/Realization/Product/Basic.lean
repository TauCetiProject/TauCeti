/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Product
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Coordinate projections of a realized ordered product

The staircase triangulation has a continuous map to the product of its factor realizations.
Its coordinates add barycentric weights along the corresponding vertex projection.
-/

public section

noncomputable section

namespace AbstractSimplicialComplex

section Projections

variable {α β : Type*} [LE α] [LE β] [DecidableEq α] [DecidableEq β]

/-- The coordinate projections of the staircase triangulation, realized continuously.
Each coordinate adds barycentric weights over a fibre of the corresponding vertex projection. -/
def orderedProdRealizationMap (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) :
    C(Realization (K.orderedProd L), Realization K × Realization L) :=
  let fst' : PreAbstractSimplicialComplex.SimplicialMap
      (K.orderedProd L).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    (PreAbstractSimplicialComplex.SimplicialMap.orderedProdFst
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex).domainRestrict
        (by rw [orderedProd_toPreAbstractSimplicialComplex])
  let snd' : PreAbstractSimplicialComplex.SimplicialMap
      (K.orderedProd L).toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex :=
    (PreAbstractSimplicialComplex.SimplicialMap.orderedProdSnd
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex).domainRestrict
        (by rw [orderedProd_toPreAbstractSimplicialComplex])
  fst'.realizationMap.prodMk snd'.realizationMap

/-- The first marginal of the barycentric coordinates. -/
@[simp]
theorem orderedProdRealizationMap_fst_val (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (x : Realization (K.orderedProd L)) :
    (K.orderedProdRealizationMap L x).1.val = Finsupp.mapDomain Prod.fst x.val := by
  simp [orderedProdRealizationMap]

/-- The second marginal of the barycentric coordinates. -/
@[simp]
theorem orderedProdRealizationMap_snd_val (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (x : Realization (K.orderedProd L)) :
    (K.orderedProdRealizationMap L x).2.val = Finsupp.mapDomain Prod.snd x.val := by
  simp [orderedProdRealizationMap]

/-- A product vertex projects to its two factor vertices. -/
@[simp]
theorem orderedProdRealizationMap_vertex (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) (a : α) (b : β) :
    K.orderedProdRealizationMap L (vertex (K.orderedProd L) (a, b)) =
      (vertex K a, vertex L b) := by
  simp [orderedProdRealizationMap]

end Projections

variable {α β : Type*} [Preorder α] [Preorder β] [DecidableEq α] [DecidableEq β]

/-- The canonical marginals commute with original-order monotone simplicial factor maps.
The vertex maps may identify vertices; no injectivity or extension-order hypothesis is used. -/
theorem orderedProdRealizationMap_natural
    {γ δ : Type*} [Preorder γ] [Preorder δ] [DecidableEq γ] [DecidableEq δ]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (K' : AbstractSimplicialComplex γ) (L' : AbstractSimplicialComplex δ)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex L'.toPreAbstractSimplicialComplex)
    (hf : Monotone f) (hg : Monotone g) (x : Realization (K.orderedProd L)) :
    let fg : PreAbstractSimplicialComplex.SimplicialMap
        (K.orderedProd L).toPreAbstractSimplicialComplex
        (K'.orderedProd L').toPreAbstractSimplicialComplex :=
      ((PreAbstractSimplicialComplex.SimplicialMap.orderedProdMap f g hf hg).domainRestrict
        (by rw [orderedProd_toPreAbstractSimplicialComplex])).codomainExtend
          (by rw [orderedProd_toPreAbstractSimplicialComplex])
    K'.orderedProdRealizationMap L' (fg.realizationMap x) =
      (f.realizationMap (K.orderedProdRealizationMap L x).1,
        g.realizationMap (K.orderedProdRealizationMap L x).2) := by
  dsimp only
  apply Prod.ext <;> apply Subtype.ext
  · simp only [orderedProdRealizationMap_fst_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_domainRestrict,
      PreAbstractSimplicialComplex.SimplicialMap.coe_codomainExtend,
      PreAbstractSimplicialComplex.SimplicialMap.coe_orderedProdMap,
      ← Finsupp.mapDomain_comp, Function.comp_def]
  · simp only [orderedProdRealizationMap_snd_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_domainRestrict,
      PreAbstractSimplicialComplex.SimplicialMap.coe_codomainExtend,
      PreAbstractSimplicialComplex.SimplicialMap.coe_orderedProdMap,
      ← Finsupp.mapDomain_comp, Function.comp_def]

end AbstractSimplicialComplex
