/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.OrderedCoupling.Existence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Product
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import Mathlib.Order.Extension.Linear

/-!
# Lifting points to an ordered simplicial product

For partial-order vertex types, every pair of points in two complexes whose faces are chains
admits a lift to their original ordered product. Its barycentric coordinates are nonnegative
joint weights with the prescribed marginals, and its carrier is an original coordinatewise chain.
The proof uses a linear extension only to obtain weights, then reflects order on the two finite
chain supports. It preserves the original vertices, projected faces and realization topology.

This is the existence part of identifying the realization of an ordered simplicial product
with the product of realizations. In particular, it applies to the simplicial cylinder. No
finiteness hypothesis on the vertex types or complexes is required: each pair of points has
finite support.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Theorem 10.21,
  pp. 169–170 (the partial-order product portion).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2
  (triangulating products of polyhedra).
-/

public section

namespace AbstractSimplicialComplex

open TauCeti.SetLike PreAbstractSimplicialComplex.SimplicialMap

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
private theorem le_of_extension_le_on_chain {s : Set α} (hs : IsChain (· ≤ ·) s)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (h : toLinearExtension a ≤ toLinearExtension b) : a ≤ b := by
  rcases hs.total ha hb with hab | hba
  · exact hab
  · have he := le_antisymm h (toLinearExtension.monotone hba)
    change a = b at he
    exact le_of_eq he

omit [DecidableEq α] [DecidableEq β] in
private theorem exists_original_chain_coupling (f : α →₀ ℝ) (g : β →₀ ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hfc : IsChain (· ≤ ·) (f.support : Set α))
    (hgc : IsChain (· ≤ ·) (g.support : Set β))
    (hmass : f.sum (fun _ r => r) = g.sum (fun _ r => r)) :
    ∃ w : (α × β) →₀ ℝ, 0 ≤ w ∧ IsChain (· ≤ ·) (w.support : Set (α × β)) ∧
      Finsupp.mapDomain Prod.fst w = f ∧ Finsupp.mapDomain Prod.snd w = g := by
  classical
  obtain ⟨w, hw, hc, hfst, hsnd⟩ :=
    Finsupp.exists_nonneg_isChain_mapDomain (α := LinearExtension α) (β := LinearExtension β)
      f g hf hg hmass
  let w' : (α × β) →₀ ℝ := w
  have hw' : 0 ≤ w' := hw
  have hfst' : Finsupp.mapDomain (Prod.fst : α × β → α) w' = f := hfst
  have hsnd' : Finsupp.mapDomain (Prod.snd : α × β → β) w' = g := hsnd
  have hc' : IsChain (fun p q : α × β ↦
      toLinearExtension p.1 ≤ toLinearExtension q.1 ∧
      toLinearExtension p.2 ≤ toLinearExtension q.2) (w'.support : Set (α × β)) := hc
  have hp (p : α × β) (h : p ∈ w'.support) : p.1 ∈ f.support := by
    rw [← hfst', Finsupp.support_mapDomain_of_nonneg hw']
    exact Finset.mem_image_of_mem _ h
  have hq (p : α × β) (h : p ∈ w'.support) : p.2 ∈ g.support := by
    rw [← hsnd', Finsupp.support_mapDomain_of_nonneg hw']
    exact Finset.mem_image_of_mem _ h
  refine ⟨w', hw', ?_, hfst', hsnd'⟩
  intro p hwp q hwq hpq
  exact (hc' hwp hwq hpq).imp
    (fun h ↦ ⟨le_of_extension_le_on_chain hfc (hp p hwp) (hp q hwq) h.1,
      le_of_extension_le_on_chain hgc (hq p hwp) (hq q hwq) h.2⟩)
    (fun h ↦ ⟨le_of_extension_le_on_chain hfc (hp q hwq) (hp p hwp) h.1,
      le_of_extension_le_on_chain hgc (hq q hwq) (hq p hwp) h.2⟩)

/-- Every pair of realization points has a lift to the ordered product under the two
canonical realization projections. -/
theorem exists_realization_orderedProd (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β)
    (hK : ∀ σ ∈ K, IsChain (· ≤ ·) (σ : Set α))
    (hL : ∀ σ ∈ L, IsChain (· ≤ ·) (σ : Set β))
    (x : Realization K) (y : Realization L) :
    ∃ z : Realization (orderedProd K L),
      (orderedProdFst K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex |>.domainRestrict
          (by rw [orderedProd_toPreAbstractSimplicialComplex])).realizationMap z = x ∧
      (orderedProdSnd K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex |>.domainRestrict
          (by rw [orderedProd_toPreAbstractSimplicialComplex])).realizationMap z = y := by
  obtain ⟨w, hw, hchain, hwx, hwy⟩ := exists_original_chain_coupling x.val y.val
    (Realization.nonneg K x) (Realization.nonneg L y)
    (hK _ (support_mem K x)) (hL _ (support_mem L y))
    ((Realization.sum_eq_one K x).trans (Realization.sum_eq_one L y).symm)
  have hface : w.support ∈ orderedProd K L := by
    rw [mem_orderedProd_iff]
    refine ⟨?_, ?_, hchain⟩
    · rw [← Finsupp.support_mapDomain_of_nonneg hw, hwx]
      exact support_mem K x
    · rw [← Finsupp.support_mapDomain_of_nonneg hw, hwy]
      exact support_mem L y
  have hmass : w.sum (fun _ r => r) = 1 := by
    have h := Finsupp.sum_mapDomain_index (s := w) (f := Prod.fst)
      (h := fun _ (r : ℝ) => r) (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hwx, Realization.sum_eq_one K x] at h
    exact h.symm
  have hwmem : w ∈ (standardGeometricComplex (orderedProd K L)).space := by
    refine mem_realization_iff.mpr ⟨w.support, hface, ?_⟩
    simpa only [Finset.coe_image] using
      (mem_standardSimplex_iff (σ := w.support)).mpr ⟨hw, hmass, Finset.Subset.refl _⟩
  refine ⟨⟨w, hwmem⟩, ?_, ?_⟩
  · apply Subtype.ext
    simpa only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_domainRestrict, coe_orderedProdFst] using hwx
  · apply Subtype.ext
    simpa only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_domainRestrict, coe_orderedProdSnd] using hwy

end AbstractSimplicialComplex
