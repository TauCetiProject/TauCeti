/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph

/-!
# Products of order complexes

The order complex of the coordinatewise product is exactly the native ordered product,
on the original pairs of vertices. Its canonical marginals are bijective without finiteness.
When the product has finitely many faces, the identification is a homeomorphism; in particular
this applies to finite partial orders. No chosen linear extension occurs in the public API.

This is the partial-order, finite-product-face portion of Kozlov, *Combinatorial Algebraic
Topology* (Springer, 2008), Theorem 10.21, pp. 169–170, and Example 10.22, pp. 170–171.
The arbitrary acyclic-category and infinite weak-product statements are outside this result.
The construction was aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

namespace TauCeti.AbstractSimplicialComplex

section Preorder

variable {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q]

/-- The two native complexes have exactly the same faces on the same pairs of vertices.
This combinatorial identity already holds for preorders. -/
theorem orderComplex_prod :
    orderComplex (P × Q) = (orderComplex P).orderedProd (orderComplex Q) := by
  apply SetLike.ext
  intro σ
  rw [mem_orderComplex_iff, _root_.AbstractSimplicialComplex.mem_orderedProd_iff,
    mem_orderComplex_iff, mem_orderComplex_iff]
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨⟨Finset.image_nonempty.mpr hne, ?_⟩,
      ⟨Finset.image_nonempty.mpr hne, ?_⟩, hc⟩
    · simpa only [Finset.coe_image] using monotone_fst.isChain_image hc
    · simpa only [Finset.coe_image] using monotone_snd.isChain_image hc
  · rintro ⟨⟨hne, _⟩, _, hc⟩
    exact ⟨Finset.image_nonempty.mp hne, hc⟩

end Preorder

section PartialOrder

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq P] [DecidableEq Q]

/-- The marginals of the original order-complex product are pointwise bijective, even for
infinite partial orders. -/
theorem orderComplex_orderedProdRealizationMap_bijective :
    Function.Bijective ((orderComplex P).orderedProdRealizationMap (orderComplex Q)) :=
  ⟨_root_.AbstractSimplicialComplex.orderedProdRealizationMap_injective _ _,
    _root_.AbstractSimplicialComplex.orderedProdRealizationMap_surjective _ _
      (fun _ h ↦ (mem_orderComplex_iff.mp h).2)
      (fun _ h ↦ (mem_orderComplex_iff.mp h).2)⟩

/-- The actual realization of the product poset is identified with the two factor
realizations by the existing canonical marginal homeomorphism. The carrier and topology
are transported only along the exact same-vertex equality `orderComplex_prod`. -/
def orderComplexProdRealizationHomeomorph
    (hprod : ((orderComplex P).orderedProd (orderComplex Q)).faces.Finite) :
    _root_.AbstractSimplicialComplex.Realization (orderComplex (P × Q)) ≃ₜ
      _root_.AbstractSimplicialComplex.Realization (orderComplex P) ×
        _root_.AbstractSimplicialComplex.Realization (orderComplex Q) :=
  Eq.rec (motive := fun C _ ↦ _root_.AbstractSimplicialComplex.Realization C ≃ₜ
      _root_.AbstractSimplicialComplex.Realization (orderComplex P) ×
        _root_.AbstractSimplicialComplex.Realization (orderComplex Q))
    ((orderComplex P).orderedProdRealizationHomeomorph (orderComplex Q) hprod
      (fun _ h ↦ (mem_orderComplex_iff.mp h).2)
      (fun _ h ↦ (mem_orderComplex_iff.mp h).2)) orderComplex_prod.symm

variable (hprod : ((orderComplex P).orderedProd (orderComplex Q)).faces.Finite)

/-- The first coordinate of the homeomorphism is exactly the original first marginal. -/
@[simp]
theorem orderComplexProdRealizationHomeomorph_fst_val
    (x : _root_.AbstractSimplicialComplex.Realization (orderComplex (P × Q))) :
    (orderComplexProdRealizationHomeomorph hprod x).1.val =
      Finsupp.mapDomain Prod.fst x.val := by
  unfold orderComplexProdRealizationHomeomorph
  generalize_proofs hP hQ hEq
  generalize orderComplex (P × Q) = C at hEq x ⊢
  cases hEq
  simpa only [_root_.AbstractSimplicialComplex.orderedProdRealizationHomeomorph_apply]
    using _root_.AbstractSimplicialComplex.orderedProdRealizationMap_fst_val _ _ x

/-- The second coordinate of the homeomorphism is exactly the original second marginal. -/
@[simp]
theorem orderComplexProdRealizationHomeomorph_snd_val
    (x : _root_.AbstractSimplicialComplex.Realization (orderComplex (P × Q))) :
    (orderComplexProdRealizationHomeomorph hprod x).2.val =
      Finsupp.mapDomain Prod.snd x.val := by
  unfold orderComplexProdRealizationHomeomorph
  generalize_proofs hP hQ hEq
  generalize orderComplex (P × Q) = C at hEq x ⊢
  cases hEq
  simpa only [_root_.AbstractSimplicialComplex.orderedProdRealizationHomeomorph_apply]
    using _root_.AbstractSimplicialComplex.orderedProdRealizationMap_snd_val _ _ x

/-- The inverse preserves the prescribed first marginal on original vertices. -/
@[simp]
theorem orderComplexProdRealizationHomeomorph_symm_fst_val
    (p : _root_.AbstractSimplicialComplex.Realization (orderComplex P) ×
      _root_.AbstractSimplicialComplex.Realization (orderComplex Q)) :
    Finsupp.mapDomain Prod.fst
      ((orderComplexProdRealizationHomeomorph hprod).symm p).val = p.1.val := by
  have h := congrArg (fun q ↦ q.1.val)
    ((orderComplexProdRealizationHomeomorph hprod).apply_symm_apply p)
  simpa only [orderComplexProdRealizationHomeomorph_fst_val] using h

/-- The inverse preserves the prescribed second marginal on original vertices. -/
@[simp]
theorem orderComplexProdRealizationHomeomorph_symm_snd_val
    (p : _root_.AbstractSimplicialComplex.Realization (orderComplex P) ×
      _root_.AbstractSimplicialComplex.Realization (orderComplex Q)) :
    Finsupp.mapDomain Prod.snd
      ((orderComplexProdRealizationHomeomorph hprod).symm p).val = p.2.val := by
  have h := congrArg (fun q ↦ q.2.val)
    ((orderComplexProdRealizationHomeomorph hprod).apply_symm_apply p)
  simpa only [orderComplexProdRealizationHomeomorph_snd_val] using h

/-- A pair vertex maps to exactly the original two factor vertices. -/
@[simp]
theorem orderComplexProdRealizationHomeomorph_vertex (p : P) (q : Q) :
    orderComplexProdRealizationHomeomorph hprod
        (_root_.AbstractSimplicialComplex.vertex (orderComplex (P × Q)) (p, q)) =
      (_root_.AbstractSimplicialComplex.vertex (orderComplex P) p,
        _root_.AbstractSimplicialComplex.vertex (orderComplex Q) q) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [orderComplexProdRealizationHomeomorph_fst_val,
      orderComplexProdRealizationHomeomorph_snd_val,
      _root_.AbstractSimplicialComplex.vertex_val, Finsupp.mapDomain_single]

/-- Naturality on the original product posets. The original monotone maps may identify
vertices; they need not preserve any arbitrarily chosen linear extension. -/
theorem orderComplexProdRealizationHomeomorph_natural
    {P' Q' : Type*} [PartialOrder P'] [PartialOrder Q']
    [DecidableEq P'] [DecidableEq Q']
    (hprod' : ((orderComplex P').orderedProd (orderComplex Q')).faces.Finite)
    (f : P →o P') (g : Q →o Q')
    (x : _root_.AbstractSimplicialComplex.Realization (orderComplex (P × Q))) :
    let fg : P × Q →o P' × Q' :=
      ⟨fun p ↦ (f p.1, g p.2), fun _ _ h ↦ ⟨f.monotone h.1, g.monotone h.2⟩⟩
    orderComplexProdRealizationHomeomorph hprod'
        ((orderComplexMap fg).realizationMap x) =
      ((orderComplexMap f).realizationMap (orderComplexProdRealizationHomeomorph hprod x).1,
        (orderComplexMap g).realizationMap (orderComplexProdRealizationHomeomorph hprod x).2) := by
  dsimp only
  apply Prod.ext <;> apply Subtype.ext
  · simp only [orderComplexProdRealizationHomeomorph_fst_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_orderComplexMap, ← Finsupp.mapDomain_comp, Function.comp_def]
    rfl
  · simp only [orderComplexProdRealizationHomeomorph_snd_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_orderComplexMap, ← Finsupp.mapDomain_comp, Function.comp_def]
    rfl

/-- Finite partial orders supply the product-face finiteness required by the canonical
homeomorphism. Neither a global linear order nor a re-triangulation is chosen. -/
@[expose]
def finiteOrderComplexProdRealizationHomeomorph [Finite P] [Finite Q] :
    _root_.AbstractSimplicialComplex.Realization (orderComplex (P × Q)) ≃ₜ
      _root_.AbstractSimplicialComplex.Realization (orderComplex P) ×
        _root_.AbstractSimplicialComplex.Realization (orderComplex Q) :=
  by
    let := Fintype.ofFinite P
    let := Fintype.ofFinite Q
    exact orderComplexProdRealizationHomeomorph (Set.toFinite _)

end PartialOrder

end TauCeti.AbstractSimplicialComplex
