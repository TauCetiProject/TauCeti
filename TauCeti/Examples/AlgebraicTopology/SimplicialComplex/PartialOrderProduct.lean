/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.PartialOrder
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Cylinder

/-!
# Original partial-order product consumers

These ordinary imports exercise the original vertices, faces and canonical marginal maps.
The V-poset and the antichain have no total order. The branch collapse is monotone but
noninjective, and the triangle boundary is a chain-face complex which is not flag.
The empty-times-infinite example uses only product-face finiteness. The last two examples
explain why face-chain and antisymmetry assumptions cannot be omitted.

Kozlov, *Combinatorial Algebraic Topology*, Example 10.22, pp. 170–171, supplies the square
convention. This contribution was aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TauCeti.Examples.PartialOrderProduct

/-- A root below two incomparable branches. -/
inductive V
  | root | left | right
  deriving DecidableEq, Fintype

instance : PartialOrder V where
  le a b := a = .root ∨ a = b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h | rfl
    · exact Or.inl h
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with ha | h
    · rcases hba with hb | h
      · exact ha.trans hb.symm
      · exact h.symm
    · exact h

instance (a b : V) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a = .root ∨ a = b))

example : ¬ V.left ≤ V.right ∧ ¬ V.right ≤ V.left := by decide

example : orderComplex (V × V) = (orderComplex V).orderedProd (orderComplex V) :=
  orderComplex_prod

example : Realization (orderComplex (V × V)) ≃ₜ
    Realization (orderComplex V) × Realization (orderComplex V) :=
  finiteOrderComplexProdRealizationHomeomorph

example (x : Realization (orderComplex (V × V))) :
    (finiteOrderComplexProdRealizationHomeomorph (P := V) (Q := V) x).1.val =
      Finsupp.mapDomain Prod.fst x.val := by
  simpa only [finiteOrderComplexProdRealizationHomeomorph]
    using orderComplexProdRealizationHomeomorph_fst_val _ x

example : ({V.left, V.right} : Finset V) ∉ orderComplex V := by
  rw [pair_mem_orderComplex_iff]
  decide

-- The square has the two staircase triangles and no off-diagonal edge.
example : ({((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 1)} : Finset (Fin 2 × Fin 2)) ∈
    orderedProd (⊤ : AbstractSimplicialComplex (Fin 2)) ⊤ :=
  fstLeSndTriangle_mem_orderedProd_finTwo

example : ({((0 : Fin 2), (0 : Fin 2)), (1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) ∈
    orderedProd (⊤ : AbstractSimplicialComplex (Fin 2)) ⊤ :=
  sndLeFstTriangle_mem_orderedProd_finTwo

example : ({((0 : Fin 2), (1 : Fin 2)), (1, 0)} : Finset (Fin 2 × Fin 2)) ∉
    orderedProd (⊤ : AbstractSimplicialComplex (Fin 2)) ⊤ :=
  offDiagonalPair_notMem_orderedProd_finTwo

example : (Finset.univ : Finset (Fin 2 × Fin 2)) ∉
    orderedProd (⊤ : AbstractSimplicialComplex (Fin 2)) ⊤ := by
  intro h
  exact offDiagonalPair_notMem_orderedProd_finTwo
    ((orderedProd (⊤ : AbstractSimplicialComplex (Fin 2)) ⊤).isRelLowerSet_faces.mem_of_le
      h (Finset.subset_univ _) (Finset.insert_nonempty _ _))

/-- Two incomparable points, with the equality partial order. -/
inductive Antichain
  | a | b
  deriving DecidableEq, Fintype

instance : PartialOrder Antichain where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance (u v : Antichain) : Decidable (u ≤ v) :=
  inferInstanceAs (Decidable (u = v))

example (x : Realization (orderComplex (Antichain × V))) :
    (finiteOrderComplexProdRealizationHomeomorph (P := Antichain) (Q := V) x).2.val =
      Finsupp.mapDomain Prod.snd x.val := by
  simpa only [finiteOrderComplexProdRealizationHomeomorph]
    using orderComplexProdRealizationHomeomorph_snd_val _ x

example {σ : Finset (Antichain × V)} (hσ : σ ∈ orderComplex (Antichain × V))
    {p q : Antichain × V} (hp : p ∈ σ) (hq : q ∈ σ) : p.1 = q.1 := by
  rcases le_or_le_of_mem_orderComplex hσ hp hq with h | h
  · exact h.1
  · exact h.1.symm

/-- Collapsing one branch onto the root is monotone and identifies vertices. -/
def branchCollapse : V →o Fin 2 where
  toFun
    | .left => 1
    | _ => 0
  monotone' a b hab := by
    rcases hab with rfl | rfl
    · exact Fin.zero_le _
    · exact le_rfl

example : branchCollapse V.root = branchCollapse V.right ∧ V.root ≠ V.right := by decide

example (x : Realization (orderComplex (V × V))) :
    let fg : V × V →o Fin 2 × V :=
      ⟨fun p ↦ (branchCollapse p.1, p.2), fun _ _ h ↦ ⟨branchCollapse.monotone h.1, h.2⟩⟩
    orderComplexProdRealizationHomeomorph (Set.toFinite _)
        ((orderComplexMap fg).realizationMap x) =
      ((orderComplexMap branchCollapse).realizationMap
        (orderComplexProdRealizationHomeomorph (Set.toFinite _) x).1,
        (orderComplexMap (OrderHom.id : V →o V)).realizationMap
          (orderComplexProdRealizationHomeomorph (Set.toFinite _) x).2) :=
  orderComplexProdRealizationHomeomorph_natural _ _ branchCollapse OrderHom.id x

-- The existing native `orderedProdMap` square, directly on the original ordered product.
example (x : Realization ((orderComplex V).orderedProd (orderComplex V))) :
    let f := orderComplexMap branchCollapse
    let g := orderComplexMap (OrderHom.id : V →o V)
    let hf : Monotone f := by simpa only [f, coe_orderComplexMap] using branchCollapse.monotone
    let hg : Monotone g := by simpa only [g, coe_orderComplexMap] using OrderHom.id.monotone
    let fg : PreAbstractSimplicialComplex.SimplicialMap
        ((orderComplex V).orderedProd (orderComplex V)).toPreAbstractSimplicialComplex
        ((orderComplex (Fin 2)).orderedProd (orderComplex V)).toPreAbstractSimplicialComplex :=
      ((PreAbstractSimplicialComplex.SimplicialMap.orderedProdMap f g hf hg).domainRestrict
        (by rw [orderedProd_toPreAbstractSimplicialComplex])).codomainExtend
          (by rw [orderedProd_toPreAbstractSimplicialComplex])
    (orderComplex (Fin 2)).orderedProdRealizationMap (orderComplex V) (fg.realizationMap x) =
      (f.realizationMap ((orderComplex V).orderedProdRealizationMap (orderComplex V) x).1,
        g.realizationMap ((orderComplex V).orderedProdRealizationMap (orderComplex V) x).2) := by
  dsimp only
  exact orderedProdRealizationMap_natural _ _ _ _ _ _ _ _ x

/-- The boundary of the triangle, on its original linearly ordered vertices. -/
def triangleBoundary : AbstractSimplicialComplex (Fin 3) where
  faces := {σ | σ.Nonempty ∧ σ.card ≤ 2}
  isRelLowerSet_faces := fun _ hσ ↦ ⟨hσ.1, fun _ hsub hne ↦
    ⟨hne, (Finset.card_le_card hsub).trans hσ.2⟩⟩
  singleton_mem _ := by simp

example : (∀ a b : Fin 3, ({a, b} : Finset (Fin 3)) ∈ triangleBoundary) ∧
    (Finset.univ : Finset (Fin 3)) ∉ triangleBoundary := by
  constructor
  · intro a b
    exact ⟨Finset.insert_nonempty _ _, by by_cases h : a = b <;> simp [h]⟩
  · change ¬ ((Finset.univ : Finset (Fin 3)).Nonempty ∧ Finset.univ.card ≤ 2)
    decide

example : Realization (triangleBoundary.orderedProd (orderComplex V)) ≃ₜ
    Realization triangleBoundary × Realization (orderComplex V) :=
  triangleBoundary.orderedProdRealizationHomeomorph (orderComplex V) (Set.toFinite _)
    (fun _ _ _ _ _ _ _ ↦ le_total _ _) (fun _ h ↦ (mem_orderComplex_iff.mp h).2)

example : Realization (orderComplex (Empty × ℕ)) ≃ₜ
    Realization (orderComplex Empty) × Realization (orderComplex ℕ) := by
  let : Fintype (Empty × ℕ) := Fintype.ofIsEmpty
  exact orderComplexProdRealizationHomeomorph (Set.toFinite _)

example : ¬ (orderComplex ℕ).faces.Finite :=
  infinite_faces (orderComplex ℕ)

-- A genuine realization point on an antichain edge cannot have a product lift.
example : ¬ Function.Surjective
    ((⊤ : AbstractSimplicialComplex Antichain).orderedProdRealizationMap
      (⊤ : AbstractSimplicialComplex (Fin 1))) := by
  intro h
  obtain ⟨x, hx⟩ := exists_support_eq
    (K := (⊤ : AbstractSimplicialComplex Antichain))
    (σ := {Antichain.a, Antichain.b}) (by exact Finset.insert_nonempty _ _)
  obtain ⟨z, hz⟩ := h (x, vertex (⊤ : AbstractSimplicialComplex (Fin 1)) 0)
  have hm : Finsupp.mapDomain Prod.fst z.val = x.val := by
    simpa only [orderedProdRealizationMap_fst_val] using congrArg (fun p ↦ p.1.val) hz
  have hc := monotone_fst.isChain_image (isChain_of_mem_orderedProd (support_mem _ z))
  rw [← Finset.coe_image, ← Finsupp.support_mapDomain_of_nonneg (Realization.nonneg _ z),
    hm, hx] at hc
  have hab := hc.total (x := Antichain.a) (y := Antichain.b) (by simp) (by simp)
  rcases hab with hab | hba
  · exact (by decide : Antichain.a ≠ Antichain.b) hab
  · exact (by decide : Antichain.b ≠ Antichain.a) hba

/-- The indiscrete two-point preorder: both directions hold between any vertices. -/
inductive Indiscrete
  | a | b
  deriving DecidableEq, Fintype

instance : Preorder Indiscrete where
  le _ _ := True
  le_refl _ := True.intro
  le_trans _ _ _ _ _ := True.intro

private def halfPair (p q : Indiscrete × Indiscrete) :
    Realization ((⊤ : AbstractSimplicialComplex Indiscrete).orderedProd
      (⊤ : AbstractSimplicialComplex Indiscrete)) := by
  let w : (Indiscrete × Indiscrete) →₀ ℝ :=
    Finsupp.single p (1 / 2) + Finsupp.single q (1 / 2)
  have hn (i : Indiscrete × Indiscrete) : 0 ≤ w i := by
    dsimp only [w]
    rw [add_apply]
    apply add_nonneg <;> simp only [Finsupp.single_apply] <;> split_ifs <;> norm_num
  have hs : w.sum (fun _ r ↦ r) = 1 := by
    dsimp only [w]
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
    norm_num
  have hne : w.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro hw
    simp [hw] at hs
  refine ⟨w, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨hn, hs, ?_⟩⟩
  rw [mem_orderedProd_iff]
  exact ⟨Finset.image_nonempty.mpr hne, Finset.image_nonempty.mpr hne,
    fun _ _ _ _ _ ↦ Or.inl ⟨True.intro, True.intro⟩⟩

-- Two distinct original chain-supported points have the same marginals in a preorder.
example :
    let d := halfPair (Indiscrete.a, Indiscrete.a) (Indiscrete.b, Indiscrete.b)
    let a := halfPair (Indiscrete.a, Indiscrete.b) (Indiscrete.b, Indiscrete.a)
    d ≠ a ∧
      (⊤ : AbstractSimplicialComplex Indiscrete).orderedProdRealizationMap
        (⊤ : AbstractSimplicialComplex Indiscrete) d =
        (⊤ : AbstractSimplicialComplex Indiscrete).orderedProdRealizationMap
        (⊤ : AbstractSimplicialComplex Indiscrete) a := by
  dsimp only
  constructor
  · intro h
    have he := congrArg (fun x ↦ x.val (Indiscrete.a, Indiscrete.a)) h
    norm_num [halfPair, Finsupp.single_apply] at he
  · apply Prod.ext <;> apply Subtype.ext <;>
      simp [orderedProdRealizationMap_fst_val, orderedProdRealizationMap_snd_val,
        halfPair, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]

end TauCeti.Examples.PartialOrderProduct
