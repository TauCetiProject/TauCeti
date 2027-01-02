/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Sym2
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Tree
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Sum
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Otter's formula for unlabelled free trees

Cutting the distinguished edge of a tree leaves two trees, one on each side of the edge, each
rooted at its end of the edge. Up to isomorphism this identifies trees with a distinguished
oriented edge with ordered pairs of rooted trees, and trees with a distinguished edge with
unordered pairs of rooted trees, the size of a tree being the sum of the sizes of the two pieces.
With `T` and `t` the ordinary generating functions of rooted and free trees, the arc-rooted trees
therefore have generating function `T²`, twice the edge-rooted trees have `T² + T(x²)`, and the
dissymmetry theorem `T + E = t + A` gives **Otter's formula** `2 t = 2 T − T² + T(x²)`.

## Main definitions

* `TauCeti.CombinatorialClass.arcRootedTreesEquivProd`: arc-rooted trees are ordered pairs of
  rooted trees, characterized by `arcRootedTreesEquivProd_mk`.
* `TauCeti.CombinatorialClass.edgeRootedTreesEquivSym2`: edge-rooted trees are unordered pairs of
  rooted trees, characterized by `edgeRootedTreesEquivSym2_mk`.

## Main results

* `TauCeti.CombinatorialClass.ogf_arcRootedTrees`: the arc-rooted trees have generating function
  `T²`.
* `TauCeti.CombinatorialClass.two_mul_ogf_edgeRootedTrees`: twice the generating function of the
  edge-rooted trees is `T² + T(x²)`.
* `TauCeti.CombinatorialClass.two_mul_ogf_freeTrees`: Otter's formula `2 t = 2 T − T² + T(x²)`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, (57),
  p. 481.
* F. Bergeron, G. Labelle, P. Leroux, *Combinatorial Species and Tree-like Structures*, Cambridge
  University Press, 1998, §4.1, (5), p. 279.
-/

public section

open SimpleGraph

namespace TauCeti.CombinatorialClass

/-! ### Cutting the distinguished oriented edge -/

private abbrev AR (n : ℕ) :=
  {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2}

-- The two rooted trees left by cutting the distinguished edge: the side of the source, rooted at
-- the source, and the side of the target, rooted at the target.
private noncomputable def cutPair {n : ℕ} (p : AR n) :
    rootedTrees.Carrier × rootedTrees.Carrier :=
  let h := p.property.1.exists_iso_sumSupEdge p.property.2
  (rootedTrees.mk (p.val.1.induce h.choose) ⟨p.val.2.1, h.choose_spec.choose⟩
      h.choose_spec.choose_spec.choose_spec.1,
    rootedTrees.mk (p.val.1.induce h.chooseᶜ) ⟨p.val.2.2, h.choose_spec.choose_spec.choose⟩
      h.choose_spec.choose_spec.choose_spec.2.1)

private theorem cutPair_spec {n : ℕ} (p : AR n) :
    ∃ (S : Set (Fin n)) (hu : p.val.2.1 ∈ S) (hv : p.val.2.2 ∉ S)
      (hS : (p.val.1.induce S).IsTree) (hS' : (p.val.1.induce Sᶜ).IsTree),
      (∃ φ : (p.val.1.induce S ⊕g p.val.1.induce Sᶜ) ⊔
          edge (Sum.inl ⟨_, hu⟩) (Sum.inr ⟨_, hv⟩) ≃g p.val.1,
        φ (Sum.inl ⟨_, hu⟩) = p.val.2.1 ∧ φ (Sum.inr ⟨_, hv⟩) = p.val.2.2) ∧
      cutPair p = (rootedTrees.mk _ ⟨_, hu⟩ hS, rootedTrees.mk _ ⟨_, hv⟩ hS') :=
  have h := p.property.1.exists_iso_sumSupEdge p.property.2
  ⟨_, _, _, _, _, h.choose_spec.choose_spec.choose_spec.2.2, rfl⟩

/-- The pieces of a tree obtained by joining two rooted trees along an edge between their roots
are those two rooted trees. -/
private theorem cutPair_eq {n : ℕ} (p : AR n) {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {A : SimpleGraph W₁} {B : SimpleGraph W₂} {a : W₁} {b : W₂} (hA : A.IsTree) (hB : B.IsTree)
    (φ : (A ⊕g B) ⊔ edge (Sum.inl a) (Sum.inr b) ≃g p.val.1) (ha : φ (Sum.inl a) = p.val.2.1)
    (hb : φ (Sum.inr b) = p.val.2.2) :
    cutPair p = (rootedTrees.mk A a hA, rootedTrees.mk B b hB) := by
  obtain ⟨S, hu, hv, hS, hS', ⟨ψ, hψu, hψv⟩, hp⟩ := cutPair_spec p
  rw [hp]
  have h₁ : (φ.trans ψ.symm) (Sum.inl a) = Sum.inl ⟨_, hu⟩ := by
    rw [RelIso.trans_apply, ha, RelIso.symm_apply_eq, hψu]
  have h₂ : (φ.trans ψ.symm) (Sum.inr b) = Sum.inr ⟨_, hv⟩ := by
    rw [RelIso.trans_apply, hb, RelIso.symm_apply_eq, hψv]
  obtain ⟨α, hα⟩ := Iso.exists_iso_left_of_sumSupEdge hA.connected.preconnected
    hS.connected.preconnected (φ.trans ψ.symm) h₁ h₂
  obtain ⟨β, hβ⟩ := Iso.exists_iso_right_of_sumSupEdge hB.connected.preconnected
    hS'.connected.preconnected (φ.trans ψ.symm) h₁ h₂
  exact Prod.ext (rootedTrees.mk_eq_mk_iff.2 ⟨α, hα⟩).symm (rootedTrees.mk_eq_mk_iff.2 ⟨β, hβ⟩).symm

private theorem size_cutPair {n : ℕ} (p : AR n) :
    rootedTrees.size (cutPair p).1 + rootedTrees.size (cutPair p).2 = n := by
  obtain ⟨S, hu, hv, hS, hS', ⟨ψ, -, -⟩, hp⟩ := cutPair_spec p
  rw [hp, rootedTrees.size_mk, rootedTrees.size_mk, ← Nat.card_sum, Nat.card_congr ψ.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Two trees with a distinguished oriented edge are isomorphic exactly when the pieces left by
cutting the edges are. -/
private theorem cutPair_eq_cutPair_iff {n m : ℕ} {p : AR n} {q : AR m} :
    cutPair p = cutPair q ↔
      ∃ φ : p.val.1 ≃g q.val.1, φ p.val.2.1 = q.val.2.1 ∧ φ p.val.2.2 = q.val.2.2 := by
  obtain ⟨S, hu, hv, hS, hS', ⟨ψ, hψu, hψv⟩, hp⟩ := cutPair_spec p
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφu, hφv⟩ ↦ ?_⟩
  · obtain ⟨T, hu', hv', hT, hT', ⟨ψ', hψu', hψv'⟩, hq⟩ := cutPair_spec q
    rw [hp, hq, Prod.ext_iff] at h
    obtain ⟨α, hα⟩ := rootedTrees.mk_eq_mk_iff.1 h.1
    obtain ⟨β, hβ⟩ := rootedTrees.mk_eq_mk_iff.1 h.2
    refine ⟨(ψ.symm.trans (Iso.sumSupEdgeCongr α β hα hβ)).trans ψ', ?_, ?_⟩
    · rw [RelIso.trans_apply, RelIso.trans_apply, ψ.symm_apply_eq.2 hψu.symm,
        Iso.sumSupEdgeCongr_inl, hα, hψu']
    · rw [RelIso.trans_apply, RelIso.trans_apply, ψ.symm_apply_eq.2 hψv.symm,
        Iso.sumSupEdgeCongr_inr, hβ, hψv']
  · rw [hp]
    exact (cutPair_eq q hS hS' (ψ.trans φ) (by rw [RelIso.trans_apply, hψu, hφu])
      (by rw [RelIso.trans_apply, hψv, hφv])).symm

-- The same tree with the orientation of the distinguished edge reversed.
private abbrev revArc {n : ℕ} (p : AR n) : AR n :=
  ⟨(p.val.1, p.val.2.swap), p.property.1, p.property.2.symm⟩

private theorem cutPair_revArc {n : ℕ} (p : AR n) : cutPair (revArc p) = (cutPair p).swap := by
  obtain ⟨S, hu, hv, hS, hS', ⟨ψ, hψu, hψv⟩, hp⟩ := cutPair_spec p
  -- Reversing the arc changes neither the tree nor the pieces, only their order.
  rw [hp, cutPair_eq (revArc p) hS' hS ((Iso.sumSupEdgeComm _ _).trans ψ)
    (by rw [RelIso.trans_apply, Iso.sumSupEdgeComm_inl, hψv]; rfl)
    (by rw [RelIso.trans_apply, Iso.sumSupEdgeComm_inr, hψu]; rfl)]
  rfl

-- Cutting the distinguished oriented edge of the isomorphism classes of size `n`.
private noncomputable def cutQuot (n : ℕ) :
    Quot (ArcRootedTreeRel n) →
      {t : (rootedTrees.prod rootedTrees).Carrier // (rootedTrees.prod rootedTrees).size t = n} :=
  Quot.lift (fun p ↦ ⟨cutPair p, size_cutPair p⟩) fun _ _ h ↦
    Subtype.ext (cutPair_eq_cutPair_iff.2 (arcRootedTreeRel_iff.1 h))

-- Unfolds `cutQuot` and evaluates `Quot.lift` on a representative.
private theorem cutQuot_mk {n : ℕ} (p : AR n) :
    cutQuot n (Quot.mk _ p) = ⟨cutPair p, size_cutPair p⟩ :=
  rfl

private theorem cutQuot_injective (n : ℕ) : Function.Injective (cutQuot n) := by
  rintro ⟨p⟩ ⟨q⟩ h
  exact Quot.sound (arcRootedTreeRel_iff.2 (cutPair_eq_cutPair_iff.1 (congrArg Subtype.val h)))

private theorem cutQuot_surjective (n : ℕ) : Function.Surjective (cutQuot n) := by
  rintro ⟨⟨t₁, t₂⟩, ht⟩
  obtain ⟨a, p₁, rfl⟩ := rootedTrees.exists_mk_eq t₁
  obtain ⟨b, p₂, rfl⟩ := rootedTrees.exists_mk_eq t₂
  have hab : a + b = n := by simpa using ht
  -- Join the two representatives by an edge between their roots, and relabel by `Fin n`.
  let e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr hab)
  let K := (p₁.val.1 ⊕g p₂.val.1) ⊔ edge (Sum.inl p₁.val.2) (Sum.inr p₂.val.2)
  have hK : K.IsTree := p₁.property.sum_sup_edge p₂.property
  let q : AR n := ⟨(K.comap e.symm, (e (Sum.inl p₁.val.2), e (Sum.inr p₂.val.2))),
    (Iso.comap e.symm K).isTree_iff.2 hK, by simp [K, edge_adj]⟩
  refine ⟨Quot.mk _ q, Subtype.ext ?_⟩
  exact cutPair_eq q p₁.property p₂.property (Iso.comap e.symm K).symm (by simp [q])
    (by simp [q])

-- Cutting the distinguished oriented edge, on the isomorphism classes of size `n`.
private noncomputable def arcEquivFiber (n : ℕ) :
    Quot (ArcRootedTreeRel n) ≃
      {t : (rootedTrees.prod rootedTrees).Carrier // (rootedTrees.prod rootedTrees).size t = n} :=
  Equiv.ofBijective (cutQuot n) ⟨cutQuot_injective n, cutQuot_surjective n⟩

-- Unfolds `arcEquivFiber` and `Equiv.ofBijective`, whose function is `cutQuot n`.
private theorem arcEquivFiber_mk {n : ℕ} (p : AR n) :
    arcEquivFiber n (Quot.mk _ p) = ⟨cutPair p, size_cutPair p⟩ :=
  cutQuot_mk p

/-- Cutting the distinguished oriented edge identifies **arc-rooted trees with ordered pairs of
rooted trees**: a tree with an oriented edge from `u` to `v` corresponds to the side of `u`, rooted
at `u`, and the side of `v`, rooted at `v`. -/
noncomputable def arcRootedTreesEquivProd :
    arcRootedTrees.Carrier ≃ (rootedTrees.prod rootedTrees).Carrier :=
  (Equiv.sigmaCongrRight arcEquivFiber).trans (Equiv.sigmaFiberEquiv _)

-- Unfolds `Equiv.trans`, `Equiv.sigmaCongrRight` and `Equiv.sigmaFiberEquiv`; the carrier of
-- `arcRootedTrees` is the sigma type over the sizes only up to unfolding, so `rw` cannot do this.
private theorem arcRootedTreesEquivProd_apply (t : arcRootedTrees.Carrier) :
    arcRootedTreesEquivProd t = (arcEquivFiber t.1 t.2).val :=
  rfl

/-- The size of an arc-rooted tree is the sum of the sizes of the two rooted trees left by cutting
its distinguished edge. -/
@[simp]
theorem size_arcRootedTreesEquivProd (t : arcRootedTrees.Carrier) :
    (rootedTrees.prod rootedTrees).size (arcRootedTreesEquivProd t) = arcRootedTrees.size t :=
  (congrArg _ (arcRootedTreesEquivProd_apply t)).trans (arcEquivFiber t.1 t.2).property

/-- The arc-rooted tree given by a tree on `Fin n` with an oriented edge corresponds to the two
rooted trees joined by that edge. -/
theorem arcRootedTreesEquivProd_mk {n : ℕ}
    (p : {p : SimpleGraph (Fin n) × (Fin n × Fin n) // p.1.IsTree ∧ p.1.Adj p.2.1 p.2.2})
    {W₁ W₂ : Type*} [Finite W₁] [Finite W₂] {A : SimpleGraph W₁} {B : SimpleGraph W₂} {a : W₁}
    {b : W₂} (hA : A.IsTree) (hB : B.IsTree)
    (φ : (A ⊕g B) ⊔ edge (Sum.inl a) (Sum.inr b) ≃g p.val.1) (ha : φ (Sum.inl a) = p.val.2.1)
    (hb : φ (Sum.inr b) = p.val.2.2) :
    arcRootedTreesEquivProd ⟨n, Quot.mk _ p⟩ = (rootedTrees.mk A a hA, rootedTrees.mk B b hB) :=
  ((arcRootedTreesEquivProd_apply _).trans (congrArg Subtype.val (arcEquivFiber_mk p))).trans
    (cutPair_eq p hA hB φ ha hb)

/-! ### Cutting the distinguished edge -/

-- The tree with a distinguished edge obtained by forgetting the orientation.
private def forgetArc {n : ℕ} (p : AR n) : Quot (EdgeRootedTreeRel n) :=
  Quot.mk _ ⟨(p.val.1, s(p.val.2.1, p.val.2.2)), p.property.1, p.property.2⟩

-- The unordered pair of rooted trees left by cutting the distinguished edge.
private noncomputable def cutSym2 {n : ℕ} (p : AR n) :
    {z : rootedTrees.sym2.Carrier // rootedTrees.sym2.size z = n} :=
  ⟨s((cutPair p).1, (cutPair p).2), size_cutPair p⟩

private theorem coe_cutSym2 {n : ℕ} (p : AR n) :
    (cutSym2 p).val = s((cutPair p).1, (cutPair p).2) := by
  rw [cutSym2]

private theorem forgetArc_surjective (n : ℕ) : Function.Surjective (forgetArc (n := n)) := by
  rintro ⟨⟨⟨G, e⟩, hG, he⟩⟩
  induction e using Sym2.ind with
  | mk u v => exact ⟨⟨(G, (u, v)), hG, he⟩, rfl⟩

private theorem cutSym2_surjective (n : ℕ) : Function.Surjective (cutSym2 (n := n)) := by
  rintro ⟨z, hz⟩
  induction z using Sym2.ind with
  | mk t₁ t₂ =>
    obtain ⟨x, hx⟩ := (arcEquivFiber n).surjective ⟨(t₁, t₂), hz⟩
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    rw [arcEquivFiber_mk] at hx
    have h : cutPair p = (t₁, t₂) := congrArg Subtype.val hx
    exact ⟨p, Subtype.ext (by rw [coe_cutSym2, h])⟩

private theorem forgetArc_eq_forgetArc_iff {n : ℕ} {p q : AR n} :
    forgetArc p = forgetArc q ↔
      s((cutPair p).1, (cutPair p).2) = s((cutPair q).1, (cutPair q).2) := by
  rw [forgetArc, forgetArc, (equivalence_edgeRootedTreeRel n).quot_mk_eq_iff,
    edgeRootedTreeRel_iff, Sym2.eq_iff, ← Prod.ext_iff]
  -- The unordered pairs agree when the pieces agree for the arc of `q` or for its reverse.
  have hrev : (cutPair p).1 = (cutPair q).2 ∧ (cutPair p).2 = (cutPair q).1 ↔
      cutPair p = cutPair (revArc q) := by
    rw [cutPair_revArc, Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
  rw [hrev, cutPair_eq_cutPair_iff, cutPair_eq_cutPair_iff, ← exists_or]
  simp [Prod.ext_iff]

-- Cutting the distinguished edge, on the isomorphism classes of size `n`.
private noncomputable def edgeEquivFiber (n : ℕ) :
    Quot (EdgeRootedTreeRel n) ≃
      {z : rootedTrees.sym2.Carrier // rootedTrees.sym2.size z = n} :=
  (Setoid.quotientKerEquivOfSurjective _ (forgetArc_surjective n)).symm.trans <|
    (Quotient.congrRight fun _ _ ↦ by
      rw [Setoid.ker_def, Setoid.ker_def, forgetArc_eq_forgetArc_iff, Subtype.ext_iff,
        coe_cutSym2, coe_cutSym2]
      -- The sides differ only in writing `Sym2 rootedTrees.Carrier` as `rootedTrees.sym2.Carrier`.
      exact Iff.rfl).trans <|
      Setoid.quotientKerEquivOfSurjective _ (cutSym2_surjective n)

-- Mathlib has no evaluation lemma for `Setoid.quotientKerEquivOfSurjective`: it is defined through
-- `Setoid.quotientKerEquivOfRightInverse`, whose function is `Setoid.kerLift`.
private theorem quotientKerEquivOfSurjective_mk {α β : Type*} (f : α → β)
    (hf : Function.Surjective f) (a : α) :
    Setoid.quotientKerEquivOfSurjective f hf (Quotient.mk (Setoid.ker f) a) = f a :=
  Setoid.kerLift_mk f a

-- Mathlib has no evaluation lemma for `Quotient.congrRight`: it is defined as `Quot.congrRight`,
-- which is `Quot.congr` along the identity, evaluated by `Quot.congr_mk`.
private theorem quotient_congrRight_mk {α : Type*} {r r' : Setoid α}
    (eq : ∀ a₁ a₂, r a₁ a₂ ↔ r' a₁ a₂) (a : α) :
    Quotient.congrRight eq (Quotient.mk r a) = Quotient.mk r' a :=
  Quot.congr_mk (Equiv.refl α) eq a

private theorem edgeEquivFiber_forgetArc {n : ℕ} (p : AR n) :
    edgeEquivFiber n (forgetArc p) = cutSym2 p := by
  have h : (Setoid.quotientKerEquivOfSurjective _ (forgetArc_surjective n)).symm (forgetArc p) =
      Quotient.mk _ p :=
    (Equiv.symm_apply_eq _).2 (quotientKerEquivOfSurjective_mk _ _ p).symm
  rw [edgeEquivFiber, Equiv.trans_apply, Equiv.trans_apply, h, quotient_congrRight_mk,
    quotientKerEquivOfSurjective_mk]

/-- Cutting the distinguished edge identifies **edge-rooted trees with unordered pairs of rooted
trees**: a tree with a distinguished edge between `u` and `v` corresponds to the side of `u`,
rooted at `u`, and the side of `v`, rooted at `v`. -/
noncomputable def edgeRootedTreesEquivSym2 : edgeRootedTrees.Carrier ≃ rootedTrees.sym2.Carrier :=
  (Equiv.sigmaCongrRight edgeEquivFiber).trans (Equiv.sigmaFiberEquiv _)

-- Unfolds `Equiv.trans`, `Equiv.sigmaCongrRight` and `Equiv.sigmaFiberEquiv`, as for
-- `arcRootedTreesEquivProd_apply`.
private theorem edgeRootedTreesEquivSym2_apply (t : edgeRootedTrees.Carrier) :
    edgeRootedTreesEquivSym2 t = (edgeEquivFiber t.1 t.2).val :=
  rfl

/-- The size of an edge-rooted tree is the sum of the sizes of the two rooted trees left by cutting
its distinguished edge. -/
@[simp]
theorem size_edgeRootedTreesEquivSym2 (t : edgeRootedTrees.Carrier) :
    rootedTrees.sym2.size (edgeRootedTreesEquivSym2 t) = edgeRootedTrees.size t :=
  (congrArg _ (edgeRootedTreesEquivSym2_apply t)).trans (edgeEquivFiber t.1 t.2).property

/-- The edge-rooted tree given by a tree on `Fin n` with a distinguished edge corresponds to the two
rooted trees joined by that edge. -/
theorem edgeRootedTreesEquivSym2_mk {n : ℕ}
    (p : {p : SimpleGraph (Fin n) × Sym2 (Fin n) // p.1.IsTree ∧ p.2 ∈ p.1.edgeSet})
    {W₁ W₂ : Type*} [Finite W₁] [Finite W₂] {A : SimpleGraph W₁} {B : SimpleGraph W₂} {a : W₁}
    {b : W₂} (hA : A.IsTree) (hB : B.IsTree)
    (φ : (A ⊕g B) ⊔ edge (Sum.inl a) (Sum.inr b) ≃g p.val.1)
    (h : s(φ (Sum.inl a), φ (Sum.inr b)) = p.val.2) :
    edgeRootedTreesEquivSym2 ⟨n, Quot.mk _ p⟩ =
      s(rootedTrees.mk A a hA, rootedTrees.mk B b hB) := by
  let q : AR n := ⟨(p.val.1, (φ (Sum.inl a), φ (Sum.inr b))), p.property.1,
    (mem_edgeSet _).1 (h ▸ p.property.2)⟩
  have hpq : forgetArc q = Quot.mk _ p := congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl h))
  rw [← hpq]
  refine (edgeRootedTreesEquivSym2_apply ⟨n, forgetArc q⟩).trans ?_
  rw [edgeEquivFiber_forgetArc, coe_cutSym2, cutPair_eq q hA hB φ rfl rfl]

/-! ### Generating functions -/

/-- The arc-rooted trees have ordinary generating function `T²`, over any semiring, with `T` that of
the rooted trees. -/
theorem ogf_arcRootedTrees (R : Type*) [Semiring R] :
    arcRootedTrees.ogf R = rootedTrees.ogf R ^ 2 := by
  rw [ogf_congr arcRootedTreesEquivProd size_arcRootedTreesEquivProd R,
    ogf_prod R finiteSizes_rootedTrees finiteSizes_rootedTrees, sq]

/-- Twice the ordinary generating function of the edge-rooted trees is `T² + T(x²)`, over any
commutative ring, with `T` that of the rooted trees. -/
theorem two_mul_ogf_edgeRootedTrees (R : Type*) [CommRing R] :
    2 * edgeRootedTrees.ogf R =
      rootedTrees.ogf R ^ 2 + (rootedTrees.ogf R).subst (PowerSeries.X ^ 2 : PowerSeries R) := by
  rw [ogf_congr edgeRootedTreesEquivSym2 size_edgeRootedTreesEquivSym2 R]
  exact (two_mul_ogf_sym2 R finiteSizes_rootedTrees).2

/-- **Otter's formula** (Flajolet–Sedgewick, (57), p. 481): the free trees have finite sizes and,
over every commutative ring, their ordinary generating function `t` and that of the rooted trees
`T` satisfy `2 t(x) = 2 T(x) − T(x)² + T(x²)`. -/
theorem two_mul_ogf_freeTrees (R : Type*) [CommRing R] :
    freeTrees.FiniteSizes ∧
      2 * freeTrees.ogf R = 2 * rootedTrees.ogf R - rootedTrees.ogf R ^ 2 +
        (rootedTrees.ogf R).subst (PowerSeries.X ^ 2 : PowerSeries R) := by
  refine ⟨finiteSizes_freeTrees, ?_⟩
  linear_combination (-2) * ogf_rootedTrees_add_ogf_edgeRootedTrees R +
    two_mul_ogf_edgeRootedTrees R - 2 * ogf_arcRootedTrees R

end TauCeti.CombinatorialClass
