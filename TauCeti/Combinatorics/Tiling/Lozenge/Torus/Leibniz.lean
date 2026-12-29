/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import TauCeti.LinearAlgebra.Matrix.Determinant.RestrictedLeibniz
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The Leibniz expansion of the twisted Kasteleyn determinant

For `n₁, n₂ ≥ 1` reduce `ℤ²` modulo `L = n₁ℤ × n₂ℤ` onto the fundamental domain
`Fin n₁ × Fin n₂` (`torusIndex`, an additive homomorphism with kernel `L`). A choice of direction
`f u ∈ Fin 3` at every white face `W(u)` of the fundamental domain gives the `L`-periodic set of
edges `choiceEdges f`, the edges whose white face `W(q)` has direction `f (q mod L)`. Every white
face contains exactly one of its edges. The black face across `W(u)` along direction `k` is
`B(u + δ_k)` with `δ = (−e₂, e₁, 0)`, whose class is the column `torusColumn u k` of the twisted
Kasteleyn matrix; every black face contains exactly one edge of `choiceEdges f` exactly when
`u ↦ torusColumn u (f u)` is a bijection. Hence `choiceEdges f` is a torus tiling iff this map
is bijective (`isTorusTiling_choiceEdges_iff`), and every torus tiling `M` is
`choiceEdges (torusChoice M)` for the directions `torusChoice M` of its edges at the white faces
of the fundamental domain.

Expanding every entry of `K_{ab}` into its edge contributions, each `±w` at the column
`torusColumn u k`, the Leibniz formula `det K_{ab} = Σ_σ sgn σ ∏_u K_{ab}(u, σ u)` becomes a sum
over choices `f` for which `u ↦ torusColumn u (f u)` is a permutation, that is over torus tilings:
`det K_{ab}` is the sum, over the torus tilings `M`, of the sign
`torusTilingSign n₁ n₂ a b M ∈ {±1}` times the product of `w` over the edges of `M` at the white
faces of the fundamental domain (`det_twistedKasteleyn_eq_sum`). For an `L`-periodic weight this
product is the product of `w` over the edges of `M` with initial vertex in the fundamental domain,
the summand of `torusPartitionFunction` (`prod_edge_torusChoice_eq_prod`).

## Main definitions

* `TauCeti.torusColumn u k`: the column of the black face across `W(u)` along direction `k`.
* `TauCeti.choiceEdges f`, `TauCeti.torusChoice M`: the periodic edge set of a choice of
  directions, and the directions of a set of edges at the white faces of the fundamental domain.
* `TauCeti.torusTwist a b u k`: the twist sign of the contribution of direction `k` at `W(u)`.
* `TauCeti.torusTilingSign n₁ n₂ a b M`: the sign of the term of the torus tiling `M` in
  `det K_{ab}`.

## Main statements

* `TauCeti.isTorusTiling_choiceEdges_iff`: `choiceEdges f` is a torus tiling iff
  `u ↦ torusColumn u (f u)` is bijective.
* `TauCeti.IsTorusTiling.choiceEdges_torusChoice`: every torus tiling is `choiceEdges` of its
  directions.
* `TauCeti.torusTilingEquivChoice`, `TauCeti.ncard_setOf_isTorusTiling`: torus tilings correspond
  to the choices `f` making `u ↦ torusColumn u (f u)` bijective, and so are counted by them.
* `TauCeti.sum_torusChoice_eq_sum_choice`: a sum over torus tilings of a function of their
  directions is the sum over these choices.
* `TauCeti.IsTorusTiling.torusChoice_vadd`: translating a torus tiling by `v` shifts its directions
  by the class of `v`.
* `TauCeti.IsTorusTiling.card_filter_torusChoice_eq_zero_eq_mul_heightChange_fst`,
  `TauCeti.IsTorusTiling.card_filter_torusChoice_eq_one_eq_mul_heightChange_snd`: for a torus
  tiling of height change `(h₁, h₂)`, `n₂ h₁` white faces of the fundamental domain carry a
  lozenge of type 1 and `n₁ h₂` one of type 2.
* `TauCeti.twistedKasteleyn_eq_of_sum`: the entries of `K_{ab}` as sums of edge contributions.
* `TauCeti.prod_mul_restrictedLeibnizSum_twistedKasteleyn`: the terms of the torus tilings through
  prescribed lozenges in the Leibniz expansion of `det K_{ab}`, for any weight.
* `TauCeti.det_twistedKasteleyn_eq_sum`: **the Leibniz expansion**, `det K_{ab}` as a signed sum
  over torus tilings of their weights.
* `TauCeti.torusTilingSign_eq_one_or_neg_one`, `TauCeti.IsTorusTiling.abs_torusTilingSign`: the
  signs are `±1`.
* `TauCeti.torusTilingSign_edgesOfDir_two`, `TauCeti.torusTilingSign_edgesOfDir_zero`,
  `TauCeti.torusTilingSign_edgesOfDir_one`: the all-type-3 tiling has sign `+1`, the type-1
  tiling (height change `(n₁, 0)`) sign `(−1)^{(n₂ + 1 + b) n₁}` and the type-2 tiling (height
  change `(0, n₂)`) sign `(−1)^{(n₁ + 1 + a) n₂}`.
* `TauCeti.prod_edge_torusChoice_eq_prod`, `TauCeti.det_twistedKasteleyn_eq_sum_of_periodic`: for
  `L`-periodic weights the weight of a torus tiling is the product over its edges with initial
  vertex in the fundamental domain, the summand of `torusPartitionFunction`.
* `TauCeti.torusPartitionFunction_eq_sum_choice`: for `L`-periodic weights the torus partition
  function is the sum over the choices `f` making `u ↦ torusColumn u (f u)` bijective.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 3.9 and the proof of Theorem 3.10.
* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997), Section 4.1.
-/

public section

open Pointwise Fin.CommRing

namespace TauCeti

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-! ### Choice edge sets -/

/-- The column `u + δ_k` of the black face across `W(u)` along direction `k`. -/
def torusColumn (u : Fin n₁ × Fin n₂) (k : Fin 3) : Fin n₁ × Fin n₂ :=
  u + torusIndex n₁ n₂ (acrossOffset k)

theorem torusColumn_def (u : Fin n₁ × Fin n₂) (k : Fin 3) :
    torusColumn u k = u + torusIndex n₁ n₂ (acrossOffset k) :=
  (rfl)

@[simp] theorem torusColumn_zero (u : Fin n₁ × Fin n₂) : torusColumn u 0 = (u.1, u.2 - 1) := by
  simp [torusColumn_def, torusIndex_def, Prod.ext_iff, sub_eq_add_neg]

@[simp] theorem torusColumn_one (u : Fin n₁ × Fin n₂) : torusColumn u 1 = (u.1 + 1, u.2) := by
  simp [torusColumn_def, torusIndex_def, Prod.ext_iff]

@[simp] theorem torusColumn_two (u : Fin n₁ × Fin n₂) : torusColumn u 2 = u := by
  simp [torusColumn_def, torusIndex_def, Prod.ext_iff]

/-- An edge `e` joins the row of the class of its white face to the column of the class of its black
face, along its direction. -/
@[simp] theorem torusColumn_torusIndex_whiteFace (e : TriEdge) :
    torusColumn (torusIndex n₁ n₂ e.whiteFace.v) e.k = torusIndex n₁ n₂ e.blackFace.v := by
  rw [torusColumn_def, ← map_add]
  congr 1
  obtain ⟨v, k⟩ := e
  fin_cases k <;> simp [Prod.ext_iff, sub_eq_add_neg]

variable (n₁ n₂) in
/-- The `L`-periodic set of edges given by a choice of direction `f u` at every white face `W(u)`
of the fundamental domain: the edges whose white face `W(q)` has direction `f (q mod L)`. -/
def choiceEdges (f : Fin n₁ × Fin n₂ → Fin 3) : Set TriEdge :=
  {e | e.k = f (torusIndex n₁ n₂ e.whiteFace.v)}

theorem mem_choiceEdges {f : Fin n₁ × Fin n₂ → Fin 3} {e : TriEdge} :
    e ∈ choiceEdges n₁ n₂ f ↔ e.k = f (torusIndex n₁ n₂ e.whiteFace.v) :=
  Iff.rfl

/-- An edge of the white face `W(p)` is in `choiceEdges f` iff its direction is
`f (p mod L)`. -/
theorem edge_mk_true_mem_choiceEdges {f : Fin n₁ × Fin n₂ → Fin 3} (p : ℤ × ℤ) (k : Fin 3) :
    (⟨p, true⟩ : TriFace).edge k ∈ choiceEdges n₁ n₂ f ↔ k = f (torusIndex n₁ n₂ p) := by
  rw [mem_choiceEdges]
  fin_cases k <;> simp

/-- An edge of the black face `B(p)` along direction `k` is in `choiceEdges f` iff `k` is the
direction chosen at the white face across it, of class `p − δ_k`. -/
theorem edge_mk_false_mem_choiceEdges {f : Fin n₁ × Fin n₂ → Fin 3} (p : ℤ × ℤ) (k : Fin 3) :
    (⟨p, false⟩ : TriFace).edge k ∈ choiceEdges n₁ n₂ f ↔
      k = f (torusIndex n₁ n₂ p - torusIndex n₁ n₂ (acrossOffset k)) := by
  rw [mem_choiceEdges, ← map_sub]
  fin_cases k <;> simp [sub_eq_add_neg, Prod.mk_zero_zero]

/-- `choiceEdges f` is invariant under `L`. -/
theorem vadd_choiceEdges (f : Fin n₁ × Fin n₂ → Fin 3) (m₁ m₂ : ℤ) :
    (m₁ * n₁, m₂ * n₂) +ᵥ choiceEdges n₁ n₂ f = choiceEdges n₁ n₂ f := by
  ext e
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_choiceEdges, mem_choiceEdges,
    TriEdge.whiteFace_vadd, TriFace.vadd_v, map_add, map_neg, torusIndex_mul_mul,
    neg_zero, zero_add, TriEdge.vadd_k]

/-- For a choice `f`, the black face `B(p)` contains exactly one edge of `choiceEdges f` iff
exactly one white face of the fundamental domain is matched to the class of `p`. -/
private theorem existsUnique_edge_false_iff (f : Fin n₁ × Fin n₂ → Fin 3) (p : ℤ × ℤ) :
    (∃! k : Fin 3, (⟨p, false⟩ : TriFace).edge k ∈ choiceEdges n₁ n₂ f) ↔
      ∃! u, torusColumn u (f u) = torusIndex n₁ n₂ p := by
  simp_rw [edge_mk_false_mem_choiceEdges]
  set P := torusIndex n₁ n₂ p
  constructor
  · rintro ⟨k, hk, hu⟩
    refine ⟨P - torusIndex n₁ n₂ (acrossOffset k), ?_, fun u hu' => ?_⟩
    · dsimp only
      rw [torusColumn_def, ← hk, sub_add_cancel]
    · have hfu : f u = f (P - torusIndex n₁ n₂ (acrossOffset (f u))) := by
        rw [← hu', torusColumn_def, add_sub_cancel_right]
      rw [← hu (f u) hfu, ← hu', torusColumn_def, add_sub_cancel_right]
  · rintro ⟨u, hu, huniq⟩
    refine ⟨f u, ?_, fun k hk => ?_⟩
    · dsimp only
      rw [← hu, torusColumn_def, add_sub_cancel_right]
    · have := huniq (P - torusIndex n₁ n₂ (acrossOffset k)) (by
        dsimp only
        rw [torusColumn_def, ← hk, sub_add_cancel])
      rw [hk, this]

/-- **`choiceEdges f` is a torus tiling iff `u ↦ torusColumn u (f u)` is a bijection.** -/
theorem isTorusTiling_choiceEdges_iff (f : Fin n₁ × Fin n₂ → Fin 3) :
    IsTorusTiling n₁ n₂ (choiceEdges n₁ n₂ f) ↔
      Function.Bijective fun u => torusColumn u (f u) := by
  have hfst : ((n₁ : ℤ), (0 : ℤ)) +ᵥ choiceEdges n₁ n₂ f = choiceEdges n₁ n₂ f := by
    simpa using vadd_choiceEdges f 1 0
  have hsnd : ((0 : ℤ), (n₂ : ℤ)) +ᵥ choiceEdges n₁ n₂ f = choiceEdges n₁ n₂ f := by
    simpa using vadd_choiceEdges f 0 1
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h P
    rw [← torusIndex_torusPoint P, ← existsUnique_edge_false_iff]
    exact (TriFace.existsUnique_mem_edges_iff _ _).1 (h.isTiling.existsUnique (Set.mem_univ _))
  · intro h
    refine isTorusTiling_def.2
      ⟨isTiling_def.2 ⟨fun _ _ _ _ => Set.mem_univ _, fun F _ => ?_⟩, hfst, hsnd⟩
    rw [TriFace.existsUnique_mem_edges_iff]
    obtain ⟨p, c⟩ := F
    cases c
    · exact (existsUnique_edge_false_iff f p).2 (h _)
    · simp_rw [edge_mk_true_mem_choiceEdges]
      exact existsUnique_eq

open Classical in
variable (n₁ n₂) in
/-- The directions of a set of edges `M` at the white faces of the fundamental domain: the first
`k` with the edge of `W(u)` of direction `k` in `M` (`2` if there is none). -/
noncomputable def torusChoice (M : Set TriEdge) (u : Fin n₁ × Fin n₂) : Fin 3 :=
  if (⟨torusPoint u, true⟩ : TriFace).edge 0 ∈ M then 0
  else if (⟨torusPoint u, true⟩ : TriFace).edge 1 ∈ M then 1 else 2

omit [NeZero n₁] [NeZero n₂] in
/-- If the edge of `W(u)` of direction `j` is the only edge of `W(u)` in `M`, then `torusChoice`
picks `j`. -/
theorem torusChoice_eq_of_unique {M : Set TriEdge} {u : Fin n₁ × Fin n₂} {j : Fin 3}
    (hj : (⟨torusPoint u, true⟩ : TriFace).edge j ∈ M)
    (hu : ∀ k, (⟨torusPoint u, true⟩ : TriFace).edge k ∈ M → k = j) :
    torusChoice n₁ n₂ M u = j := by
  classical
  rw [torusChoice]
  split_ifs with h0 h1
  · exact hu 0 h0
  · exact hu 1 h1
  · have hj0 : j ≠ 0 := fun e => h0 (e ▸ hj)
    have hj1 : j ≠ 1 := fun e => h1 (e ▸ hj)
    revert hj0 hj1
    fin_cases j <;> simp

omit [NeZero n₁] [NeZero n₂] in
/-- For a plane tiling, `torusChoice` picks the edge of `W(u)` in `M`. -/
theorem IsTiling.edge_mem_iff_eq_torusChoice {M : Set TriEdge} (h : IsTiling Set.univ M)
    (u : Fin n₁ × Fin n₂) {k : Fin 3} :
    (⟨torusPoint u, true⟩ : TriFace).edge k ∈ M ↔ k = torusChoice n₁ n₂ M u := by
  obtain ⟨j, hj, hu⟩ := (TriFace.existsUnique_mem_edges_iff _ M).1
    (h.existsUnique (Set.mem_univ (⟨torusPoint u, true⟩ : TriFace)))
  rw [torusChoice_eq_of_unique hj hu]
  exact ⟨fun hk => hu k hk, fun hk => hk ▸ hj⟩

omit [NeZero n₁] [NeZero n₂] in
/-- A plane tiling picks direction `0` at `W(u)` iff it contains the edge of direction `e₁` from
the representative of `u`. -/
theorem IsTiling.torusChoice_eq_zero_iff {M : Set TriEdge} (h : IsTiling Set.univ M)
    (u : Fin n₁ × Fin n₂) : torusChoice n₁ n₂ M u = 0 ↔ (⟨torusPoint u, 0⟩ : TriEdge) ∈ M := by
  rw [eq_comm, ← h.edge_mem_iff_eq_torusChoice u]
  simp

omit [NeZero n₁] [NeZero n₂] in
/-- A plane tiling picks direction `1` at `W(u)` iff it contains the edge of direction `e₂` from
the representative of `u` shifted by `e₁`. -/
theorem IsTiling.torusChoice_eq_one_iff {M : Set TriEdge} (h : IsTiling Set.univ M)
    (u : Fin n₁ × Fin n₂) :
    torusChoice n₁ n₂ M u = 1 ↔ (⟨torusPoint u + (1, 0), 1⟩ : TriEdge) ∈ M := by
  rw [eq_comm, ← h.edge_mem_iff_eq_torusChoice u]
  simp

omit [NeZero n₁] [NeZero n₂] in
/-- The points of the fundamental domain with a property `P` are counted over
`[0, n₁) × [0, n₂)` in `ℕ²`. -/
private theorem card_filter_torusPoint (P : ℤ × ℤ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin n₁ × Fin n₂ => P (torusPoint u)).card =
      ((Finset.range n₁ ×ˢ Finset.range n₂).filter
        fun p : ℕ × ℕ => P ((p.1 : ℤ), (p.2 : ℤ))).card := by
  refine Finset.card_bij (fun u _ => ((u.1 : ℕ), (u.2 : ℕ))) (fun u hu => ?_)
    (fun u _ u' _ h => ?_) fun p hp => ?_
  · simpa [torusPoint_def] using hu
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), by simpa [torusPoint_def] using hp.2, rfl⟩

omit [NeZero n₁] [NeZero n₂] in
/-- **Type-1 lozenges of a torus tiling**: `n₂ h₁` white faces of the fundamental domain pick
direction `0`. -/
theorem IsTorusTiling.card_filter_torusChoice_eq_zero_eq_mul_heightChange_fst {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    (Finset.univ.filter fun u => torusChoice n₁ n₂ M u = 0).card =
      n₂ * (heightChange n₁ n₂ M).1 := by
  classical
  simp_rw [h.isTiling.torusChoice_eq_zero_iff]
  rw [card_filter_torusPoint fun v => (⟨v, 0⟩ : TriEdge) ∈ M]
  simpa only [zero_add] using h.card_filter_type_one 0 0

omit [NeZero n₁] [NeZero n₂] in
/-- **Type-2 lozenges of a torus tiling**: `n₁ h₂` white faces of the fundamental domain pick
direction `1`. -/
theorem IsTorusTiling.card_filter_torusChoice_eq_one_eq_mul_heightChange_snd {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    (Finset.univ.filter fun u => torusChoice n₁ n₂ M u = 1).card =
      n₁ * (heightChange n₁ n₂ M).2 := by
  classical
  simp_rw [h.isTiling.torusChoice_eq_one_iff]
  rw [card_filter_torusPoint fun v => (⟨v + (1, 0), 1⟩ : TriEdge) ∈ M]
  simpa only [zero_add, add_comm (1 : ℤ), Prod.mk_add_mk, add_zero] using
    h.card_filter_type_two 1 0

@[simp] theorem torusChoice_choiceEdges (f : Fin n₁ × Fin n₂ → Fin 3) :
    torusChoice n₁ n₂ (choiceEdges n₁ n₂ f) = f := by
  funext u
  refine torusChoice_eq_of_unique ((edge_mk_true_mem_choiceEdges _ _).2 (by simp)) fun k hk => ?_
  simpa using (edge_mk_true_mem_choiceEdges _ k).1 hk

/-- **Every torus tiling is the choice edge set of its directions.** -/
theorem IsTorusTiling.choiceEdges_torusChoice {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M) :
    choiceEdges n₁ n₂ (torusChoice n₁ n₂ M) = M := by
  ext e
  have he : (⟨e.whiteFace.v, true⟩ : TriFace).edge e.k = e := by
    rw [← TriFace.mem_edges_iff_edge_eq, TriFace.mem_edges_iff]
    exact Or.inl (TriFace.ext rfl (TriEdge.whiteFace_isWhite e).symm)
  rw [mem_choiceEdges, ← h.isTiling.edge_mem_iff_eq_torusChoice]
  conv_rhs => rw [← he]
  simp only [TriFace.edge_mk_true]
  split_ifs
  · exact h.mem_iff_of_torusIndex_eq (by simp) _
  · exact h.mem_iff_of_torusIndex_eq (by simp) _

/-- An edge lies in a torus tiling `M` iff its direction is the one `M` picks at the class of its
white face. -/
theorem IsTorusTiling.mem_iff_k_eq_torusChoice {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M)
    {e : TriEdge} : e ∈ M ↔ e.k = torusChoice n₁ n₂ M (torusIndex n₁ n₂ e.whiteFace.v) := by
  conv_lhs => rw [← h.choiceEdges_torusChoice]
  exact mem_choiceEdges

/-- The direction choice of a torus tiling makes `u ↦ torusColumn u (torusChoice M u)`
bijective. -/
theorem IsTorusTiling.bijective_torusColumn_torusChoice {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    Function.Bijective fun u => torusColumn u (torusChoice n₁ n₂ M u) := by
  rw [← isTorusTiling_choiceEdges_iff, h.choiceEdges_torusChoice]
  exact h

/-- **Translating a torus tiling shifts its directions.** The direction picked by `v +ᵥ M` at the
white face of `u` is the one picked by `M` at `u − [v]`. -/
theorem IsTorusTiling.torusChoice_vadd {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M) (v : ℤ × ℤ)
    (u : Fin n₁ × Fin n₂) :
    torusChoice n₁ n₂ (v +ᵥ M) u = torusChoice n₁ n₂ M (u - torusIndex n₁ n₂ v) := by
  have key : ∀ k, (⟨torusPoint u, true⟩ : TriFace).edge k ∈ v +ᵥ M ↔
      (⟨torusPoint (u - torusIndex n₁ n₂ v), true⟩ : TriFace).edge k ∈ M := fun k => by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, TriFace.edge_mk_true, TriFace.edge_mk_true,
      TriEdge.vadd_mk]
    refine h.mem_iff_of_torusIndex_eq ?_ k
    split_ifs <;> simp [map_add, map_neg, torusIndex_torusPoint, sub_eq_neg_add, add_assoc]
  refine torusChoice_eq_of_unique ((key _).2 ((h.isTiling.edge_mem_iff_eq_torusChoice _).2 rfl))
    fun k hk => (h.isTiling.edge_mem_iff_eq_torusChoice _).1 ((key k).1 hk)

variable (n₁ n₂) in
/-- **Torus tilings are their direction choices.** `M ↦ torusChoice M` is a bijection from the
`n₁ × n₂` torus tilings onto the choices `f` of a direction at every white face of the fundamental
domain for which `u ↦ torusColumn u (f u)` is bijective, with inverse `choiceEdges`. -/
noncomputable def torusTilingEquivChoice :
    {M : Set TriEdge // IsTorusTiling n₁ n₂ M} ≃
      {f : Fin n₁ × Fin n₂ → Fin 3 // Function.Bijective fun u => torusColumn u (f u)} where
  toFun M := ⟨torusChoice n₁ n₂ M, M.property.bijective_torusColumn_torusChoice⟩
  invFun f := ⟨choiceEdges n₁ n₂ f, (isTorusTiling_choiceEdges_iff f.val).2 f.property⟩
  left_inv M := Subtype.ext M.property.choiceEdges_torusChoice
  right_inv f := Subtype.ext (torusChoice_choiceEdges f.val)

@[simp] theorem coe_torusTilingEquivChoice_apply (M : {M : Set TriEdge // IsTorusTiling n₁ n₂ M}) :
    (torusTilingEquivChoice n₁ n₂ M : Fin n₁ × Fin n₂ → Fin 3) = torusChoice n₁ n₂ M :=
  (rfl)

@[simp] theorem coe_torusTilingEquivChoice_symm_apply
    (f : {f : Fin n₁ × Fin n₂ → Fin 3 // Function.Bijective fun u => torusColumn u (f u)}) :
    ((torusTilingEquivChoice n₁ n₂).symm f : Set TriEdge) = choiceEdges n₁ n₂ f :=
  (rfl)

variable (n₁ n₂) in
/-- **The number of torus tilings** is the number of direction choices `f` at the white faces of
the fundamental domain for which `u ↦ torusColumn u (f u)` is bijective. -/
theorem ncard_setOf_isTorusTiling :
    {M : Set TriEdge | IsTorusTiling n₁ n₂ M}.ncard =
      Nat.card
        {f : Fin n₁ × Fin n₂ → Fin 3 // Function.Bijective fun u => torusColumn u (f u)} := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (torusTilingEquivChoice n₁ n₂)

/-- **Reindexing sums over torus tilings by direction choices.** The sum over the torus tilings `M`
of `g (torusChoice M)` is the sum of `g f` over the choices `f` for which
`u ↦ torusColumn u (f u)` is bijective. -/
theorem sum_torusChoice_eq_sum_choice {A : Type*} [AddCommMonoid A]
    [DecidablePred fun f : Fin n₁ × Fin n₂ → Fin 3 =>
      Function.Bijective fun u => torusColumn u (f u)]
    (g : (Fin n₁ × Fin n₂ → Fin 3) → A) :
    ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        g (torusChoice n₁ n₂ M) =
      ∑ f : Fin n₁ × Fin n₂ → Fin 3 with Function.Bijective fun u => torusColumn u (f u), g f := by
  let _ : Fintype {M : Set TriEdge // IsTorusTiling n₁ n₂ M} :=
    .ofEquiv _ (torusTilingEquivChoice n₁ n₂).symm
  rw [Finset.sum_subtype _ (p := IsTorusTiling n₁ n₂) (fun M => Set.Finite.mem_toFinset _)]
  refine (Fintype.sum_equiv (torusTilingEquivChoice n₁ n₂) _ (fun f => g f) fun M => ?_).trans
    (Finset.sum_subtype _ (fun f => Finset.mem_filter_univ f) g).symm
  rw [coe_torusTilingEquivChoice_apply]

/-! ### The Leibniz expansion -/

/-- The twist sign of the contribution of direction `k` at `W(u)` to `K_{ab}`: `(−1)^b` for the
type-1 lozenge of `W(u)` when `u` is in the first row (it crosses the horizontal seam), `(−1)^a`
for the type-2 lozenge when `u` is in the last column (it crosses the vertical seam), and `1`
otherwise. -/
def torusTwist (a b : Fin 2) (u : Fin n₁ × Fin n₂) (k : Fin 3) : ℝ :=
  if k = 0 then (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1)
  else if k = 1 then (if (u.1 : ℕ) + 1 = n₁ then (-1) ^ (a : ℕ) else 1) else 1

omit [NeZero n₁] [NeZero n₂] in
theorem torusTwist_def (a b : Fin 2) (u : Fin n₁ × Fin n₂) (k : Fin 3) :
    torusTwist a b u k = if k = 0 then (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1)
      else if k = 1 then (if (u.1 : ℕ) + 1 = n₁ then (-1) ^ (a : ℕ) else 1) else 1 :=
  (rfl)

omit [NeZero n₁] [NeZero n₂] in
/-- The twist signs are `±1`. -/
theorem torusTwist_eq_one_or_neg_one (a b : Fin 2) (u : Fin n₁ × Fin n₂) (k : Fin 3) :
    torusTwist a b u k = 1 ∨ torusTwist a b u k = -1 := by
  rw [torusTwist_def]
  split_ifs <;> simp [neg_one_pow_eq_or]

omit [NeZero n₁] [NeZero n₂] in
/-- The twist sign is `1` for the lozenges that cross no seam: the type-1 lozenge of `W(u)` crosses
one only for `u` in the first row, the type-2 lozenge only for `u` in the last column, and the
type-3 lozenge never. -/
theorem torusTwist_eq_one (a b : Fin 2) {u : Fin n₁ × Fin n₂} {k : Fin 3}
    (h₂ : k = 0 → (u.2 : ℕ) ≠ 0) (h₁ : k = 1 → (u.1 : ℕ) + 1 ≠ n₁) : torusTwist a b u k = 1 := by
  rw [torusTwist_def]
  split_ifs <;> simp_all

/-- **The entries of `K_{ab}` as sums of edge contributions**: the entry at `(W(u), B(c))` is the
sum, over the directions `k` with `torusColumn u k = c`, of the signed weight
`torusTwist a b u k * w(e)` of the edge `e` of `W(u)` of direction `k`. -/
theorem twistedKasteleyn_apply_eq_sum (w : TriEdge → ℝ) (a b : Fin 2) (u c : Fin n₁ × Fin n₂) :
    twistedKasteleyn n₁ n₂ w a b u c = ∑ k : Fin 3,
      if c = torusColumn u k then
        torusTwist a b u k * w ((⟨torusPoint u, true⟩ : TriFace).edge k) else 0 := by
  rw [twistedKasteleyn_apply, Fin.sum_univ_three]
  simp only [torusColumn_zero, torusColumn_one, torusColumn_two, torusTwist_def,
    TriFace.edge_mk_true]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, one_mul]
  ring

/-- `K_{ab}` as the matrix of the sums of the edge contributions `torusTwist a b u k * w(e)`, the
form to which `Matrix.det_of_sum_ite_eq_sum` applies. -/
theorem twistedKasteleyn_eq_of_sum (w : TriEdge → ℝ) (a b : Fin 2) :
    twistedKasteleyn n₁ n₂ w a b = Matrix.of fun u c => ∑ k : Fin 3,
      if c = torusColumn u k then
        torusTwist a b u k * w ((⟨torusPoint u, true⟩ : TriFace).edge k) else 0 :=
  Matrix.ext fun u c => twistedKasteleyn_apply_eq_sum w a b u c

variable (n₁ n₂) in
/-- The sign of the term of `M` in `det K_{ab}`: the sign of the permutation
`u ↦ torusColumn u (torusChoice M u)` times the twist signs of the edges of `M` at the white faces
of the fundamental domain (and `0` if that map is not a bijection, which happens only when `M`
is not a torus tiling). -/
noncomputable def torusTilingSign (a b : Fin 2) (M : Set TriEdge) : ℝ :=
  if h : Function.Bijective (fun u => torusColumn u (torusChoice n₁ n₂ M u)) then
    ((Equiv.Perm.sign (Equiv.ofBijective _ h) : ℤ) : ℝ) *
      ∏ u, torusTwist a b u (torusChoice n₁ n₂ M u)
  else 0

/-- When `u ↦ torusColumn u (torusChoice M u)` is a bijection, for instance when `M` is a torus
tiling (`IsTorusTiling.bijective_torusColumn_torusChoice`), `torusTilingSign` is the sign of this
permutation times the product of the twist signs. -/
theorem torusTilingSign_of_bijective (a b : Fin 2) {M : Set TriEdge}
    (h : Function.Bijective fun u => torusColumn u (torusChoice n₁ n₂ M u)) :
    torusTilingSign n₁ n₂ a b M = ((Equiv.Perm.sign (Equiv.ofBijective _ h) : ℤ) : ℝ) *
      ∏ u, torusTwist a b u (torusChoice n₁ n₂ M u) :=
  dite_eq_left h

/-- **The sign of a torus tiling is `±1`.** -/
theorem torusTilingSign_eq_one_or_neg_one (a b : Fin 2) {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    torusTilingSign n₁ n₂ a b M = 1 ∨ torusTilingSign n₁ n₂ a b M = -1 := by
  rw [torusTilingSign_of_bijective a b h.bijective_torusColumn_torusChoice]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective _
    h.bijective_torusColumn_torusChoice)) with hs | hs <;>
    rcases Finset.prod_eq_one_or_neg_one Finset.univ
      fun u _ => torusTwist_eq_one_or_neg_one a b u (torusChoice n₁ n₂ M u) with hq | hq <;>
    simp [hs, hq]

@[simp] theorem IsTorusTiling.abs_torusTilingSign {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M)
    (a b : Fin 2) : |torusTilingSign n₁ n₂ a b M| = 1 := by
  rcases torusTilingSign_eq_one_or_neg_one a b h with hs | hs <;> simp [hs]

omit [NeZero n₁] [NeZero n₂] in
/-- The tiling `M_{k+1}` by lozenges of a single type picks direction `k` at every white face. -/
@[simp] theorem torusChoice_edgesOfDir (k : Fin 3) (u : Fin n₁ × Fin n₂) :
    torusChoice n₁ n₂ (edgesOfDir k) u = k :=
  (((isTiling_edgesOfDir k).edge_mem_iff_eq_torusChoice u).1 (by simp)).symm

/-- **The all-type-3 tiling has sign `+1`** in every `det K_{ab}`: its permutation
`u ↦ torusColumn u 2` is the identity and its lozenges cross no seam. -/
theorem torusTilingSign_edgesOfDir_two (a b : Fin 2) :
    torusTilingSign n₁ n₂ a b (edgesOfDir 2) = 1 := by
  have h : Function.Bijective fun u : Fin n₁ × Fin n₂ =>
      torusColumn u (torusChoice n₁ n₂ (edgesOfDir 2) u) := by
    simp
  have hid : Equiv.ofBijective _ h = Equiv.refl _ := Equiv.ext fun u => by simp
  rw [torusTilingSign_of_bijective a b h, hid]
  simp [torusTwist_def]

/-- The sign arithmetic shared by the single-type tilings `M₁` and `M₂`: `n` cycles of length
`m + 1`, each of sign `(−1)^m`, together with `n` twist signs `(−1)^c`, give
`(−1)^{(m + 2 + c) n}`. -/
private theorem neg_one_pow_pow_mul_neg_one_pow_pow (m c n : ℕ) :
    ((-1 : ℝ) ^ m) ^ n * ((-1) ^ c) ^ n = (-1) ^ ((m + 1 + 1 + c) * n) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, show (m + 1 + 1 + c) * n = m * n + c * n + 2 * n by ring,
    pow_add _ (m * n + c * n), (even_two_mul n).neg_one_pow, mul_one]

/-- **The sign of the type-1 tiling** `M₁`, of height change `(n₁, 0)`, is
`(−1)^{(n₂ + 1 + b) n₁}`: its permutation `u ↦ (u₁, u₂ − 1)` is a product of `n₁` cycles of
length `n₂`, and its `n₁` lozenges on the first row cross the horizontal seam. -/
theorem torusTilingSign_edgesOfDir_zero (a b : Fin 2) :
    torusTilingSign n₁ n₂ a b (edgesOfDir 0) = (-1) ^ ((n₂ + 1 + (b : ℕ)) * n₁) := by
  have h : Function.Bijective fun u : Fin n₁ × Fin n₂ =>
      torusColumn u (torusChoice n₁ n₂ (edgesOfDir 0) u) := by
    have := (Equiv.prodCongrRight fun _ : Fin n₁ => (finRotate n₂).symm).bijective
    convert this using 2 with u
    simp [finRotate_symm_apply, Prod.ext_iff]
  have hσ : Equiv.ofBijective _ h = Equiv.prodCongrRight fun _ => (finRotate n₂).symm :=
    Equiv.ext fun u => by simp [finRotate_symm_apply, Prod.ext_iff]
  have htw : ∏ u : Fin n₁ × Fin n₂, torusTwist a b u (torusChoice n₁ n₂ (edgesOfDir 0) u) =
      ((-1) ^ (b : ℕ)) ^ n₁ := by
    simp only [torusChoice_edgesOfDir, torusTwist_def, ite_true, Fintype.prod_prod_type]
    simp [Fin.val_eq_zero_iff]
  rw [torusTilingSign_of_bijective a b h, hσ, htw, Equiv.Perm.sign_prodCongrRight]
  simp only [Equiv.Perm.sign_symm, sign_finRotate, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n₂ = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n₂)
  push_cast
  exact neg_one_pow_pow_mul_neg_one_pow_pow m b n₁

/-- **The sign of the type-2 tiling** `M₂`, of height change `(0, n₂)`, is
`(−1)^{(n₁ + 1 + a) n₂}`: its permutation `u ↦ (u₁ + 1, u₂)` is a product of `n₂` cycles of
length `n₁`, and its `n₂` lozenges on the last column cross the vertical seam. -/
theorem torusTilingSign_edgesOfDir_one (a b : Fin 2) :
    torusTilingSign n₁ n₂ a b (edgesOfDir 1) = (-1) ^ ((n₁ + 1 + (a : ℕ)) * n₂) := by
  have h : Function.Bijective fun u : Fin n₁ × Fin n₂ =>
      torusColumn u (torusChoice n₁ n₂ (edgesOfDir 1) u) := by
    have := (Equiv.prodCongrLeft fun _ : Fin n₂ => finRotate n₁).bijective
    convert this using 2 with u
    simp [finRotate_apply, Prod.ext_iff]
  have hσ : Equiv.ofBijective _ h = Equiv.prodCongrLeft fun _ => finRotate n₁ :=
    Equiv.ext fun u => by simp [finRotate_apply, Prod.ext_iff]
  have htw : ∏ u : Fin n₁ × Fin n₂, torusTwist a b u (torusChoice n₁ n₂ (edgesOfDir 1) u) =
      ((-1) ^ (a : ℕ)) ^ n₂ := by
    obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n₁)
    simp [torusTwist_def, Fintype.prod_prod_type, Finset.prod_comm (γ := Fin (k + 1)),
      Fin.prod_univ_castSucc, (Fin.is_lt _).ne]
  rw [torusTilingSign_of_bijective a b h, hσ, htw, Equiv.Perm.sign_prodCongrLeft]
  simp only [sign_finRotate, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n₁ = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n₁)
  push_cast
  exact neg_one_pow_pow_mul_neg_one_pow_pow m a n₂

/-- **The tilings through prescribed lozenges in the Leibniz expansion of `det K_{ab}`.** Prescribe
pairwise distinct directions `k i` at the white faces of classes `u i`. The terms of the torus
tilings `M` picking these directions add up to the product of the signed weights of the prescribed
lozenges times the restricted Leibniz sum of `K_{ab}` at the rows `u i` and the columns
`torusColumn (u i) (k i)`. The weight need not be periodic; the edges at the white faces of the
fundamental domain are used. -/
theorem prod_mul_restrictedLeibnizSum_twistedKasteleyn {ι : Type*} [Fintype ι]
    (w : TriEdge → ℝ) (a b : Fin 2) (u : ι → Fin n₁ × Fin n₂) (k : ι → Fin 3)
    (huk : Function.Injective fun i => (u i, k i)) :
    (∏ i, torusTwist a b (u i) (k i) *
        w ((⟨torusPoint (u i), true⟩ : TriFace).edge (k i))) *
        (twistedKasteleyn n₁ n₂ w a b).restrictedLeibnizSum u
          (fun i => torusColumn (u i) (k i)) =
      ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset with
          ∀ i, torusChoice n₁ n₂ M (u i) = k i,
        torusTilingSign n₁ n₂ a b M *
          ∏ x, w ((⟨torusPoint x, true⟩ : TriFace).edge (torusChoice n₁ n₂ M x)) := by
  classical
  rw [twistedKasteleyn_eq_of_sum, Matrix.prod_mul_restrictedLeibnizSum_of_sum_ite torusColumn
    (fun u k => torusTwist a b u k * w ((⟨torusPoint u, true⟩ : TriFace).edge k)) u k huk,
    Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun f =>
      Function.Bijective (fun u => torusColumn u (f u))) (fun f _ hf => by
        by_contra h
        exact hf (by rw [dite_eq_right h, ite_self])), ← sum_torusChoice_eq_sum_choice,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hb := ((Set.Finite.mem_toFinset _).1 hM).bijective_torusColumn_torusChoice
  rw [dite_eq_left hb, torusTilingSign_of_bijective a b hb, mul_assoc, Finset.prod_mul_distrib]

/-- **The Leibniz expansion of the twisted Kasteleyn determinant.** Expanding every entry of
`K_{ab}` into its edge contributions, `det K_{ab}` is the sum, over the torus tilings `M`, of the
sign `torusTilingSign n₁ n₂ a b M = ±1` times the product of `w` over the edges of `M` at the white
faces of the fundamental domain. -/
theorem det_twistedKasteleyn_eq_sum (w : TriEdge → ℝ) (a b : Fin 2) :
    (twistedKasteleyn n₁ n₂ w a b).det =
      ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        torusTilingSign n₁ n₂ a b M *
          ∏ u, w ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)) := by
  simpa using prod_mul_restrictedLeibnizSum_twistedKasteleyn w a b (Empty.elim : Empty → _)
    Empty.elim (Function.injective_of_subsingleton _)

/-! ### Periodic weights -/

/-- **Periodic weights and classes of edges.** An `L`-periodic weight takes the same value at an
edge `e` and at the edge of the same direction of the white face of the fundamental domain in the
class of the white face of `e`. -/
theorem apply_edge_torusPoint_torusIndex_whiteFace {α : Type*} {w : TriEdge → α}
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (e : TriEdge) :
    w ((⟨torusPoint (torusIndex n₁ n₂ e.whiteFace.v), true⟩ : TriFace).edge e.k) = w e := by
  obtain ⟨m₁, m₂, hm⟩ := torusIndex_eq_torusIndex_iff.1
    (torusIndex_torusPoint (torusIndex n₁ n₂ e.whiteFace.v))
  have hface : (⟨torusPoint (torusIndex n₁ n₂ e.whiteFace.v), true⟩ : TriFace) =
      (m₁ * n₁, m₂ * n₂) +ᵥ e.whiteFace :=
    TriFace.ext hm (e.whiteFace_isWhite).symm
  rw [hface, TriFace.edge_vadd, hw, TriFace.mem_edges_iff_edge_eq.1 e.mem_whiteFace_edges]

/-- The representative in the fundamental domain of an edge: same direction, initial vertex
reduced modulo `L`. -/
private def torusRep (e : TriEdge) : TriEdge :=
  ⟨torusPoint (torusIndex n₁ n₂ e.v), e.k⟩

open Classical in
/-- **The weight of a torus tiling for a periodic weight.** For an `L`-periodic `w`, the product
of `w` over the edges of a torus tiling `M` at the white faces of the fundamental domain is the
product of `w` over the edges of `M` with initial vertex in the fundamental domain, the summand of
`torusPartitionFunction`. -/
theorem prod_edge_torusChoice_eq_prod {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M)
    {w : TriEdge → ℝ} (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) :
    ∏ u, w ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)) =
      ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e := by
  classical
  have hrep : ∀ e : TriEdge, torusIndex n₁ n₂ (torusRep (n₁ := n₁) (n₂ := n₂) e).v =
      torusIndex n₁ n₂ e.v := fun e => torusIndex_torusPoint _
  refine Finset.prod_nbij' (fun u => torusRep (n₁ := n₁) (n₂ := n₂)
      ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)))
    (fun e => torusIndex n₁ n₂ e.whiteFace.v) (fun u _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun u _ => ?_) (fun e he => ?_) (fun u _ => ?_)
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨torusPoint_mem_torusDomain _, ?_⟩
    rw [torusRep, h.mem_iff_of_torusIndex_eq (torusIndex_torusPoint _)]
    exact (h.isTiling.edge_mem_iff_eq_torusChoice u).2 rfl
  · simp only [torusRep, TriFace.edge_mk_true, TriEdge.whiteFace_mk]
    split_ifs <;> simp
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at he
    have hk : e.k = torusChoice n₁ n₂ M (torusIndex n₁ n₂ e.whiteFace.v) :=
      mem_choiceEdges.1 (h.choiceEdges_torusChoice.symm ▸ he.2)
    rw [← hk]
    obtain ⟨⟨x, y⟩, k⟩ := e
    simp only [torusRep, TriFace.edge_mk_true, TriEdge.whiteFace_mk]
    split_ifs with h₁
    · subst h₁
      simp only [sub_add_cancel, map_sub, map_add, torusIndex_torusPoint]
      rw [torusPoint_torusIndex_of_mem he.1]
    · simp only [torusIndex_torusPoint]
      rw [torusPoint_torusIndex_of_mem he.1]
  · obtain ⟨m₁, m₂, hm⟩ := torusIndex_eq_torusIndex_iff.1 (hrep
      ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)))
    have : torusRep (n₁ := n₁) (n₂ := n₂)
        ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)) =
        (m₁ * n₁, m₂ * n₂) +ᵥ (⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u) :=
      TriEdge.ext hm rfl
    rw [this, hw]

open Classical in
/-- **The Leibniz expansion for periodic weights.** For an `L`-periodic weight `w`, `det K_{ab}`
is the sum, over the torus tilings `M`, of `torusTilingSign n₁ n₂ a b M = ±1` times the product of
`w` over the edges of `M` with initial vertex in the fundamental domain. -/
theorem det_twistedKasteleyn_eq_sum_of_periodic {w : TriEdge → ℝ}
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (a b : Fin 2) :
    (twistedKasteleyn n₁ n₂ w a b).det =
      ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        torusTilingSign n₁ n₂ a b M *
          ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e := by
  classical
  rw [det_twistedKasteleyn_eq_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [prod_edge_torusChoice_eq_prod ((Set.Finite.mem_toFinset _).1 hM) hw]

/-- **The partition function as a sum over direction choices.** For an `L`-periodic weight, the
torus partition function is the sum, over the choices `f` of a direction at every white face of the
fundamental domain for which `u ↦ torusColumn u (f u)` is bijective, of the product of the weights
of the chosen edges. -/
theorem torusPartitionFunction_eq_sum_choice {w : TriEdge → ℝ}
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e)
    [DecidablePred fun f : Fin n₁ × Fin n₂ → Fin 3 =>
      Function.Bijective fun u => torusColumn u (f u)] :
    torusPartitionFunction n₁ n₂ w =
      ∑ f : Fin n₁ × Fin n₂ → Fin 3 with Function.Bijective fun u => torusColumn u (f u),
        ∏ u, w ((⟨torusPoint u, true⟩ : TriFace).edge (f u)) := by
  rw [torusPartitionFunction_eq_sum (NeZero.pos n₁) (NeZero.pos n₂),
    ← sum_torusChoice_eq_sum_choice]
  exact Finset.sum_congr rfl fun M hM =>
    (prod_edge_torusChoice_eq_prod ((Set.Finite.mem_toFinset _).1 hM) hw).symm

end TauCeti
