/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Lattice.ValuationRing

/-!
# The neighbour of a lattice class towards an end

Let `O` be a discrete valuation ring with fraction field `K` and `V` a plane over `K`. Every line
`K e` of `V` defines an end of the tree of homothety classes of full lattices in `V`; if `K` is
complete, every end arises from exactly one line. From each vertex there is exactly one edge that
points towards a given end: the neighbour of the class of a lattice `L` towards the end of `K e` is
the class of `(L ∩ K e) + 𝔪 L`. This file describes that neighbour as the one whose representative
between `𝔪 L` and `L` contains a multiple of `e` which is not in `𝔪 L`, and shows that every edge
points towards the end in exactly one of its two directions.

## Main definitions

* `TauCeti.LatticeClass.IsToward`: the edge from one class to another points towards the end of a
  vector.

## Main results

* `TauCeti.LatticeClass.isToward_mk_mk_iff`: the relation in terms of representatives.
* `TauCeti.LatticeClass.existsUnique_isToward`: each vertex of the tree has exactly one neighbour
  towards a given end.
* `TauCeti.LatticeClass.graph_adj_iff_isToward_or_isToward` and
  `TauCeti.LatticeClass.IsToward.not_isToward`: every edge points towards the end in exactly one
  direction.
* `TauCeti.LatticeClass.isToward_linearEquiv_smul_iff`: automorphisms with eigenvector `e` preserve
  the relation.

## References

* J.-P. Serre, *Trees*, Chapter II, §1.1, Exercise 1 and §1.3.
-/

public section

open Module Submodule
open IsLocalRing (maximalIdeal)
open scoped Pointwise

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [AddCommGroup V] [Module O V]
  [Module K V] [IsScalarTower O K V] [IsFractionRing O K] [IsDomain O]
  [IsDiscreteValuationRing O]

/-- The edge from the lattice class `x` to the lattice class `y` **points towards the end of `e`**:
there are representatives `𝔪 L ⊊ M ⊊ L` such that `M` contains a multiple of `e` outside `𝔪 L`. -/
def IsToward (e : V) (x y : LatticeClass O K V) : Prop :=
  ∃ L M : fullLattices O K V, mk L = x ∧ mk M = y ∧
    maximalIdeal O • (L : Submodule O V) < M ∧ (M : Submodule O V) < L ∧
      ∃ a : K, a • e ∈ (M : Submodule O V) ∧ a • e ∉ maximalIdeal O • (L : Submodule O V)

omit [IsFractionRing O K] in
theorem isToward_iff {e : V} {x y : LatticeClass O K V} :
    IsToward e x y ↔ ∃ L M : fullLattices O K V, mk L = x ∧ mk M = y ∧
      maximalIdeal O • (L : Submodule O V) < M ∧ (M : Submodule O V) < L ∧
        ∃ a : K, a • e ∈ (M : Submodule O V) ∧ a • e ∉ maximalIdeal O • (L : Submodule O V) :=
  .rfl

variable {e : V} {x y : LatticeClass O K V}

/-- An edge pointing towards an end is an edge. -/
theorem IsToward.adj (h : IsToward e x y) : (graph O K V).Adj x y := by
  obtain ⟨L, M, rfl, rfl, h₁, h₂, -⟩ := h
  exact graph_adj_mk_of_lt h₁ h₂

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
private theorem mul_smul_mem_units_smul_iff {N : Submodule O V} {a : K} (c : Kˣ) :
    ((c : K) * a) • e ∈ c • N ↔ a • e ∈ N := by
  rw [mul_smul, Units.smul_def c N, smul_mem_pointwise_smul_iff₀ c.ne_zero]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
private theorem maximalIdeal_smul_units_smul [IsLocalRing O] (c : Kˣ) (N : Submodule O V) :
    maximalIdeal O • c • N = c • maximalIdeal O • N := by
  rw [Units.smul_def c N, Units.smul_def, ideal_smul_pointwise_smul]

/-- **Edges towards an end, in terms of representatives.** If `𝔪 L ⊊ M ⊊ L`, the edge from the class
of `L` to the class of `M` points towards the end of `e` if and only if `M` contains a multiple of
`e` outside `𝔪 L`. -/
theorem isToward_mk_mk_iff {L M : fullLattices O K V}
    (h₁ : maximalIdeal O • (L : Submodule O V) < M) (h₂ : (M : Submodule O V) < L) :
    IsToward e (mk L) (mk M) ↔
      ∃ a : K, a • e ∈ (M : Submodule O V) ∧ a • e ∉ maximalIdeal O • (L : Submodule O V) := by
  refine ⟨?_, fun h ↦ ⟨L, M, rfl, rfl, h₁, h₂, h⟩⟩
  rintro ⟨L', M', hL, hM, h₁', h₂', a, ha, ha'⟩
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.1 hL.symm
  -- The lattices `M` and `c M'` represent the same neighbour of the class of `L = c L'`.
  have h₃ : maximalIdeal O • ((c • L' : fullLattices O K V) : Submodule O V) <
      (c • M' : fullLattices O K V) := by
    rw [SubMulAction.val_smul, SubMulAction.val_smul, maximalIdeal_smul_units_smul]
    exact pointwise_smul_lt_pointwise_smul_iff.2 h₁'
  have h₄ : ((c • M' : fullLattices O K V) : Submodule O V) < (c • L' : fullLattices O K V) := by
    rw [SubMulAction.val_smul, SubMulAction.val_smul]
    exact pointwise_smul_lt_pointwise_smul_iff.2 h₂'
  have h := congrArg (fun y ↦ (neighborEquiv (c • L') y : Submodule O V))
    (Subtype.ext (hM.symm.trans (mk_smul c M').symm) :
      (⟨mk M, graph_adj_mk_of_lt h₁ h₂⟩ : (graph O K V).neighborSet (mk (c • L'))) =
        ⟨mk (c • M'), graph_adj_mk_of_lt h₃ h₄⟩)
  rw [coe_neighborEquiv_mk h₁ h₂, coe_neighborEquiv_mk h₃ h₄] at h
  refine ⟨c * a, ?_, ?_⟩
  · rwa [h, SubMulAction.val_smul, mul_smul_mem_units_smul_iff]
  · rwa [SubMulAction.val_smul, maximalIdeal_smul_units_smul, mul_smul_mem_units_smul_iff]

omit [IsFractionRing O K] in
/-- The relation depends only on the line spanned by `e`. -/
@[simp]
theorem isToward_smul_iff {c : K} (hc : c ≠ 0) : IsToward (c • e) x y ↔ IsToward e x y := by
  refine exists₂_congr fun L M ↦ and_congr_right' <| and_congr_right' <| and_congr_right' <|
    and_congr_right' ⟨fun ⟨a, ha⟩ ↦ ⟨a * c, by rwa [mul_smul]⟩, fun ⟨a, ha⟩ ↦ ⟨a * c⁻¹, ?_⟩⟩
  rwa [smul_smul, inv_mul_cancel_right₀ hc]

omit [IsFractionRing O K] in
private theorem IsToward.linearEquiv_smul (h : IsToward e x y) (g : V ≃ₗ[K] V) :
    IsToward (g e) (g • x) (g • y) := by
  obtain ⟨L, M, rfl, rfl, h₁, h₂, a, ha, ha'⟩ := h
  have hmem {N : Submodule O V} : a • g e ∈ g • N ↔ a • e ∈ N := by
    rw [← map_smul, ← LinearEquiv.smul_def, mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  refine ⟨g • L, g • M, (smul_mk g L).symm, (smul_mk g M).symm, ?_, ?_, a, ?_, ?_⟩
  · simpa only [fullLattices.val_linearEquiv_smul, ideal_smul_pointwise_smul,
      pointwise_smul_lt_pointwise_smul_iff] using h₁
  · simpa only [fullLattices.val_linearEquiv_smul,
      pointwise_smul_lt_pointwise_smul_iff] using h₂
  · simpa only [fullLattices.val_linearEquiv_smul, hmem] using ha
  · simpa only [fullLattices.val_linearEquiv_smul, ideal_smul_pointwise_smul, hmem] using ha'

omit [IsFractionRing O K] in
/-- A linear automorphism `g` carries the edges towards the end of `e` to those towards the end of
`g e`. -/
@[simp]
theorem isToward_linearEquiv_smul_iff (g : V ≃ₗ[K] V) :
    IsToward (g e) (g • x) (g • y) ↔ IsToward e x y :=
  ⟨fun h ↦ by simpa [← LinearEquiv.smul_def] using h.linearEquiv_smul g⁻¹,
    fun h ↦ h.linearEquiv_smul g⟩

omit [IsFractionRing O K] in
/-- An automorphism with eigenvector `e` preserves the edges towards the end of `e`. -/
theorem isToward_linearEquiv_smul_iff_of_apply_eq_smul {g : V ≃ₗ[K] V} {c : K}
    (hg : g e = c • e) : IsToward e (g • x) (g • y) ↔ IsToward e x y := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain rfl : e = 0 := by simpa using hg
    simpa using isToward_linearEquiv_smul_iff (e := (0 : V)) (x := x) (y := y) g
  · rw [← isToward_smul_iff hc, ← hg, isToward_linearEquiv_smul_iff]

/-- If `𝔪 L ⊊ M ⊊ L`, then `𝔪 M ⊊ 𝔪 L ⊊ M`, and `𝔪 L` is homothetic to `L`. -/
private theorem exists_units_smul_lt_and_lt {L M : fullLattices O K V}
    (h₁ : maximalIdeal O • (L : Submodule O V) < M) (h₂ : (M : Submodule O V) < L) :
    ∃ π : Kˣ, maximalIdeal O • (M : Submodule O V) < (π • L : fullLattices O K V) ∧
      ((π • L : fullLattices O K V) : Submodule O V) < M ∧
        ∀ N : Submodule O V, maximalIdeal O • N = π • N := by
  obtain ⟨-, π, -, -, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq O K V
  refine ⟨π, ?_, ?_, h𝔪⟩
  · rw [h𝔪, SubMulAction.val_smul]
    exact pointwise_smul_lt_pointwise_smul_iff.2 h₂
  · rwa [SubMulAction.val_smul, ← h𝔪]

/-- **Each vertex has exactly one neighbour towards a given end.** -/
theorem existsUnique_isToward (hV : finrank K V = 2) (he : e ≠ 0) (x : LatticeClass O K V) :
    ∃! y, IsToward e x y := by
  induction x using ind with | h L => ?_
  have exists_mk_eq {y : LatticeClass O K V} (h : (graph O K V).Adj (mk L) y) :
      ∃ M : fullLattices O K V, maximalIdeal O • (L : Submodule O V) < M ∧
        (M : Submodule O V) < L ∧ mk M = y := by
    induction y using ind with | h M => ?_
    obtain ⟨c, h₁, h₂⟩ := graph_adj_mk_iff.1 h
    exact ⟨c • M, h₁, h₂, mk_smul c M⟩
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨a, ha, ha'⟩ :=
      IsFullLattice.exists_smul_mem_notMem_maximalIdeal_smul K he (L : Submodule O V)
    let N : Submodule O V := span O {a • e} ⊔ maximalIdeal O • (L : Submodule O V)
    have haN : a • e ∈ N := mem_sup_left (mem_span_singleton_self _)
    have hN : maximalIdeal O • (L : Submodule O V) < N :=
      lt_of_le_of_ne le_sup_right fun h ↦ ha' (h ▸ haN)
    have hNL : N < L := by
      refine lt_of_le_of_ne (sup_le ((span_singleton_le_iff_mem _ _).2 ha) smul_le_right) fun h ↦ ?_
      -- Otherwise `L` would be generated by `a e`, by Nakayama's lemma.
      have hle : (L : Submodule O V) ≤ span O {a • e} :=
        le_of_le_smul_of_le_jacobson (IsLattice.fg K (L : Submodule O V))
          (IsLocalRing.ringJacobson_eq_maximalIdeal O).ge h.ge
      have htop : span K {e} = ⊤ := by
        rw [eq_top_iff, ← IsFullLattice.span_eq_top (A := K) (M := (L : Submodule O V)), span_le]
        intro l hl
        obtain ⟨r, rfl⟩ := mem_span_singleton.1 (hle hl)
        exact smul_of_tower_mem _ r (smul_mem _ a (mem_span_singleton_self e))
      have := finrank_span_singleton (K := K) he
      rw [htop, finrank_top] at this
      omega
    exact ⟨mk ⟨N, mem_fullLattices.2 (IsFullLattice.of_maximalIdeal_smul_le K hN.le hNL.le)⟩,
      (isToward_mk_mk_iff hN hNL).2 ⟨a, haN, ha'⟩⟩
  · intro y z hy hz
    obtain ⟨M, h₁, h₂, rfl⟩ := exists_mk_eq hy.adj
    obtain ⟨M', h₁', h₂', rfl⟩ := exists_mk_eq hz.adj
    obtain ⟨a, ha, ha'⟩ := (isToward_mk_mk_iff h₁ h₂).1 hy
    obtain ⟨b, hb, hb'⟩ := (isToward_mk_mk_iff h₁' h₂').1 hz
    refine congrArg Subtype.val (eq_of_mem_neighborEquiv hV.le ha'
      (y := ⟨mk M, graph_adj_mk_of_lt h₁ h₂⟩) (z := ⟨mk M', graph_adj_mk_of_lt h₁' h₂'⟩) ?_ ?_)
    · rwa [coe_neighborEquiv_mk h₁ h₂]
    · rw [coe_neighborEquiv_mk h₁' h₂']
      exact smul_mem_of_notMem_maximalIdeal_smul hb hb' (h₂.le ha)

/-- **Every edge points towards a given end in one of its two directions.** -/
theorem graph_adj_iff_isToward_or_isToward (he : e ≠ 0) :
    (graph O K V).Adj x y ↔ IsToward e x y ∨ IsToward e y x := by
  refine ⟨?_, fun h ↦ h.elim IsToward.adj fun h ↦ h.adj.symm⟩
  rw [graph_adj_iff]
  rintro ⟨L, M, rfl, rfl, h₁, h₂⟩
  obtain ⟨π, h₃, h₄, h𝔪⟩ := exists_units_smul_lt_and_lt h₁ h₂
  obtain ⟨a, ha, ha'⟩ :=
    IsFullLattice.exists_smul_mem_notMem_maximalIdeal_smul K he (L : Submodule O V)
  by_cases haM : a • e ∈ (M : Submodule O V)
  · exact .inl ((isToward_mk_mk_iff h₁ h₂).2 ⟨a, haM, ha'⟩)
  -- The representatives `M` and `𝔪 L = π L` of the two classes are in the opposite position.
  refine .inr (mk_smul π L ▸ (isToward_mk_mk_iff h₃ h₄).2 ⟨π * a, ?_, ?_⟩)
  · rwa [SubMulAction.val_smul, mul_smul_mem_units_smul_iff]
  · rwa [h𝔪, mul_smul_mem_units_smul_iff]

/-- An edge pointing towards an end points away from it when reversed. -/
theorem IsToward.not_isToward (h : IsToward e x y) : ¬IsToward e y x := by
  obtain ⟨L, M, rfl, rfl, h₁, h₂, a, ha, ha'⟩ := h
  obtain ⟨π, h₃, h₄, h𝔪⟩ := exists_units_smul_lt_and_lt h₁ h₂
  rw [← mk_smul π L, isToward_mk_mk_iff h₃ h₄]
  rintro ⟨b, hb, hb'⟩
  refine ha' ?_
  rw [h𝔪, ← SubMulAction.val_smul]
  exact smul_mem_of_notMem_maximalIdeal_smul hb hb' ha

end TauCeti.LatticeClass
