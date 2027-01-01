/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Degree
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
* `TauCeti.LatticeClass.isToward_linearEquiv_smul_iff`: a linear automorphism `g` carries the
  relation for `e` to the relation for `g e`.
* `TauCeti.LatticeClass.isToward_linearEquiv_smul_iff_of_apply_eq_smul`: automorphisms with
  eigenvector `e` preserve the relation for `e`.

## References

* J.-P. Serre, *Trees*, Chapter II, §1.1, Exercise 1 and §1.3.
-/

public section

open Module Submodule
open IsLocalRing (maximalIdeal ResidueField)
open scoped Pointwise TensorProduct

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
    rw [SubMulAction.val_smul, SubMulAction.val_smul]
    exact (ideal_smul_pointwise_smul _ _ _).trans_lt (pointwise_smul_lt_pointwise_smul_iff.2 h₁')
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
  · rw [SubMulAction.val_smul]
    exact fun hc ↦ ha' <|
      (mul_smul_mem_units_smul_iff c).1 ((ideal_smul_pointwise_smul _ _ _).le hc)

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

/-- **Each vertex has exactly one neighbour towards a given end.** -/
theorem existsUnique_isToward (hV : finrank K V = 2) (he : e ≠ 0) (x : LatticeClass O K V) :
    ∃! y, IsToward e x y := by
  induction x using ind with | h L => ?_
  -- The relation, read on the representative of a neighbour between `𝔪 L` and `L`.
  have hiff (y : (graph O K V).neighborSet (mk L)) : IsToward e (mk L) y ↔
      ∃ a : K, a • e ∈ (neighborEquiv L y : Submodule O V) ∧
        a • e ∉ maximalIdeal O • (L : Submodule O V) := by
    rw [← mk_neighborEquiv_apply L y]
    exact isToward_mk_mk_iff (neighborEquiv L y).property.1 (neighborEquiv L y).property.2
  refine existsUnique_of_exists_of_unique ?_ fun y z hy hz ↦ ?_
  · obtain ⟨a, ha, ha'⟩ :=
      IsFullLattice.exists_smul_mem_notMem_maximalIdeal_smul K he (L : Submodule O V)
    have h0 : (1 : ResidueField O) ⊗ₜ[O] (⟨a • e, ha⟩ : (L : Submodule O V)) ≠ 0 := fun h ↦ by
      rw [← mem_bot (ResidueField O), ← iccOrderIsoResidueSubmodule_left (L : Submodule O V)
        ⟨le_rfl, smul_le_right⟩, one_tmul_mem_iccOrderIsoResidueSubmodule_iff] at h
      exact ha' h
    let y := (neighborProjectivizationEquiv hV L).symm (.mk _ _ h0)
    refine ⟨y, (hiff y).2 ⟨a, (one_tmul_mem_neighborSubspaceEquiv_iff L y ⟨a • e, ha⟩).1 ?_, ha'⟩⟩
    rw [← submodule_neighborProjectivizationEquiv hV, Equiv.apply_symm_apply,
      Projectivization.submodule_mk]
    exact mem_span_singleton_self _
  · obtain ⟨a, ha, ha'⟩ := (hiff ⟨y, hy.adj⟩).1 hy
    obtain ⟨b, hb, hb'⟩ := (hiff ⟨z, hz.adj⟩).1 hz
    exact congrArg Subtype.val (eq_of_mem_neighborEquiv hV.le ha' ha
      (smul_mem_of_notMem_maximalIdeal_smul hb hb' ((neighborEquiv L _).property.2.le ha)))

/-- **Every edge points towards a given end in one of its two directions.** -/
theorem graph_adj_iff_isToward_or_isToward (he : e ≠ 0) :
    (graph O K V).Adj x y ↔ IsToward e x y ∨ IsToward e y x := by
  refine ⟨?_, fun h ↦ h.elim IsToward.adj fun h ↦ h.adj.symm⟩
  rw [graph_adj_iff]
  rintro ⟨L, M, rfl, rfl, h₁, h₂⟩
  obtain ⟨π, h₃, h₄, h𝔪⟩ := exists_units_maximalIdeal_smul_lt_and_smul_lt h₁ h₂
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
  obtain ⟨π, h₃, h₄, h𝔪⟩ := exists_units_maximalIdeal_smul_lt_and_smul_lt h₁ h₂
  rw [← mk_smul π L, isToward_mk_mk_iff h₃ h₄]
  rintro ⟨b, hb, hb'⟩
  refine ha' ?_
  rw [h𝔪, ← SubMulAction.val_smul]
  exact smul_mem_of_notMem_maximalIdeal_smul hb hb' ha

end TauCeti.LatticeClass
