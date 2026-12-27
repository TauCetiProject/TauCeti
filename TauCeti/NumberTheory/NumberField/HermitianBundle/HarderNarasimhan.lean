/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Supermodular
public import TauCeti.Order.HarderNarasimhan.Basic

import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Module.LocalizedModule.Saturation
import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Quotient

/-!
# The Harder–Narasimhan filtration of a hermitian vector bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K`. In this file its slope is the **normalized
slope** `TauCeti.HermitianBundle.normalizedSlope`, its normalized degree divided by its rank (`0` in
rank zero). In positive rank it is `TauCeti.HermitianBundle.slope` divided by `[K : ℚ]`, so
semistability and the filtration are the same for both slopes. The bundle `Ē` is
**semistable** if no nonzero sub-bundle has a larger slope.

The vectors of `E` that lie in a subspace `V` of the generic fibre `K ⊗ E` form a submodule `E ∩ V`
of `E`. The dimension of `V` and the normalized degree of `E ∩ V`, with the restricted metrics, form
a `TauCeti.RankDegree` on the subspaces of `K ⊗ E`: the degree is supermodular. For `V ≤ W` the
interval from `V` to `W` is semistable for this `TauCeti.RankDegree` if and only if the bundle
`(E ∩ W) ⧸ (E ∩ V)` is semistable. So the abstract Harder–Narasimhan theorem gives a unique flag
from `0` to `K ⊗ E` whose subquotient bundles are semistable with strictly decreasing slopes.

## Main definitions

* `TauCeti.HermitianBundle.submoduleOfSubspace`: the submodule `E ∩ V` of `E`.
* `TauCeti.HermitianBundle.subquotient`: the bundle `(E ∩ W) ⧸ (E ∩ V ∩ W)`.
* `TauCeti.HermitianBundle.rankDegree`: rank and normalized degree on the subspaces of `K ⊗ E`.
* `TauCeti.HermitianBundle.IsSemistable`: semistable hermitian vector bundles.

## Main results

* `TauCeti.HermitianBundle.submoduleBaseChange_submoduleOfSubspace`,
  `TauCeti.HermitianBundle.submoduleOfSubspace_submoduleBaseChange`: `V ↦ E ∩ V` and `F ↦ K ⊗ F` are
  inverse to each other on the subspaces of `K ⊗ E` and the saturated submodules of `E`.
* `TauCeti.HermitianBundle.slope_rankDegree_of_le`: for `V ≤ W`, the abstract slope is the
  normalized slope of the subquotient bundle; `TauCeti.HermitianBundle.slope_rankDegree_bot` and
  `TauCeti.HermitianBundle.slope_rankDegree_top` are the cases of a sub-bundle and of a quotient
  bundle.
* `TauCeti.HermitianBundle.isSemistable_iff_slope_le`: semistability in terms of
  `TauCeti.HermitianBundle.slope`, in positive rank.
* `TauCeti.HermitianBundle.isSemistable_iff_semistable_rankDegree`: `Ē` is semistable if and only if
  `Ē.rankDegree` is semistable from `0` to `K ⊗ E`.
* `TauCeti.HermitianBundle.forall_slope_rankDegree_le_iff`: subspaces of `K ⊗ E` and arbitrary
  submodules of `E` give the same slope bounds.
* `TauCeti.HermitianBundle.isSemistable_ofSubmodule_iff`,
  `TauCeti.HermitianBundle.isSemistable_quotient_iff`: semistability of the sub-bundle on `F` in
  terms of the submodules of `F`, and of a quotient bundle `Ē ⧸ F` in terms of the submodules of
  `Ē` that contain `F`.
* `TauCeti.HermitianBundle.isSemistable_subquotient_iff`: for `V ≤ W`, the subquotient bundle is
  semistable if and only if `Ē.rankDegree` is semistable from `V` to `W`.
* `TauCeti.HermitianBundle.isSemistable_ofSubmodule_submoduleOfSubspace_iff`,
  `TauCeti.HermitianBundle.isSemistable_quotient_submoduleOfSubspace_iff`: the same for the
  sub-bundle `E ∩ W` with the interval from `0` to `W`, and for the quotient bundle `Ē ⧸ (E ∩ V)`
  with the interval from `V` to `K ⊗ E`.
* `TauCeti.HermitianMetric.IsometryEquiv.isSemistable_iff`: semistability is invariant under
  isometries.
* `TauCeti.HermitianBundle.isSemistable_of_rank_le_one`: bundles of rank at most one are semistable.
* `TauCeti.HermitianBundle.existsUnique_harderNarasimhan`: existence and uniqueness of the
  Harder–Narasimhan filtration.

## References

* U. Stuhler, *Eine Bemerkung zur Reduktionstheorie quadratischer Formen*, Arch. Math. 27 (1976),
  604–610.
* D. R. Grayson, *Reduction theory using semistability*, Comment. Math. Helv. 59 (1984), 600–634.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), §5.
-/

public section

open NumberField Module
open scoped TensorProduct nonZeroDivisors

namespace TauCeti.HermitianBundle

universe u v w

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-! ### The submodule of a subspace of the generic fibre -/

/-- The submodule `E ∩ V` of the vectors of `E` that lie in the subspace `V` of `K ⊗ E`. -/
def submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) : Submodule (𝓞 K) Ē :=
  (V.restrictScalars (𝓞 K)).comap (TensorProduct.mk (𝓞 K) K Ē 1)

omit [NumberField K] in
/-- The submodule `E ∩ V` is the preimage of `V` under `E → K ⊗ E`. -/
theorem submoduleOfSubspace_def (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.submoduleOfSubspace V = (V.restrictScalars (𝓞 K)).comap (TensorProduct.mk (𝓞 K) K Ē 1) :=
  (rfl)

omit [NumberField K] in
/-- A vector `x` of `E` lies in `E ∩ V` if and only if `1 ⊗ x` lies in `V`. -/
@[simp]
theorem mem_submoduleOfSubspace {V : Submodule K (K ⊗[𝓞 K] Ē)} {x : Ē} :
    x ∈ Ē.submoduleOfSubspace V ↔ (1 : K) ⊗ₜ[𝓞 K] x ∈ V := by
  rw [submoduleOfSubspace_def, Submodule.mem_comap, Submodule.restrictScalars_mem,
    TensorProduct.mk_apply]

omit [NumberField K] in
/-- A larger subspace gives a larger submodule. -/
theorem submoduleOfSubspace_mono : Monotone Ē.submoduleOfSubspace :=
  fun _ _ h _ hx ↦ Ē.mem_submoduleOfSubspace.2 (h (Ē.mem_submoduleOfSubspace.1 hx))

omit [NumberField K] in
/-- The submodule of the whole generic fibre is `E`. -/
@[simp]
theorem submoduleOfSubspace_top : Ē.submoduleOfSubspace ⊤ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (Ē.mem_submoduleOfSubspace).2 Submodule.mem_top

omit [NumberField K] in
/-- The submodule of the zero subspace is zero. -/
@[simp]
theorem submoduleOfSubspace_bot : Ē.submoduleOfSubspace ⊥ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hx ↦
    Module.Flat.tensorProduct_mk_injective (𝓞 K) Ē K (by simpa using hx)

omit [NumberField K] in
/-- The submodule of an intersection of subspaces is the intersection of the submodules. -/
@[simp]
theorem submoduleOfSubspace_inf (V W : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.submoduleOfSubspace (V ⊓ W) = Ē.submoduleOfSubspace V ⊓ Ē.submoduleOfSubspace W :=
  Submodule.ext fun _ ↦ by simp

/-- The rank of `E ∩ V` is the dimension of `V`. -/
@[simp]
theorem finrank_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    finrank (𝓞 K) (Ē.submoduleOfSubspace V) = finrank K V := by
  rw [submoduleOfSubspace_def, Submodule.finrank_comap_of_isLocalizedModule (p := (𝓞 K)⁰) le_rfl]

/-- The rank of the sub-bundle on `E ∩ V` is the dimension of `V`. -/
@[simp]
theorem rank_ofSubmodule_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).rank = finrank K V := by
  rw [rank_ofSubmodule, finrank_submoduleOfSubspace]

omit [NumberField K] in
/-- The submodule `E ∩ V` is saturated. -/
instance isTorsionFree_quotient_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    IsTorsionFree (𝓞 K) (Ē ⧸ Ē.submoduleOfSubspace V) := by
  rw [submoduleOfSubspace_def]
  exact Submodule.isTorsionFree_quotient_comap_restrictScalars V (TensorProduct.mk (𝓞 K) K Ē 1)

omit [NumberField K] in
/-- The subspace of `K ⊗ E` spanned by a submodule `G` of `E` lies in `V` if and only if `G` lies in
`E ∩ V`. -/
theorem submoduleBaseChange_le_iff_le_submoduleOfSubspace {G : Submodule (𝓞 K) Ē}
    {V : Submodule K (K ⊗[𝓞 K] Ē)} : G.baseChange K ≤ V ↔ G ≤ Ē.submoduleOfSubspace V := by
  rw [submoduleOfSubspace_def, Submodule.baseChange_le_iff_le_comap]

/-- The subspace of `K ⊗ E` spanned by a submodule `G` of `E` has the rank of `G` as dimension. -/
@[simp]
theorem finrank_submoduleBaseChange (G : Submodule (𝓞 K) Ē) :
    finrank K (G.baseChange K) = (Ē.ofSubmodule G).rank := by
  rw [rank_ofSubmodule, Submodule.finrank_baseChange_of_isLocalization (p := (𝓞 K)⁰) le_rfl]

/-- The submodule `E ∩ V` spans `V`. -/
@[simp]
theorem submoduleBaseChange_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    (Ē.submoduleOfSubspace V).baseChange K = V := by
  rw [submoduleOfSubspace_def, Submodule.baseChange_comap_mk (𝓞 K)⁰]

/-- A saturated submodule `F` of `E` (`E ⧸ F` torsion-free) is the intersection of `E` with the
subspace of `K ⊗ E` that it spans. -/
@[simp]
theorem submoduleOfSubspace_submoduleBaseChange (F : Submodule (𝓞 K) Ē)
    [IsTorsionFree (𝓞 K) (Ē ⧸ F)] :
    Ē.submoduleOfSubspace (F.baseChange K) = F := by
  rw [submoduleOfSubspace_def, Submodule.comap_mk_baseChange K (𝓞 K)⁰]
  exact (Submodule.isClosed_saturation_nonZeroDivisors_iff.2 ‹_›).closure_eq

/-- `E ∩ V` lies in `E ∩ W` if and only if `V` lies in `W`. -/
@[simp]
theorem submoduleOfSubspace_le_submoduleOfSubspace_iff {V W : Submodule K (K ⊗[𝓞 K] Ē)} :
    Ē.submoduleOfSubspace V ≤ Ē.submoduleOfSubspace W ↔ V ≤ W := by
  rw [← submoduleBaseChange_le_iff_le_submoduleOfSubspace, submoduleBaseChange_submoduleOfSubspace]

/-- `E ∩ V` lies strictly in `E ∩ W` if and only if `V` lies strictly in `W`. -/
@[simp]
theorem submoduleOfSubspace_lt_submoduleOfSubspace_iff {V W : Submodule K (K ⊗[𝓞 K] Ē)} :
    Ē.submoduleOfSubspace V < Ē.submoduleOfSubspace W ↔ V < W := by
  simp only [lt_iff_le_not_ge, submoduleOfSubspace_le_submoduleOfSubspace_iff]

/-- `E ∩ V` and `E ∩ W` are equal if and only if `V` and `W` are equal. -/
@[simp]
theorem submoduleOfSubspace_inj {V W : Submodule K (K ⊗[𝓞 K] Ē)} :
    Ē.submoduleOfSubspace V = Ē.submoduleOfSubspace W ↔ V = W := by
  simp only [le_antisymm_iff, submoduleOfSubspace_le_submoduleOfSubspace_iff]

/-- Passing from a submodule `G` of `E` to the saturated submodule `E ∩ (K ⊗ G)` that it generates
does not lower the normalized degree. -/
theorem normalizedDegree_ofSubmodule_le_submoduleOfSubspace_submoduleBaseChange
    (G : Submodule (𝓞 K) Ē) :
    (Ē.ofSubmodule G).normalizedDegree ≤
      (Ē.ofSubmodule (Ē.submoduleOfSubspace (G.baseChange K))).normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def]
  refine div_le_div_of_nonneg_right (Ē.degree_ofSubmodule_le_of_le ?_ ?_) (Nat.cast_nonneg _)
  · exact Ē.submoduleBaseChange_le_iff_le_submoduleOfSubspace.1 le_rfl
  · rw [rank_ofSubmodule_submoduleOfSubspace, finrank_submoduleBaseChange]

/-- The rank of the sum of `E ∩ V` and `E ∩ W` is that of `E ∩ (V + W)`, although the latter
submodule can be larger. -/
theorem rank_ofSubmodule_sup_submoduleOfSubspace (V W : Submodule K (K ⊗[𝓞 K] Ē)) :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace V ⊔ Ē.submoduleOfSubspace W)).rank =
      (Ē.ofSubmodule (Ē.submoduleOfSubspace (V ⊔ W))).rank := by
  rw [rank_ofSubmodule_submoduleOfSubspace, ← finrank_submoduleBaseChange,
    Submodule.baseChange_sup, submoduleBaseChange_submoduleOfSubspace,
    submoduleBaseChange_submoduleOfSubspace]

/-! ### Rank and degree on the subspaces -/

/-- The rank `dim V` and the normalized degree of `E ∩ V`, with the restricted metrics, on the
subspaces `V` of `K ⊗ E`. -/
noncomputable def rankDegree : RankDegree (Submodule K (K ⊗[𝓞 K] Ē)) ℝ where
  rank V := finrank K V
  degree V := (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree
  rank_strictMono _ _ h := Submodule.finrank_lt_finrank_of_lt h
  rank_sup_add_rank_inf V W := Submodule.finrank_sup_add_finrank_inf_eq V W
  isSubmodular_neg_degree := (isSubmodular_def _).2 fun V W ↦ by
    have : IsTorsionFree (𝓞 K) (Ē.submoduleOfSubspace V ⧸
        (Ē.submoduleOfSubspace W).submoduleOf (Ē.submoduleOfSubspace V)) := by
      rw [Submodule.submoduleOf]
      exact Submodule.isTorsionFree_quotient_comap _ (Ē.submoduleOfSubspace V).subtype
    have h := Ē.normalizedDegree_ofSubmodule_add_le_inf_add_of_sup_le
      (F := Ē.submoduleOfSubspace V) (G := Ē.submoduleOfSubspace W)
      (sup_le (Ē.submoduleOfSubspace_mono le_sup_left) (Ē.submoduleOfSubspace_mono le_sup_right))
      (Ē.rank_ofSubmodule_sup_submoduleOfSubspace V W)
    rw [← submoduleOfSubspace_inf] at h
    linarith

/-- The rank of `rankDegree` is the dimension. -/
@[simp]
theorem rankDegree_rank (V : Submodule K (K ⊗[𝓞 K] Ē)) : Ē.rankDegree.rank V = finrank K V :=
  (rfl)

/-- The degree of `rankDegree` is the normalized degree of `E ∩ V`. -/
@[simp]
theorem rankDegree_degree (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.rankDegree.degree V = (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree :=
  (rfl)

/-- The slope of `rankDegree` from `0` to `V` is the normalized slope of the sub-bundle on
`E ∩ V`. -/
theorem slope_rankDegree_bot (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.rankDegree.slope ⊥ V = (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedSlope := by
  simp [RankDegree.slope_def, normalizedSlope_def]

/-- The slope of `rankDegree` from `V` to `K ⊗ E` is the normalized slope of the quotient bundle
`Ē ⧸ (E ∩ V)`. -/
theorem slope_rankDegree_top (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.rankDegree.slope V ⊤ = (Ē.quotient (Ē.submoduleOfSubspace V)).normalizedSlope := by
  simp [RankDegree.slope_def, normalizedSlope_def,
    Ē.normalizedDegree_eq_add (Ē.submoduleOfSubspace V), ← rank_eq_finrank_tensorProduct,
    ← Ē.rank_ofSubmodule_add_rank_quotient (Ē.submoduleOfSubspace V)]

/-- The rank of `rankDegree` at the whole generic fibre is the rank of `Ē`. -/
theorem rankDegree_rank_top : Ē.rankDegree.rank ⊤ = Ē.rank := by
  rw [rankDegree_rank, finrank_top, rank_eq_finrank_tensorProduct]

/-- The degree of `rankDegree` at the whole generic fibre is the normalized degree of `Ē`. -/
theorem rankDegree_degree_top : Ē.rankDegree.degree ⊤ = Ē.normalizedDegree := by
  rw [rankDegree_degree, submoduleOfSubspace_top, normalizedDegree_ofSubmodule_top]

/-- The slope of `rankDegree` from `0` to the whole generic fibre is the normalized slope of `Ē`. -/
theorem slope_rankDegree_bot_top : Ē.rankDegree.slope ⊥ ⊤ = Ē.normalizedSlope := by
  rw [slope_rankDegree_bot, submoduleOfSubspace_top,
    Ē.isometryEquivOfSubmoduleTop.normalizedSlope_eq]

/-! ### Subquotients -/

/-- The **subquotient bundle** of two subspaces `V`, `W` of `K ⊗ E`: the module
`(E ∩ W) ⧸ (E ∩ V ∩ W)`, with the metrics of the quotient of the sub-bundle `E ∩ W`. It is used
for `V ≤ W`. -/
noncomputable def subquotient (V W : Submodule K (K ⊗[𝓞 K] Ē)) : HermitianBundle.{u, v} K :=
  (Ē.ofSubmodule (Ē.submoduleOfSubspace W)).quotient
    ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))

/-- The subquotient bundle is a quotient of the sub-bundle `E ∩ W`. -/
theorem subquotient_def (V W : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.subquotient V W = (Ē.ofSubmodule (Ē.submoduleOfSubspace W)).quotient
      ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W)) :=
  (rfl)

/-- The ranks of `E ∩ V` and of the subquotient add up to the dimension of `W`, if `V ≤ W`. -/
theorem finrank_add_rank_subquotient {V W : Submodule K (K ⊗[𝓞 K] Ē)} (h : V ≤ W) :
    finrank K V + (Ē.subquotient V W).rank = finrank K W := by
  have hr := (Ē.ofSubmodule (Ē.submoduleOfSubspace W)).rank_ofSubmodule_add_rank_quotient
    ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))
  rwa [← subquotient_def, rank_ofSubmodule_submoduleOf,
    inf_eq_left.2 (Ē.submoduleOfSubspace_mono h), rank_ofSubmodule_submoduleOfSubspace,
    rank_ofSubmodule_submoduleOfSubspace] at hr

/-- The degree is additive: that of `E ∩ V` plus that of the subquotient is that of `E ∩ W`,
if `V ≤ W`. -/
theorem normalizedDegree_add_normalizedDegree_subquotient {V W : Submodule K (K ⊗[𝓞 K] Ē)}
    (h : V ≤ W) :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree +
        (Ē.subquotient V W).normalizedDegree =
      (Ē.ofSubmodule (Ē.submoduleOfSubspace W)).normalizedDegree := by
  have hd := (Ē.ofSubmodule (Ē.submoduleOfSubspace W)).normalizedDegree_eq_add
    ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))
  rwa [← subquotient_def, normalizedDegree_ofSubmodule_submoduleOf,
    inf_eq_left.2 (Ē.submoduleOfSubspace_mono h), eq_comm] at hd

/-- For `V ≤ W`, the slope of `rankDegree` is the normalized slope of the subquotient bundle. -/
theorem slope_rankDegree_of_le {V W : Submodule K (K ⊗[𝓞 K] Ē)} (h : V ≤ W) :
    Ē.rankDegree.slope V W = (Ē.subquotient V W).normalizedSlope := by
  have hd : Ē.rankDegree.degree W - Ē.rankDegree.degree V =
      (Ē.subquotient V W).normalizedDegree := by
    simp [← Ē.normalizedDegree_add_normalizedDegree_subquotient h]
  have hr : (Ē.rankDegree.rank W : ℝ) - Ē.rankDegree.rank V = (Ē.subquotient V W).rank := by
    simp [← Ē.finrank_add_rank_subquotient h]
  rw [RankDegree.slope_def, hd, hr, normalizedSlope_def]

/-- **Subspaces and submodules give the same slope bounds**: a number `μ` bounds the slopes of
`rankDegree` from `V` to all subspaces `U` with `V < U ≤ W` if and only if it bounds the quotients
of normalized degree and rank, relative to `E ∩ V`, of all submodules `G` of `E` with
`E ∩ V < G ≤ E ∩ W`. The submodules `G` need not be saturated: `E ∩ (K ⊗ G)` has the same rank as
`G` and at least its degree. -/
theorem forall_slope_rankDegree_le_iff {V W : Submodule K (K ⊗[𝓞 K] Ē)} {μ : ℝ} :
    (∀ U, V < U → U ≤ W → Ē.rankDegree.slope V U ≤ μ) ↔
      ∀ G : Submodule (𝓞 K) Ē, Ē.submoduleOfSubspace V < G → G ≤ Ē.submoduleOfSubspace W →
        ((Ē.ofSubmodule G).normalizedDegree -
            (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree) /
          ((Ē.ofSubmodule G).rank - finrank K V) ≤ μ := by
  refine ⟨fun h G hVG hGW ↦ ?_, fun h U hVU hUW ↦ ?_⟩
  · -- Compare `G` with the subspace `K ⊗ G`.
    have hlt : V < G.baseChange K := Ē.submoduleOfSubspace_lt_submoduleOfSubspace_iff.1 <|
      hVG.trans_le (Ē.submoduleBaseChange_le_iff_le_submoduleOfSubspace.1 le_rfl)
    refine le_trans ?_ (h _ hlt (Ē.submoduleBaseChange_le_iff_le_submoduleOfSubspace.2 hGW))
    rw [RankDegree.slope_def, rankDegree_rank, rankDegree_rank, finrank_submoduleBaseChange]
    refine div_le_div_of_nonneg_right (sub_le_sub_right
      (Ē.normalizedDegree_ofSubmodule_le_submoduleOfSubspace_submoduleBaseChange G) _) ?_
    simpa using Ē.rankDegree.cast_rank_sub_cast_rank_nonneg hlt.le
  · simpa [RankDegree.slope_def] using h _
      (Ē.submoduleOfSubspace_lt_submoduleOfSubspace_iff.2 hVU) (Ē.submoduleOfSubspace_mono hUW)

/-! ### Semistable bundles -/

/-- A hermitian vector bundle `Ē` is **semistable** if every nonzero submodule `F` of `E`, with the
restricted metrics, has normalized slope at most the normalized slope of `Ē`. In positive rank
`TauCeti.HermitianBundle.slope` gives the same notion
(`TauCeti.HermitianBundle.isSemistable_iff_slope_le`). All submodules are allowed. The saturated
ones suffice, because the saturation of `F` has the same rank and at least the degree of `F`
(`TauCeti.HermitianBundle.isSemistable_iff_semistable_rankDegree`). A bundle of rank zero is
semistable (`TauCeti.HermitianBundle.isSemistable_of_rank_le_one`). -/
def IsSemistable : Prop :=
  ∀ F : Submodule (𝓞 K) Ē, F ≠ ⊥ → (Ē.ofSubmodule F).normalizedSlope ≤ Ē.normalizedSlope

/-- The definition of a semistable bundle. -/
theorem isSemistable_iff :
    Ē.IsSemistable ↔ ∀ F : Submodule (𝓞 K) Ē, F ≠ ⊥ →
      (Ē.ofSubmodule F).normalizedSlope ≤ Ē.normalizedSlope :=
  Iff.rfl

/-- A bundle `Ē` of positive rank is semistable if and only if every nonzero submodule, with the
restricted metrics, has `TauCeti.HermitianBundle.slope` at most that of `Ē`. -/
theorem isSemistable_iff_slope_le (hĒ : Ē.rank ≠ 0) :
    Ē.IsSemistable ↔ ∀ (F : Submodule (𝓞 K) Ē) (hF : F ≠ ⊥),
      (Ē.ofSubmodule F).slope (Ē.rank_ofSubmodule_eq_zero.not.2 hF) ≤ Ē.slope hĒ := by
  have hK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  simp only [isSemistable_iff, slope_eq_finrank_mul_normalizedSlope, mul_le_mul_iff_right₀ hK]

/-- **Semistability is invariant under isometries**. -/
theorem _root_.TauCeti.HermitianMetric.IsometryEquiv.isSemistable_iff
    {Ē : HermitianBundle.{u, v} K} {Ē' : HermitianBundle.{u, w} K}
    (e : HermitianMetric.IsometryEquiv Ē.metric Ē'.metric) :
    Ē.IsSemistable ↔ Ē'.IsSemistable := by
  -- Every submodule of `Ē'` is the image of a submodule `F` of `Ē`.
  rw [HermitianBundle.isSemistable_iff, HermitianBundle.isSemistable_iff,
    (Submodule.map_surjective_of_surjective (f := e.toLinearEquiv.toLinearMap)
      e.toLinearEquiv.surjective).forall]
  refine forall_congr' fun F ↦ ?_
  rw [e.normalizedSlope_eq, (e.submoduleMap F).normalizedSlope_eq, ne_eq, ne_eq,
    Submodule.map_eq_bot_iff]

/-- **Bundles of rank at most one are semistable**: a nonzero submodule has the same rank and at
most the same degree. -/
theorem isSemistable_of_rank_le_one (h : Ē.rank ≤ 1) : Ē.IsSemistable := by
  refine Ē.isSemistable_iff.2 fun F hF ↦ ?_
  have hr : (Ē.ofSubmodule F).rank = Ē.rank :=
    (Ē.rank_ofSubmodule_le F).antisymm
      (h.trans (Nat.one_le_iff_ne_zero.2 fun h0 ↦ hF (Ē.rank_ofSubmodule_eq_zero.1 h0)))
  have hd : (Ē.ofSubmodule F).degree ≤ Ē.degree := by
    simpa using Ē.degree_ofSubmodule_le_of_le (le_top : F ≤ ⊤) (by simpa using hr)
  rw [normalizedSlope_def, normalizedSlope_def, hr, normalizedDegree_def, normalizedDegree_def]
  gcongr

/-- **Semistability of a sub-bundle**: the sub-bundle on a submodule `F` of `Ē` is semistable if and
only if every nonzero submodule `G` of `F` has normalized slope at most that of `F`, as sub-bundles
of `Ē`. -/
theorem isSemistable_ofSubmodule_iff (F : Submodule (𝓞 K) Ē) :
    (Ē.ofSubmodule F).IsSemistable ↔ ∀ G : Submodule (𝓞 K) Ē, G ≠ ⊥ → G ≤ F →
      (Ē.ofSubmodule G).normalizedSlope ≤ (Ē.ofSubmodule F).normalizedSlope := by
  have hbot {G : Submodule (𝓞 K) Ē} (hG : G ≤ F) : G.submoduleOf F = ⊥ ↔ G = ⊥ := by
    rw [Submodule.submoduleOf, ← Submodule.disjoint_iff_comap_eq_bot, disjoint_comm,
      disjoint_of_le_iff_left_eq_bot hG]
  rw [isSemistable_iff]
  -- The module of `Ē.ofSubmodule F` is `F` by definition.
  refine (Submodule.forall_submoduleOf_iff (F := F)).trans <| forall_congr' fun G ↦
    (forall_congr' fun hG ↦ imp_congr (hbot hG).not ?_).trans Imp.swap
  rw [normalizedSlope_ofSubmodule_submoduleOf, inf_eq_left.2 hG]

/-- **Semistability of a quotient bundle**: for a saturated submodule `F` of `Ē`, the quotient
bundle `Ē ⧸ F` is semistable if and only if, for every submodule `G` of `Ē` that strictly contains
`F`, the difference of the normalized degrees of `G` and `F`, divided by the difference of their
ranks, is at most the normalized slope of `Ē ⧸ F`. -/
theorem isSemistable_quotient_iff (F : Submodule (𝓞 K) Ē) [IsTorsionFree (𝓞 K) (Ē ⧸ F)] :
    (Ē.quotient F).IsSemistable ↔ ∀ G : Submodule (𝓞 K) Ē, F < G →
      ((Ē.ofSubmodule G).normalizedDegree - (Ē.ofSubmodule F).normalizedDegree) /
          ((Ē.ofSubmodule G).rank - (Ē.ofSubmodule F).rank) ≤
        (Ē.quotient F).normalizedSlope := by
  have hslope {G : Submodule (𝓞 K) Ē} (hFG : F ≤ G) :
      ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).normalizedSlope =
        ((Ē.ofSubmodule G).normalizedDegree - (Ē.ofSubmodule F).normalizedDegree) /
          ((Ē.ofSubmodule G).rank - (Ē.ofSubmodule F).rank) := by
    rw [normalizedSlope_def, Ē.normalizedDegree_ofSubmodule_map_mkQ hFG,
      ← Ē.rank_ofSubmodule_add_rank_ofSubmodule_map_mkQ hFG, Nat.cast_add, add_sub_cancel_left]
  rw [isSemistable_iff]
  -- The module of `Ē.quotient F` is `Ē ⧸ F` by definition.
  refine (Submodule.forall_map_mkQ_iff (p := F)).trans <| forall_congr' fun G ↦ ?_
  rw [lt_iff_le_not_ge, and_imp]
  refine forall_congr' fun hFG ↦ imp_congr Submodule.map_mkQ_eq_bot_iff.not ?_
  exact iff_of_eq (congrArg (· ≤ (Ē.quotient F).normalizedSlope) (hslope hFG))

/-- **Semistable subquotients**: for `V ≤ W`, the subquotient bundle `(E ∩ W) ⧸ (E ∩ V)` is
semistable if and only if `Ē.rankDegree` is semistable from `V` to `W`. -/
theorem isSemistable_subquotient_iff {V W : Submodule K (K ⊗[𝓞 K] Ē)} (h : V ≤ W) :
    (Ē.subquotient V W).IsSemistable ↔ Ē.rankDegree.Semistable V W := by
  have hVW : Ē.submoduleOfSubspace V ≤ Ē.submoduleOfSubspace W := Ē.submoduleOfSubspace_mono h
  -- The slope over `E ∩ V` of a submodule `G` of `E ∩ W`, in terms of sub-bundles of `Ē`.
  have hslope {G : Submodule (𝓞 K) Ē} (hG : G ≤ Ē.submoduleOfSubspace W) :
      (((Ē.ofSubmodule (Ē.submoduleOfSubspace W)).ofSubmodule
            (G.submoduleOf (Ē.submoduleOfSubspace W))).normalizedDegree -
          ((Ē.ofSubmodule (Ē.submoduleOfSubspace W)).ofSubmodule
            ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))).normalizedDegree) /
        (((Ē.ofSubmodule (Ē.submoduleOfSubspace W)).ofSubmodule
            (G.submoduleOf (Ē.submoduleOfSubspace W))).rank -
          ((Ē.ofSubmodule (Ē.submoduleOfSubspace W)).ofSubmodule
            ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))).rank) =
        ((Ē.ofSubmodule G).normalizedDegree -
            (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree) /
          ((Ē.ofSubmodule G).rank - finrank K V) := by
    simp [inf_eq_left.2 hG, inf_eq_left.2 hVW]
  rw [RankDegree.semistable_iff, Ē.slope_rankDegree_of_le h, forall_slope_rankDegree_le_iff,
    subquotient_def]
  refine ((Ē.ofSubmodule (Ē.submoduleOfSubspace W)).isSemistable_quotient_iff
    ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))).trans ?_
  -- The module of the sub-bundle on `E ∩ W` is `E ∩ W` by definition.
  refine (Submodule.forall_submoduleOf_iff (F := Ē.submoduleOfSubspace W)).trans <|
    forall_congr' fun G ↦ (forall_congr' fun hGW ↦
      imp_congr (Submodule.submoduleOf_lt_submoduleOf_iff hVW hGW) ?_).trans Imp.swap
  rw [hslope hGW]

/-- The sub-bundle on `E ∩ W` is semistable if and only if `Ē.rankDegree` is semistable from `0` to
`W`. For the first step `W` of a Harder–Narasimhan series this says that `E ∩ W` is semistable. -/
theorem isSemistable_ofSubmodule_submoduleOfSubspace_iff {W : Submodule K (K ⊗[𝓞 K] Ē)} :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace W)).IsSemistable ↔ Ē.rankDegree.Semistable ⊥ W := by
  rw [isSemistable_ofSubmodule_iff, RankDegree.semistable_iff, slope_rankDegree_bot,
    forall_slope_rankDegree_le_iff]
  simp [normalizedSlope_def, bot_lt_iff_ne_bot]

/-- `Ē` is semistable if and only if, for every nonzero subspace `V` of `K ⊗ E`, the sub-bundle on
`E ∩ V` has normalized slope at most that of `Ē`, that is, if and only if `Ē.rankDegree` is
semistable from `0` to `K ⊗ E`. -/
theorem isSemistable_iff_semistable_rankDegree :
    Ē.IsSemistable ↔ Ē.rankDegree.Semistable ⊥ ⊤ := by
  rw [← Ē.isometryEquivOfSubmoduleTop.isSemistable_iff, ← Ē.submoduleOfSubspace_top]
  exact Ē.isSemistable_ofSubmodule_submoduleOfSubspace_iff

/-- The quotient bundle `Ē ⧸ (E ∩ V)` is semistable if and only if `Ē.rankDegree` is semistable from
`V` to `K ⊗ E`. -/
theorem isSemistable_quotient_submoduleOfSubspace_iff {V : Submodule K (K ⊗[𝓞 K] Ē)} :
    (Ē.quotient (Ē.submoduleOfSubspace V)).IsSemistable ↔ Ē.rankDegree.Semistable V ⊤ := by
  rw [isSemistable_quotient_iff, RankDegree.semistable_iff, slope_rankDegree_top,
    forall_slope_rankDegree_le_iff]
  simp

/-! ### The filtration -/

/-- A series of subspaces of `K ⊗ E` is a Harder–Narasimhan series for `rankDegree` if and only if
its subquotient bundles are semistable and their normalized slopes strictly decrease. -/
theorem isHNSeries_rankDegree_iff (p : LTSeries (Submodule K (K ⊗[𝓞 K] Ē))) :
    Ē.rankDegree.IsHNSeries p ↔
      (∀ i : Fin p.length, (Ē.subquotient (p i.castSucc) (p i.succ)).IsSemistable) ∧
      StrictAnti fun i : Fin p.length ↦
        (Ē.subquotient (p i.castSucc) (p i.succ)).normalizedSlope := by
  have hle (i : Fin p.length) : p i.castSucc ≤ p i.succ :=
    (p.strictMono i.castSucc_lt_succ).le
  simp only [fun i ↦ Ē.isSemistable_subquotient_iff (hle i), ← Ē.slope_rankDegree_of_le (hle _)]
  exact ⟨fun hp ↦ ⟨hp.semistable, hp.strictAnti_slope⟩, fun hp ↦ ⟨hp.1, hp.2⟩⟩

/-- **The Harder–Narasimhan filtration** (Stuhler, Grayson): there is a unique flag of subspaces
from `0` to `K ⊗ E` whose subquotient bundles are semistable and have strictly decreasing
normalized slopes. For `Ē` of rank zero the flag has length zero. -/
theorem existsUnique_harderNarasimhan :
    ∃! p : LTSeries (Submodule K (K ⊗[𝓞 K] Ē)), p.head = ⊥ ∧ p.last = ⊤ ∧
      (∀ i : Fin p.length, (Ē.subquotient (p i.castSucc) (p i.succ)).IsSemistable) ∧
      StrictAnti fun i : Fin p.length ↦
        (Ē.subquotient (p i.castSucc) (p i.succ)).normalizedSlope := by
  simpa only [isHNSeries_rankDegree_iff] using
    Ē.rankDegree.existsUnique_isHNSeries (a := ⊥) (b := ⊤) bot_le

end TauCeti.HermitianBundle
