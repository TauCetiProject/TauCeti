/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Supermodular
public import TauCeti.Order.HarderNarasimhan.Basic

import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Module.LocalizedModule.Saturation
import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Quotient

/-!
# The Harder–Narasimhan filtration of a hermitian vector bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K`. Its slope is its normalized degree divided by
its rank, and `Ē` is **semistable** if no nonzero sub-bundle has a larger slope.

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

* `TauCeti.HermitianBundle.slope_rankDegree_of_le`: for `V ≤ W`, the abstract slope is the slope
  of the subquotient bundle.
* `TauCeti.HermitianBundle.isSemistable_iff_semistable_rankDegree`: `Ē` is semistable if and only if
  `Ē.rankDegree` is semistable from `0` to `K ⊗ E`.
* `TauCeti.HermitianBundle.isSemistable_quotient_iff`: semistability of a quotient bundle `Ē ⧸ F` in
  terms of the submodules of `Ē` that contain `F`.
* `TauCeti.HermitianBundle.isSemistable_subquotient_iff`: for `V ≤ W`, the subquotient bundle is
  semistable if and only if `Ē.rankDegree` is semistable from `V` to `W`.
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

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)

/-! ### The submodule of a subspace of the generic fibre -/

/-- The submodule `E ∩ V` of the vectors of `E` that lie in the subspace `V` of `K ⊗ E`. -/
def submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) : Submodule (𝓞 K) Ē :=
  (V.restrictScalars (𝓞 K)).comap (TensorProduct.mk (𝓞 K) K Ē 1)

omit [NumberField K] in
/-- A vector `x` of `E` lies in `E ∩ V` if and only if `1 ⊗ x` lies in `V`. -/
@[simp]
theorem mem_submoduleOfSubspace {V : Submodule K (K ⊗[𝓞 K] Ē)} {x : Ē} :
    x ∈ Ē.submoduleOfSubspace V ↔ (1 : K) ⊗ₜ[𝓞 K] x ∈ V :=
  Iff.rfl

omit [NumberField K] in
/-- A larger subspace gives a larger submodule. -/
theorem submoduleOfSubspace_mono : Monotone Ē.submoduleOfSubspace :=
  fun _ _ h _ hx ↦ h hx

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
    Module.Flat.tensorProduct_mk_injective (𝓞 K) Ē K
      (((Submodule.mem_bot K).1 (Ē.mem_submoduleOfSubspace.1 hx)).trans (map_zero _).symm)

omit [NumberField K] in
/-- The submodule of an intersection of subspaces is the intersection of the submodules. -/
@[simp]
theorem submoduleOfSubspace_inf (V W : Submodule K (K ⊗[𝓞 K] Ē)) :
    Ē.submoduleOfSubspace (V ⊓ W) = Ē.submoduleOfSubspace V ⊓ Ē.submoduleOfSubspace W :=
  Submodule.ext fun _ ↦ by simp

/-- The rank of `E ∩ V` is the dimension of `V`. -/
@[simp]
theorem finrank_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    finrank (𝓞 K) (Ē.submoduleOfSubspace V) = finrank K V :=
  Submodule.finrank_comap_of_isLocalizedModule (p := (𝓞 K)⁰) le_rfl _ V

/-- The rank of the sub-bundle on `E ∩ V` is the dimension of `V`. -/
@[simp]
theorem rank_ofSubmodule_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).rank = finrank K V :=
  (rank_def _).trans (Ē.finrank_submoduleOfSubspace V)

omit [NumberField K] in
/-- The submodule `E ∩ V` is saturated. -/
instance isTorsionFree_quotient_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    IsTorsionFree (𝓞 K) (Ē ⧸ Ē.submoduleOfSubspace V) :=
  Submodule.isTorsionFree_quotient_comap_restrictScalars V (TensorProduct.mk (𝓞 K) K Ē 1)

omit [NumberField K] in
/-- The subspace of `K ⊗ E` spanned by a submodule `G` of `E` lies in `V` if and only if `G` lies in
`E ∩ V`. -/
theorem baseChange_le_iff_le_submoduleOfSubspace {G : Submodule (𝓞 K) Ē}
    {V : Submodule K (K ⊗[𝓞 K] Ē)} : G.baseChange K ≤ V ↔ G ≤ Ē.submoduleOfSubspace V :=
  Submodule.baseChange_le_iff_le_comap

/-- The subspace of `K ⊗ E` spanned by a submodule `G` of `E` has the rank of `G` as dimension. -/
@[simp]
theorem finrank_baseChange (G : Submodule (𝓞 K) Ē) :
    finrank K (G.baseChange K) = (Ē.ofSubmodule G).rank := by
  have hG : Function.Injective (G.subtype.baseChange K) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ G.injective_subtype
  -- `G.baseChange K` is by definition the range of `G.subtype.baseChange K`.
  exact (LinearMap.finrank_range_of_inj hG).trans
    (Ē.ofSubmodule G).rank_eq_finrank_tensorProduct.symm

/-- The submodule `E ∩ V` spans `V`. -/
@[simp]
theorem baseChange_submoduleOfSubspace (V : Submodule K (K ⊗[𝓞 K] Ē)) :
    (Ē.submoduleOfSubspace V).baseChange K = V :=
  Submodule.eq_of_le_of_finrank_eq (Ē.baseChange_le_iff_le_submoduleOfSubspace.2 le_rfl) <| by
    rw [finrank_baseChange, rank_ofSubmodule_submoduleOfSubspace]

/-- Passing from a submodule `G` of `E` to the saturated submodule `E ∩ (K ⊗ G)` that it generates
does not lower the normalized degree. -/
theorem normalizedDegree_ofSubmodule_le (G : Submodule (𝓞 K) Ē) :
    (Ē.ofSubmodule G).normalizedDegree ≤
      (Ē.ofSubmodule (Ē.submoduleOfSubspace (G.baseChange K))).normalizedDegree := by
  rw [normalizedDegree_def, normalizedDegree_def]
  refine div_le_div_of_nonneg_right (Ē.degree_ofSubmodule_le_of_le ?_ ?_) (Nat.cast_nonneg _)
  · exact Ē.baseChange_le_iff_le_submoduleOfSubspace.1 le_rfl
  · rw [rank_ofSubmodule_submoduleOfSubspace, finrank_baseChange]

/-- The rank of the sum of `E ∩ V` and `E ∩ W` is that of `E ∩ (V + W)`, although the latter
submodule can be larger. -/
theorem rank_ofSubmodule_sup_submoduleOfSubspace (V W : Submodule K (K ⊗[𝓞 K] Ē)) :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace V ⊔ Ē.submoduleOfSubspace W)).rank =
      (Ē.ofSubmodule (Ē.submoduleOfSubspace (V ⊔ W))).rank := by
  rw [rank_ofSubmodule_submoduleOfSubspace, ← finrank_baseChange, Submodule.baseChange_sup,
    baseChange_submoduleOfSubspace, baseChange_submoduleOfSubspace]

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
        (Ē.submoduleOfSubspace W).submoduleOf (Ē.submoduleOfSubspace V)) :=
      Submodule.isTorsionFree_quotient_comap _ (Ē.submoduleOfSubspace V).subtype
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

/-- For `V ≤ W`, the slope of `rankDegree` is the slope of the subquotient bundle: its normalized
degree divided by its rank. -/
theorem slope_rankDegree_of_le {V W : Submodule K (K ⊗[𝓞 K] Ē)} (h : V ≤ W) :
    Ē.rankDegree.slope V W =
      (Ē.subquotient V W).normalizedDegree / (Ē.subquotient V W).rank := by
  have hd : Ē.rankDegree.degree W - Ē.rankDegree.degree V =
      (Ē.subquotient V W).normalizedDegree := by
    simp [← Ē.normalizedDegree_add_normalizedDegree_subquotient h]
  have hr : (Ē.rankDegree.rank W : ℝ) - Ē.rankDegree.rank V = (Ē.subquotient V W).rank := by
    simp [← Ē.finrank_add_rank_subquotient h]
  rw [RankDegree.slope_def, hd, hr]

/-! ### Semistable bundles -/

/-- A hermitian vector bundle `Ē` is **semistable** if every nonzero submodule `F` of `E`, with the
restricted metrics, has slope at most the slope of `Ē`. The slope is the normalized degree divided
by the rank. All submodules are allowed, not only the saturated ones; this gives the same notion,
because the saturation of `F` has the same rank and at least the degree of `F`
(`TauCeti.HermitianBundle.isSemistable_iff_semistable_rankDegree`). A bundle of rank zero is
semistable. -/
def IsSemistable : Prop :=
  ∀ F : Submodule (𝓞 K) Ē, F ≠ ⊥ →
    (Ē.ofSubmodule F).normalizedDegree / (Ē.ofSubmodule F).rank ≤ Ē.normalizedDegree / Ē.rank

/-- The definition of a semistable bundle. -/
theorem isSemistable_iff :
    Ē.IsSemistable ↔ ∀ F : Submodule (𝓞 K) Ē, F ≠ ⊥ →
      (Ē.ofSubmodule F).normalizedDegree / (Ē.ofSubmodule F).rank ≤
        Ē.normalizedDegree / Ē.rank :=
  Iff.rfl

/-- `Ē` is semistable if and only if, for every nonzero subspace `V` of `K ⊗ E`, the sub-bundle on
`E ∩ V` has slope at most the slope of `Ē`, that is, if and only if `Ē.rankDegree` is semistable
from `0` to `K ⊗ E`. -/
theorem isSemistable_iff_semistable_rankDegree :
    Ē.IsSemistable ↔ Ē.rankDegree.Semistable ⊥ ⊤ := by
  have hslope (U : Submodule K (K ⊗[𝓞 K] Ē)) : Ē.rankDegree.slope ⊥ U =
      (Ē.ofSubmodule (Ē.submoduleOfSubspace U)).normalizedDegree / finrank K U := by
    simp [RankDegree.slope_def, normalizedDegree_def (Ē.ofSubmodule ⊥)]
  have htop : Ē.rankDegree.slope ⊥ ⊤ = Ē.normalizedDegree / Ē.rank := by
    simp [hslope, normalizedDegree_def, rank_eq_finrank_tensorProduct]
  rw [isSemistable_iff, RankDegree.semistable_iff, htop]
  refine ⟨fun h U hU _ ↦ ?_, fun h F hF ↦ ?_⟩
  · rw [hslope, ← rank_ofSubmodule_submoduleOfSubspace]
    refine h _ fun h0 ↦ hU.ne' ?_
    rw [← Ē.baseChange_submoduleOfSubspace U, h0, Submodule.baseChange_bot]
  · have hU : ⊥ < F.baseChange K := bot_lt_iff_ne_bot.2 fun h0 ↦ hF <|
      Ē.rank_ofSubmodule_eq_zero.1 (by rw [← finrank_baseChange, h0, finrank_bot])
    refine le_trans ?_ (h _ hU le_top)
    rw [hslope, finrank_baseChange]
    exact div_le_div_of_nonneg_right (Ē.normalizedDegree_ofSubmodule_le F) (Nat.cast_nonneg _)

/-- **Semistability of a quotient bundle**: for a saturated submodule `F` of `Ē`, the quotient
bundle `Ē ⧸ F` is semistable if and only if, for every submodule `G` of `Ē` that strictly contains
`F`, the difference of the normalized degrees of `G` and `F`, divided by the difference of their
ranks, is at most the slope of `Ē ⧸ F`. -/
theorem isSemistable_quotient_iff (F : Submodule (𝓞 K) Ē) [IsTorsionFree (𝓞 K) (Ē ⧸ F)] :
    (Ē.quotient F).IsSemistable ↔ ∀ G : Submodule (𝓞 K) Ē, F < G →
      ((Ē.ofSubmodule G).normalizedDegree - (Ē.ofSubmodule F).normalizedDegree) /
          ((Ē.ofSubmodule G).rank - (Ē.ofSubmodule F).rank) ≤
        (Ē.quotient F).normalizedDegree / (Ē.quotient F).rank := by
  have hslope {G : Submodule (𝓞 K) Ē} (hFG : F ≤ G) :
      ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).normalizedDegree /
          ((Ē.quotient F).ofSubmodule (G.map F.mkQ)).rank =
        ((Ē.ofSubmodule G).normalizedDegree - (Ē.ofSubmodule F).normalizedDegree) /
          ((Ē.ofSubmodule G).rank - (Ē.ofSubmodule F).rank) := by
    rw [Ē.normalizedDegree_ofSubmodule_map_mkQ hFG,
      ← Ē.rank_ofSubmodule_add_rank_ofSubmodule_map_mkQ hFG, Nat.cast_add, add_sub_cancel_left]
  rw [isSemistable_iff]
  refine ⟨fun h G hFG ↦ ?_, fun h G' hG' ↦ ?_⟩
  · rw [← hslope hFG.le]
    exact h (G.map F.mkQ) fun h0 ↦
      hFG.not_ge ((LinearMap.le_ker_iff_map.2 h0).trans_eq F.ker_mkQ)
  · obtain ⟨G, hFG, rfl⟩ : ∃ G, F ≤ G ∧ G.map F.mkQ = G' :=
      ⟨G'.comap F.mkQ, F.le_comap_mkQ G', Submodule.map_comap_eq_of_surjective F.mkQ_surjective G'⟩
    exact (hslope hFG).trans_le <| h G <| hFG.lt_of_ne fun h0 ↦
      hG' ((congrArg (Submodule.map F.mkQ) h0.symm).trans F.mkQ_map_self)

/-- **Semistable subquotients**: for `V ≤ W`, the subquotient bundle `(E ∩ W) ⧸ (E ∩ V)` is
semistable if and only if `Ē.rankDegree` is semistable from `V` to `W`. -/
theorem isSemistable_subquotient_iff {V W : Submodule K (K ⊗[𝓞 K] Ē)} (h : V ≤ W) :
    (Ē.subquotient V W).IsSemistable ↔ Ē.rankDegree.Semistable V W := by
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
        ((Ē.ofSubmodule G).normalizedDegree - Ē.rankDegree.degree V) /
          ((Ē.ofSubmodule G).rank - Ē.rankDegree.rank V) := by
    simp [inf_eq_left.2 hG, inf_eq_left.2 (Ē.submoduleOfSubspace_mono h)]
  rw [RankDegree.semistable_iff, Ē.slope_rankDegree_of_le h, subquotient_def]
  refine ((Ē.ofSubmodule (Ē.submoduleOfSubspace W)).isSemistable_quotient_iff
    ((Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W))).trans
    ⟨fun hs U hVU hUW ↦ ?_, fun hs G' hG' ↦ ?_⟩
  · have hlt : (Ē.submoduleOfSubspace V).submoduleOf (Ē.submoduleOfSubspace W) <
        (Ē.submoduleOfSubspace U).submoduleOf (Ē.submoduleOfSubspace W) := by
      refine lt_of_le_not_ge (Submodule.comap_mono (Ē.submoduleOfSubspace_mono hVU.le)) fun h0 ↦
        hVU.not_ge ?_
      rw [← Ē.baseChange_submoduleOfSubspace U, baseChange_le_iff_le_submoduleOfSubspace]
      exact fun x hx ↦ @h0 ⟨x, Ē.submoduleOfSubspace_mono hUW hx⟩ hx
    refine Eq.trans_le ?_ (hs _ hlt)
    refine Eq.trans ?_ (hslope (Ē.submoduleOfSubspace_mono hUW)).symm
    simp [RankDegree.slope_def]
  · -- `G'` comes from a submodule `G` of `E` with `E ∩ V < G ≤ E ∩ W`; compare it with `K ⊗ G`.
    obtain ⟨G, hGW, rfl⟩ : ∃ G ≤ Ē.submoduleOfSubspace W,
        G.submoduleOf (Ē.submoduleOfSubspace W) = G' :=
      ⟨G'.map (Ē.submoduleOfSubspace W).subtype, Submodule.map_subtype_le _ _,
        Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) G'⟩
    have hle := hG'.le
    have hVG : Ē.submoduleOfSubspace V < G := by
      refine lt_of_le_of_ne (fun x hx ↦ ?_) fun h0 ↦ hG'.ne (by rw [h0])
      exact @hle ⟨x, Ē.submoduleOfSubspace_mono h hx⟩ hx
    have hlt : V < G.baseChange K := by
      refine lt_of_le_not_ge ?_ fun h0 ↦
        hVG.not_ge (Ē.baseChange_le_iff_le_submoduleOfSubspace.1 h0)
      rw [← Ē.baseChange_submoduleOfSubspace V]
      exact (Submodule.baseChange_gc (𝓞 K) Ē K).monotone_l hVG.le
    refine (hslope hGW).trans_le <|
      le_trans ?_ (hs _ hlt (Ē.baseChange_le_iff_le_submoduleOfSubspace.2 hGW))
    rw [RankDegree.slope_def, Ē.rankDegree_rank (G.baseChange K), finrank_baseChange]
    refine div_le_div_of_nonneg_right (sub_le_sub_right (Ē.normalizedDegree_ofSubmodule_le G) _) ?_
    simpa using Ē.rankDegree.cast_rank_sub_cast_rank_nonneg hlt.le

/-! ### The filtration -/

/-- A series of subspaces of `K ⊗ E` is a Harder–Narasimhan series for `rankDegree` if and only if
its subquotient bundles are semistable and their slopes strictly decrease. -/
theorem isHNSeries_rankDegree_iff (p : LTSeries (Submodule K (K ⊗[𝓞 K] Ē))) :
    Ē.rankDegree.IsHNSeries p ↔
      (∀ i : Fin p.length, (Ē.subquotient (p i.castSucc) (p i.succ)).IsSemistable) ∧
      StrictAnti fun i : Fin p.length ↦
        (Ē.subquotient (p i.castSucc) (p i.succ)).normalizedDegree /
          (Ē.subquotient (p i.castSucc) (p i.succ)).rank := by
  have hle (i : Fin p.length) : p i.castSucc ≤ p i.succ :=
    (p.strictMono i.castSucc_lt_succ).le
  simp only [fun i ↦ Ē.isSemistable_subquotient_iff (hle i), ← Ē.slope_rankDegree_of_le (hle _)]
  exact ⟨fun hp ↦ ⟨hp.semistable, hp.strictAnti_slope⟩, fun hp ↦ ⟨hp.1, hp.2⟩⟩

/-- **The Harder–Narasimhan filtration** (Stuhler, Grayson): there is a unique flag of subspaces
from `0` to `K ⊗ E` whose subquotient bundles are semistable and have strictly decreasing slopes.
The slope is the normalized degree divided by the rank. For `Ē` of rank zero the flag has length
zero. -/
theorem existsUnique_harderNarasimhan :
    ∃! p : LTSeries (Submodule K (K ⊗[𝓞 K] Ē)), p.head = ⊥ ∧ p.last = ⊤ ∧
      (∀ i : Fin p.length, (Ē.subquotient (p i.castSucc) (p i.succ)).IsSemistable) ∧
      StrictAnti fun i : Fin p.length ↦
        (Ē.subquotient (p i.castSucc) (p i.succ)).normalizedDegree /
          (Ē.subquotient (p i.castSucc) (p i.succ)).rank := by
  simpa only [isHNSeries_rankDegree_iff] using
    Ē.rankDegree.existsUnique_isHNSeries (a := ⊥) (b := ⊤) bot_le

end TauCeti.HermitianBundle
