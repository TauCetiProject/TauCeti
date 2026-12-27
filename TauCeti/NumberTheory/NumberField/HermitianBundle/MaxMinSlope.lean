/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.HarderNarasimhan
public import TauCeti.Order.HarderNarasimhan.MaxSlope
public import TauCeti.Order.HarderNarasimhan.MinSlope

import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Quotient

/-!
# Maximal and minimal slopes of a hermitian vector bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K` of positive rank. Its **maximal slope**
`μ̂_max(Ē)` is the largest normalized slope of a sub-bundle `Ē_V = E ∩ V`, for a nonzero subspace
`V` of the generic fibre `K ⊗ E`, and its **minimal slope** `μ̂_min(Ē)` is the least normalized
slope of a quotient bundle `Ē ⧸ (E ∩ V)`, for a subspace `V ≠ K ⊗ E`. Both extrema are attained:
they are the maximal and the minimal slope of the rank and degree
`TauCeti.HermitianBundle.rankDegree` on the subspaces of `K ⊗ E`, which the abstract theory of
`TauCeti.RankDegree.maxSlope` and `TauCeti.RankDegree.minSlope` provides. The largest subspace on
which the maximal slope is attained is the **maximal destabilizing subspace** `V_max`; its
sub-bundle is semistable, and `V_max` is all of `K ⊗ E` exactly when `Ē` is semistable.

The two slopes are the invariants of Bost's slope inequality: for hermitian vector bundles `Ē` and
`F` and a nonzero map `φ : K ⊗ E → K ⊗ F` of height `h(φ)` (`TauCeti.HermitianMetric.height`),
`μ̂_min(Ē) ≤ μ̂_max(F) + h(φ)`. This file does not prove that inequality. In rank zero both slopes
are `0`, a junk value.

## Main definitions

* `TauCeti.HermitianBundle.maxSlope`: the maximal slope `μ̂_max(Ē)`.
* `TauCeti.HermitianBundle.minSlope`: the minimal slope `μ̂_min(Ē)`.
* `TauCeti.HermitianBundle.maxDestabilizing`: the maximal destabilizing subspace of `K ⊗ E`.

## Main results

* `TauCeti.HermitianBundle.isGreatest_maxSlope`, `TauCeti.HermitianBundle.isLeast_minSlope`: the
  maximal slope is the greatest slope of a sub-bundle, and the minimal slope the least slope of a
  quotient bundle.
* `TauCeti.HermitianBundle.maxSlope_le_iff`: `μ̂_max(Ē) ≤ μ` exactly when every nonzero submodule
  of `E`, saturated or not, has normalized slope at most `μ`.
* `TauCeti.HermitianBundle.maxSlope_le_iff_normalizedDegree_le`,
  `TauCeti.HermitianBundle.le_minSlope_iff_normalizedDegree_le`: the bounds `μ̂_max(Ē) ≤ θ` and
  `θ ≤ μ̂_min(Ē)` as linear bounds for the degrees of the sub-bundles.
* `TauCeti.HermitianBundle.minSlope_le_normalizedSlope`,
  `TauCeti.HermitianBundle.normalizedSlope_le_maxSlope`: `μ̂_min(Ē) ≤ μ̂(Ē) ≤ μ̂_max(Ē)`.
* `TauCeti.HermitianBundle.isSemistable_iff_maxSlope_eq`,
  `TauCeti.HermitianBundle.isSemistable_iff_minSlope_eq`: `Ē` is semistable exactly when
  `μ̂_max(Ē) = μ̂(Ē)`, and exactly when `μ̂_min(Ē) = μ̂(Ē)`.
* `TauCeti.HermitianBundle.normalizedSlope_ofSubmodule_maxDestabilizing`,
  `TauCeti.HermitianBundle.le_maxDestabilizing`: `V_max` is the largest subspace whose sub-bundle
  has slope `μ̂_max(Ē)`.

## References

* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS 93
  (2001), §4.1.1.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), Déf. 5.4 and Rem. 5.5.
-/

public section

open NumberField Module
open scoped TensorProduct

namespace TauCeti.HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K) {μ : ℝ}

/-! ### The whole generic fibre -/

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

/-- The generic fibre `K ⊗ E` is nonzero exactly when `Ē` has positive rank. -/
theorem bot_lt_top_iff_rank_ne_zero : (⊥ : Submodule K (K ⊗[𝓞 K] Ē)) < ⊤ ↔ Ē.rank ≠ 0 := by
  rw [bot_lt_iff_ne_bot, ne_eq, ne_eq, ← Submodule.finrank_eq_zero, finrank_top,
    rank_eq_finrank_tensorProduct]

/-! ### The maximal slope -/

/-- The **maximal slope** `μ̂_max(Ē)`: the largest normalized slope of the sub-bundle `E ∩ V` for a
nonzero subspace `V` of `K ⊗ E` (`TauCeti.HermitianBundle.isGreatest_maxSlope`), or equivalently
of any nonzero submodule of `E` (`TauCeti.HermitianBundle.maxSlope_le_iff`). For `Ē` of rank zero
it is `0`. -/
noncomputable def maxSlope : ℝ :=
  Ē.rankDegree.maxSlope ⊥ ⊤

/-- The maximal slope is the maximal slope of `rankDegree` from `0` to `K ⊗ E`. -/
theorem maxSlope_def : Ē.maxSlope = Ē.rankDegree.maxSlope ⊥ ⊤ :=
  (rfl)

/-- A bundle of rank zero has maximal slope `0`. -/
theorem maxSlope_of_rank_eq_zero (h : Ē.rank = 0) : Ē.maxSlope = 0 :=
  Ē.rankDegree.maxSlope_of_not_lt (by rwa [bot_lt_top_iff_rank_ne_zero, not_not])

/-- **The maximal slope is attained**: for `Ē` of positive rank, `μ̂_max(Ē)` is the greatest
normalized slope of a sub-bundle `E ∩ V`, for `V ≠ 0`. -/
theorem isGreatest_maxSlope (h : Ē.rank ≠ 0) :
    IsGreatest ((fun V ↦ (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedSlope) ''
      {V : Submodule K (K ⊗[𝓞 K] Ē) | V ≠ ⊥}) Ē.maxSlope := by
  obtain ⟨⟨V, ⟨hV, -⟩, hVeq⟩, hub⟩ :=
    Ē.rankDegree.isGreatest_maxSlope (Ē.bot_lt_top_iff_rank_ne_zero.2 h)
  refine ⟨⟨V, hV.ne', by dsimp only; rw [← slope_rankDegree_bot, hVeq, maxSlope_def]⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  dsimp only
  rw [← slope_rankDegree_bot]
  exact hub ⟨W, ⟨bot_lt_iff_ne_bot.2 hW, le_top⟩, rfl⟩

/-- For `Ē` of positive rank, `μ̂_max(Ē) ≤ μ` exactly when every nonzero submodule of `E`, with the
restricted metrics, has normalized slope at most `μ`. The submodules need not be saturated. -/
theorem maxSlope_le_iff (h : Ē.rank ≠ 0) :
    Ē.maxSlope ≤ μ ↔
      ∀ F : Submodule (𝓞 K) Ē, F ≠ ⊥ → (Ē.ofSubmodule F).normalizedSlope ≤ μ := by
  rw [maxSlope_def, RankDegree.maxSlope_le_iff _ (Ē.bot_lt_top_iff_rank_ne_zero.2 h),
    forall_slope_rankDegree_le_iff]
  simp [normalizedSlope_def, bot_lt_iff_ne_bot]

/-- Every nonzero submodule of `E`, with the restricted metrics, has normalized slope at most
`μ̂_max(Ē)`. -/
theorem normalizedSlope_ofSubmodule_le_maxSlope {F : Submodule (𝓞 K) Ē} (hF : F ≠ ⊥) :
    (Ē.ofSubmodule F).normalizedSlope ≤ Ē.maxSlope :=
  have h : Ē.rank ≠ 0 := fun h ↦
    hF (Ē.rank_ofSubmodule_eq_zero.1 (Nat.eq_zero_of_le_zero (h ▸ Ē.rank_ofSubmodule_le F)))
  (Ē.maxSlope_le_iff h).1 le_rfl F hF

/-- Every submodule `F` of `E`, with the restricted metrics, has normalized degree at most
`μ̂_max(Ē)` times its rank. -/
theorem normalizedDegree_ofSubmodule_le_maxSlope_mul (F : Submodule (𝓞 K) Ē) :
    (Ē.ofSubmodule F).normalizedDegree ≤ Ē.maxSlope * (Ē.ofSubmodule F).rank := by
  rcases eq_or_ne F ⊥ with rfl | hF
  · rw [← rank_mul_normalizedSlope, Ē.rank_ofSubmodule_eq_zero.2 rfl]
    simp
  · rw [← rank_mul_normalizedSlope, mul_comm]
    exact mul_le_mul_of_nonneg_right (Ē.normalizedSlope_ofSubmodule_le_maxSlope hF)
      (Nat.cast_nonneg _)

/-- For `Ē` of positive rank, `μ̂_max(Ē) ≤ μ` exactly when every subspace `V` of `K ⊗ E` has
`deĝ_n(E ∩ V) ≤ μ · dim V`. -/
theorem maxSlope_le_iff_normalizedDegree_le (h : Ē.rank ≠ 0) :
    Ē.maxSlope ≤ μ ↔ ∀ V : Submodule K (K ⊗[𝓞 K] Ē),
      (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree ≤ μ * finrank K V := by
  rw [maxSlope_def, RankDegree.maxSlope_le_iff_degree_sub_le _ (Ē.bot_lt_top_iff_rank_ne_zero.2 h)]
  simp

/-- The normalized slope of `Ē` is at most its maximal slope. -/
theorem normalizedSlope_le_maxSlope : Ē.normalizedSlope ≤ Ē.maxSlope := by
  rcases eq_or_ne Ē.rank 0 with h | h
  · rw [normalizedSlope_of_rank_eq_zero _ h, maxSlope_of_rank_eq_zero _ h]
  · rw [← slope_rankDegree_bot_top]
    exact Ē.rankDegree.slope_le_maxSlope (Ē.bot_lt_top_iff_rank_ne_zero.2 h) le_rfl

/-- **Semistability and the maximal slope**: `Ē` is semistable exactly when `μ̂_max(Ē) = μ̂(Ē)`. -/
theorem isSemistable_iff_maxSlope_eq : Ē.IsSemistable ↔ Ē.maxSlope = Ē.normalizedSlope := by
  rw [isSemistable_iff_semistable_rankDegree, RankDegree.semistable_iff_maxSlope_eq _ bot_le,
    slope_rankDegree_bot_top, maxSlope_def]

/-- A bundle of rank at most one has maximal slope equal to its normalized slope. -/
theorem maxSlope_eq_normalizedSlope_of_rank_le_one (h : Ē.rank ≤ 1) :
    Ē.maxSlope = Ē.normalizedSlope :=
  Ē.isSemistable_iff_maxSlope_eq.1 (Ē.isSemistable_of_rank_le_one h)

/-! ### The minimal slope -/

/-- The **minimal slope** `μ̂_min(Ē)`: the least normalized slope of the quotient bundle
`Ē ⧸ (E ∩ V)` for a subspace `V ≠ K ⊗ E` (`TauCeti.HermitianBundle.isLeast_minSlope`). For `Ē` of
rank zero it is `0`. -/
noncomputable def minSlope : ℝ :=
  Ē.rankDegree.minSlope ⊥ ⊤

/-- The minimal slope is the minimal slope of `rankDegree` from `0` to `K ⊗ E`. -/
theorem minSlope_def : Ē.minSlope = Ē.rankDegree.minSlope ⊥ ⊤ :=
  (rfl)

/-- A bundle of rank zero has minimal slope `0`. -/
theorem minSlope_of_rank_eq_zero (h : Ē.rank = 0) : Ē.minSlope = 0 :=
  Ē.rankDegree.minSlope_of_not_lt (by rwa [bot_lt_top_iff_rank_ne_zero, not_not])

/-- **The minimal slope is attained**: for `Ē` of positive rank, `μ̂_min(Ē)` is the least
normalized slope of a quotient bundle `Ē ⧸ (E ∩ V)`, for `V ≠ K ⊗ E`. -/
theorem isLeast_minSlope (h : Ē.rank ≠ 0) :
    IsLeast ((fun V ↦ (Ē.quotient (Ē.submoduleOfSubspace V)).normalizedSlope) ''
      {V : Submodule K (K ⊗[𝓞 K] Ē) | V ≠ ⊤}) Ē.minSlope := by
  obtain ⟨⟨V, ⟨-, hV⟩, hVeq⟩, hlb⟩ :=
    Ē.rankDegree.isLeast_minSlope (Ē.bot_lt_top_iff_rank_ne_zero.2 h)
  refine ⟨⟨V, hV.ne, by dsimp only at hVeq ⊢; rw [← slope_rankDegree_top, hVeq, minSlope_def]⟩,
    ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  dsimp only
  rw [← slope_rankDegree_top]
  exact hlb ⟨W, ⟨bot_le, lt_top_iff_ne_top.2 hW⟩, rfl⟩

/-- Every quotient bundle `Ē ⧸ (E ∩ V)` with `V ≠ K ⊗ E` has normalized slope at least
`μ̂_min(Ē)`. -/
theorem minSlope_le_normalizedSlope_quotient {V : Submodule K (K ⊗[𝓞 K] Ē)} (hV : V ≠ ⊤) :
    Ē.minSlope ≤ (Ē.quotient (Ē.submoduleOfSubspace V)).normalizedSlope := by
  rw [← slope_rankDegree_top]
  exact Ē.rankDegree.minSlope_le_slope bot_le (lt_top_iff_ne_top.2 hV)

/-- For `Ē` of positive rank, `μ ≤ μ̂_min(Ē)` exactly when every quotient bundle `Ē ⧸ (E ∩ V)` with
`V ≠ K ⊗ E` has normalized slope at least `μ`. -/
theorem le_minSlope_iff (h : Ē.rank ≠ 0) :
    μ ≤ Ē.minSlope ↔ ∀ V : Submodule K (K ⊗[𝓞 K] Ē), V ≠ ⊤ →
      μ ≤ (Ē.quotient (Ē.submoduleOfSubspace V)).normalizedSlope := by
  rw [minSlope_def, RankDegree.le_minSlope_iff _ (Ē.bot_lt_top_iff_rank_ne_zero.2 h)]
  simp [lt_top_iff_ne_top, slope_rankDegree_top]

/-- For `Ē` of positive rank, `μ ≤ μ̂_min(Ē)` exactly when every subspace `V` of `K ⊗ E` has
`deĝ_n(E ∩ V) ≤ deĝ_n(Ē) - μ · (rank Ē - dim V)`. -/
theorem le_minSlope_iff_normalizedDegree_le (h : Ē.rank ≠ 0) :
    μ ≤ Ē.minSlope ↔ ∀ V : Submodule K (K ⊗[𝓞 K] Ē),
      (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedDegree ≤
        Ē.normalizedDegree - μ * (Ē.rank - finrank K V) := by
  rw [minSlope_def,
    RankDegree.le_minSlope_iff_mul_le_degree_sub _ (Ē.bot_lt_top_iff_rank_ne_zero.2 h)]
  simp only [bot_le, le_top, forall_const, rankDegree_rank_top, rankDegree_degree_top]
  simp only [rankDegree_rank, rankDegree_degree]
  exact forall_congr' fun V ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The minimal slope of `Ē` is at most its normalized slope. -/
theorem minSlope_le_normalizedSlope : Ē.minSlope ≤ Ē.normalizedSlope := by
  rw [← slope_rankDegree_bot_top]
  exact Ē.rankDegree.minSlope_le_slope_self bot_le

/-- The minimal slope of `Ē` is at most its maximal slope. -/
theorem minSlope_le_maxSlope : Ē.minSlope ≤ Ē.maxSlope :=
  Ē.minSlope_le_normalizedSlope.trans Ē.normalizedSlope_le_maxSlope

/-- **Semistability and the minimal slope**: `Ē` is semistable exactly when `μ̂_min(Ē) = μ̂(Ē)`. -/
theorem isSemistable_iff_minSlope_eq : Ē.IsSemistable ↔ Ē.minSlope = Ē.normalizedSlope := by
  rw [isSemistable_iff_semistable_rankDegree, RankDegree.semistable_iff_minSlope_eq _ bot_le,
    slope_rankDegree_bot_top, minSlope_def]

/-- A bundle of rank at most one has minimal slope equal to its normalized slope. -/
theorem minSlope_eq_normalizedSlope_of_rank_le_one (h : Ē.rank ≤ 1) :
    Ē.minSlope = Ē.normalizedSlope :=
  Ē.isSemistable_iff_minSlope_eq.1 (Ē.isSemistable_of_rank_le_one h)

/-! ### The maximal destabilizing subspace -/

/-- The **maximal destabilizing subspace** `V_max` of `K ⊗ E`: the largest subspace whose
sub-bundle `E ∩ V_max` has normalized slope `μ̂_max(Ē)`
(`TauCeti.HermitianBundle.le_maxDestabilizing`). It is the first step of the Harder–Narasimhan
filtration, and it is `0` exactly when `Ē` has rank zero. -/
noncomputable def maxDestabilizing : Submodule K (K ⊗[𝓞 K] Ē) :=
  Ē.rankDegree.hnSeries (bot_le : (⊥ : Submodule K (K ⊗[𝓞 K] Ē)) ≤ ⊤) 1

/-- The maximal destabilizing subspace is the first step of the Harder–Narasimhan series of
`rankDegree` from `0` to `K ⊗ E`. -/
theorem maxDestabilizing_def :
    Ē.maxDestabilizing = Ē.rankDegree.hnSeries (bot_le : (⊥ : Submodule K (K ⊗[𝓞 K] Ē)) ≤ ⊤) 1 :=
  (rfl)

/-- For `Ē` of positive rank, `V_max` is the maximal destabilizing element of `rankDegree` from `0`
to `K ⊗ E`. -/
theorem isMaxDestabilizing_maxDestabilizing (h : Ē.rank ≠ 0) :
    Ē.rankDegree.IsMaxDestabilizing ⊥ ⊤ Ē.maxDestabilizing := by
  rw [maxDestabilizing_def, Ē.rankDegree.hnSeries_one (Ē.bot_lt_top_iff_rank_ne_zero.2 h)]
  exact Ē.rankDegree.isMaxDestabilizing_maxDestabilizing _

/-- The maximal destabilizing subspace is `0` exactly when `Ē` has rank zero. -/
theorem maxDestabilizing_eq_bot_iff : Ē.maxDestabilizing = ⊥ ↔ Ē.rank = 0 := by
  refine ⟨fun hV ↦ by_contra fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Ē.isMaxDestabilizing_maxDestabilizing h).left_lt.ne' hV
  · have htop : (⊤ : Submodule K (K ⊗[𝓞 K] Ē)) = ⊥ :=
      not_bot_lt_iff.1 (by rwa [bot_lt_top_iff_rank_ne_zero, not_not])
    exact eq_bot_iff.2 (htop ▸ le_top)

/-- The sub-bundle on `E ∩ V_max` has normalized slope `μ̂_max(Ē)`. -/
theorem normalizedSlope_ofSubmodule_maxDestabilizing :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace Ē.maxDestabilizing)).normalizedSlope = Ē.maxSlope := by
  rcases eq_or_ne Ē.rank 0 with h | h
  · rw [Ē.maxDestabilizing_eq_bot_iff.2 h, maxSlope_of_rank_eq_zero _ h, ← slope_rankDegree_bot,
      RankDegree.slope_self]
  · rw [← slope_rankDegree_bot, maxSlope_def, (Ē.isMaxDestabilizing_maxDestabilizing h).maxSlope_eq]

/-- **`V_max` is the largest subspace of maximal slope**: every subspace `V` of `K ⊗ E` whose
sub-bundle `E ∩ V` has normalized slope `μ̂_max(Ē)` lies in `V_max`. -/
theorem le_maxDestabilizing {V : Submodule K (K ⊗[𝓞 K] Ē)}
    (hV : (Ē.ofSubmodule (Ē.submoduleOfSubspace V)).normalizedSlope = Ē.maxSlope) :
    V ≤ Ē.maxDestabilizing := by
  rcases eq_or_ne V ⊥ with rfl | hV0
  · exact bot_le
  have hbV : ⊥ < V := bot_lt_iff_ne_bot.2 hV0
  have h : Ē.rank ≠ 0 := Ē.bot_lt_top_iff_rank_ne_zero.1 (hbV.trans_le le_top)
  have hmd := Ē.isMaxDestabilizing_maxDestabilizing h
  refine hmd.le_of_slope_eq V hbV le_top ?_
  rw [slope_rankDegree_bot, hV, maxSlope_def, hmd.maxSlope_eq]

/-- The sub-bundle on `E ∩ V_max` is semistable. -/
theorem isSemistable_ofSubmodule_maxDestabilizing :
    (Ē.ofSubmodule (Ē.submoduleOfSubspace Ē.maxDestabilizing)).IsSemistable := by
  rw [isSemistable_ofSubmodule_submoduleOfSubspace_iff]
  rcases eq_or_ne Ē.rank 0 with h | h
  · rw [Ē.maxDestabilizing_eq_bot_iff.2 h]
    exact (Ē.rankDegree.semistable_iff_maxSlope_eq le_rfl).2 (by simp)
  · exact (Ē.isMaxDestabilizing_maxDestabilizing h).semistable

/-- The maximal destabilizing subspace is the whole generic fibre exactly when `Ē` is
semistable. -/
theorem maxDestabilizing_eq_top_iff : Ē.maxDestabilizing = ⊤ ↔ Ē.IsSemistable := by
  rw [isSemistable_iff_semistable_rankDegree]
  rcases eq_or_ne Ē.rank 0 with h | h
  · have htop : (⊤ : Submodule K (K ⊗[𝓞 K] Ē)) = ⊥ :=
      not_bot_lt_iff.1 (by rwa [bot_lt_top_iff_rank_ne_zero, not_not])
    rw [htop, Ē.maxDestabilizing_eq_bot_iff.2 h]
    exact iff_of_true rfl ((Ē.rankDegree.semistable_iff_maxSlope_eq le_rfl).2 (by simp))
  · have hmd := Ē.isMaxDestabilizing_maxDestabilizing h
    refine ⟨fun hV ↦ hV ▸ hmd.semistable, fun hs ↦ ?_⟩
    exact (hmd.unique ((Ē.rankDegree.semistable_iff_isMaxDestabilizing
      (Ē.bot_lt_top_iff_rank_ne_zero.2 h)).1 hs))

end TauCeti.HermitianBundle
