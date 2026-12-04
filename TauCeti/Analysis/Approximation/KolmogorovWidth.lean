/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Normed.Module.FiniteSpan

/-!
# Kolmogorov widths and the weak greedy algorithm

For a set `K` in a real seminormed space `V`, the **Kolmogorov `n`-width**
`d_n(K) = TauCeti.kolmogorovWidth K n` is the least worst-case distance from `K` to a subspace of
rank at most `n`: the infimum over the subspaces `W` with `Module.rank ℝ W ≤ n` of
`⨆ v ∈ K, infDist v W`. The rank is a cardinal, so an infinite-dimensional subspace is never
admitted.

The **weak greedy algorithm** with constant `γ` picks `g₀, g₁, … ∈ K` such that each `g_n` is at
distance at least `γ σ_n` from the greedy space `V_n = span {g₀, …, g_(n-1)}`
(`TauCeti.greedySpace`), where `σ_n = ⨆ v ∈ K, infDist v V_n` is the greedy error
(`TauCeti.greedyError`); `TauCeti.IsWeakGreedy K γ g` says this.

The widths and greedy errors are real `⨅` and `⨆` over subtypes. They are genuine for compact `K`,
where every distance function is bounded on `K`; for an unbounded `K` the junk value `0` of an
unbounded real supremum enters.

## Main results

* `TauCeti.kolmogorovWidth_spec`: for compact `K`, the widths are nonnegative and nonincreasing,
  `d_0(K)` is the largest norm on `K`, and `d_n(K) → 0`.
* `TauCeti.exists_isWeakGreedy`: weak greedy sequences exist for nonempty compact `K` and every
  `γ ≤ 1`.
* `TauCeti.greedyError_spec`: for compact `K` and any sequence `g`, the greedy errors are
  nonincreasing, `σ_0 = d_0(K)`, and `d_n(K) ≤ σ_n`.

## References

* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), (1.41), p. 11, and (8.7)–(8.11), p. 134.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **Kolmogorov `n`-width** `d_n(K)`: the infimum over the subspaces `W` of rank at most
`n` of the largest distance from a point of `K` to `W`. It is meant for compact `K`; for an
unbounded `K` the inner real supremum takes the junk value `0`. -/
def kolmogorovWidth (K : Set V) (n : ℕ) : ℝ :=
  ⨅ W : {W : Submodule ℝ V // Module.rank ℝ W ≤ n},
    ⨆ v : K, infDist (v : V) (W.val : Set V)

/-- The defining formula of `TauCeti.kolmogorovWidth`. -/
theorem kolmogorovWidth_def (K : Set V) (n : ℕ) :
    kolmogorovWidth K n = ⨅ W : {W : Submodule ℝ V // Module.rank ℝ W ≤ n},
      ⨆ v : K, infDist (v : V) (W.val : Set V) :=
  (rfl)

/-- The greedy space `V_n = span {g₀, …, g_(n-1)}` of a sequence `g`. -/
def greedySpace (g : ℕ → V) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (g '' Iio n)

/-- The defining formula of `TauCeti.greedySpace`. -/
theorem greedySpace_def (g : ℕ → V) (n : ℕ) :
    greedySpace g n = Submodule.span ℝ (g '' Iio n) :=
  (rfl)

/-- The greedy error `σ_n(K) = sup_{f ∈ K} dist(f, V_n)` of a sequence `g`. It is meant for
compact `K`; for an unbounded `K` the real supremum may take the junk value `0`. -/
def greedyError (K : Set V) (g : ℕ → V) (n : ℕ) : ℝ :=
  ⨆ f : K, infDist (f : V) (greedySpace g n : Set V)

/-- The defining formula of `TauCeti.greedyError`. -/
theorem greedyError_def (K : Set V) (g : ℕ → V) (n : ℕ) :
    greedyError K g n = ⨆ f : K, infDist (f : V) (greedySpace g n : Set V) :=
  (rfl)

/-- `g` is a **weak greedy sequence** for `K` with constant `γ`: each `g n` lies in `K` and is at
distance at least `γ σ_n(K)` from the greedy space `V_n`. -/
def IsWeakGreedy (K : Set V) (γ : ℝ) (g : ℕ → V) : Prop :=
  ∀ n, g n ∈ K ∧ γ * greedyError K g n ≤ infDist (g n) (greedySpace g n : Set V)

/-- The defining property of a weak greedy sequence. -/
theorem isWeakGreedy_iff {K : Set V} {γ : ℝ} {g : ℕ → V} :
    IsWeakGreedy K γ g ↔
      ∀ n, g n ∈ K ∧ γ * greedyError K g n ≤ infDist (g n) (greedySpace g n : Set V) :=
  Iff.rfl

/-! ### Distances to subspaces -/

/-! ### Kolmogorov widths -/

/-- The worst-case distances from `K` to the subspaces of rank at most `n` are bounded below
by `0`. -/
private theorem bddBelow_range_iSup_infDist (K : Set V) (n : ℕ) :
    BddBelow (range fun W : {W : Submodule ℝ V // Module.rank ℝ W ≤ n} ↦
      ⨆ v : K, infDist (v : V) (W.val : Set V)) :=
  ⟨0, by rintro _ ⟨W, rfl⟩; exact Real.iSup_nonneg fun _ ↦ infDist_nonneg⟩

/-- The Kolmogorov widths are nonnegative. -/
theorem kolmogorovWidth_nonneg (K : Set V) (n : ℕ) : 0 ≤ kolmogorovWidth K n :=
  Real.iInf_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ infDist_nonneg

/-- The Kolmogorov width is at most the worst-case distance to any subspace of rank at most
`n`. -/
theorem kolmogorovWidth_le {K : Set V} {n : ℕ} {W : Submodule ℝ V} (hW : Module.rank ℝ W ≤ n) :
    kolmogorovWidth K n ≤ ⨆ v : K, infDist (v : V) (W : Set V) :=
  ciInf_le (bddBelow_range_iSup_infDist K n) ⟨W, hW⟩

/-- The Kolmogorov widths are nonincreasing in `n`. -/
theorem antitone_kolmogorovWidth (K : Set V) : Antitone (kolmogorovWidth K) := fun m n hmn ↦ by
  have : Nonempty {W : Submodule ℝ V // Module.rank ℝ W ≤ m} := ⟨⟨⊥, by simp⟩⟩
  exact le_ciInf fun W ↦ kolmogorovWidth_le (W.prop.trans (by exact_mod_cast hmn))

/-- The `0`-width of `K` is the largest norm on `K`. -/
theorem kolmogorovWidth_zero (K : Set V) : kolmogorovWidth K 0 = ⨆ v : K, ‖(v : V)‖ := by
  have hW (W : {W : Submodule ℝ V // Module.rank ℝ W ≤ (0 : ℕ)}) : W.val = ⊥ :=
    Submodule.rank_eq_zero.1 (by simpa using W.prop)
  have : Unique {W : Submodule ℝ V // Module.rank ℝ W ≤ (0 : ℕ)} :=
    ⟨⟨⟨⊥, by simp⟩⟩, fun W ↦ Subtype.ext (hW W)⟩
  rw [kolmogorovWidth_def, ciInf_unique]
  simp [hW]

/-- For compact `K`, the Kolmogorov widths tend to `0`: cover `K` by finitely many balls of
radius `ε` and take the span of their centres. -/
theorem tendsto_kolmogorovWidth {K : Set V} (hK : IsCompact K) :
    Tendsto (kolmogorovWidth K) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨t, -, ht, hKt⟩ := hK.finite_cover_balls (half_pos hε)
  refine ⟨ht.toFinset.card, fun n hn ↦ ?_⟩
  have hW : Module.rank ℝ (Submodule.span ℝ (ht.toFinset : Set V)) ≤ n :=
    (rank_span_finset_le _).trans (by exact_mod_cast hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovWidth_nonneg K n)]
  refine (kolmogorovWidth_le hW).trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
  refine Real.iSup_le (fun v ↦ ?_) (half_pos hε).le
  obtain ⟨c, hc, hvc⟩ := mem_iUnion₂.1 (hKt v.prop)
  exact (infDist_le_dist_of_mem (Submodule.subset_span (ht.mem_toFinset.2 hc))).trans
    (mem_ball.1 hvc).le

/-- **Elementary properties of the Kolmogorov widths.** For compact `K` the widths are
nonnegative and nonincreasing, `d_0(K)` is the largest norm on `K`, and `d_n(K) → 0`. -/
theorem kolmogorovWidth_spec {K : Set V} (hK : IsCompact K) :
    (∀ n, 0 ≤ kolmogorovWidth K n) ∧ Antitone (kolmogorovWidth K) ∧
      kolmogorovWidth K 0 = ⨆ v : K, ‖(v : V)‖ ∧
      Tendsto (kolmogorovWidth K) atTop (𝓝 0) :=
  ⟨kolmogorovWidth_nonneg K, antitone_kolmogorovWidth K, kolmogorovWidth_zero K,
    tendsto_kolmogorovWidth hK⟩

/-! ### Greedy spaces and greedy errors -/

/-- The greedy spaces increase with `n`. -/
theorem monotone_greedySpace (g : ℕ → V) : Monotone (greedySpace g) := fun _ _ hmn ↦
  Submodule.span_mono (image_mono (Iio_subset_Iio hmn))

/-- The greedy space `V_0` is the zero subspace. -/
@[simp]
theorem greedySpace_zero (g : ℕ → V) : greedySpace g 0 = ⊥ := by
  simp [greedySpace_def]

/-- The greedy space `V_(n+1)` is `V_n` with `g n` adjoined. -/
theorem greedySpace_succ (g : ℕ → V) (n : ℕ) :
    greedySpace g (n + 1) = greedySpace g n ⊔ Submodule.span ℝ {g n} := by
  rw [greedySpace_def, greedySpace_def, ← Order.succ_eq_add_one, Order.Iio_succ_eq_insert,
    image_insert_eq,
    Submodule.span_insert, sup_comm]

/-- The greedy space `V_n` has rank at most `n`. -/
theorem rank_greedySpace_le (g : ℕ → V) (n : ℕ) : Module.rank ℝ (greedySpace g n) ≤ n := by
  classical
  rw [greedySpace_def, ← Finset.coe_range, ← Finset.coe_image]
  exact (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le.trans (by simp))

/-- The greedy errors are nonnegative. -/
theorem greedyError_nonneg (K : Set V) (g : ℕ → V) (n : ℕ) : 0 ≤ greedyError K g n :=
  Real.iSup_nonneg fun _ ↦ infDist_nonneg

/-- For compact `K`, the greedy errors are nonincreasing in `n`. -/
theorem antitone_greedyError {K : Set V} (hK : IsCompact K) (g : ℕ → V) :
    Antitone (greedyError K g) := by
  intro m n hmn
  obtain _ | _ := isEmpty_or_nonempty K
  · simp [greedyError_def]
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ciSup_mono ⟨C, ?_⟩ fun v ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact (Submodule.infDist_le_norm _ _).trans (hC v v.prop)
  exact infDist_le_infDist_of_subset (monotone_greedySpace g hmn) ⟨0, Submodule.zero_mem _⟩

/-- The `0`-th greedy error is the `0`-width. -/
@[simp]
theorem greedyError_zero (K : Set V) (g : ℕ → V) : greedyError K g 0 = kolmogorovWidth K 0 := by
  simp [greedyError_def, kolmogorovWidth_zero, Submodule.bot_coe]

/-- The greedy errors dominate the Kolmogorov widths. -/
theorem kolmogorovWidth_le_greedyError (K : Set V) (g : ℕ → V) (n : ℕ) :
    kolmogorovWidth K n ≤ greedyError K g n :=
  kolmogorovWidth_le (rank_greedySpace_le g n)

/-- For compact `K` and any sequence `g`, the greedy errors are nonincreasing, start at the
`0`-width `d_0(K)`, and dominate the Kolmogorov widths. -/
theorem greedyError_spec {K : Set V} (hK : IsCompact K) (g : ℕ → V) :
    Antitone (greedyError K g) ∧ greedyError K g 0 = kolmogorovWidth K 0 ∧
      ∀ n, kolmogorovWidth K n ≤ greedyError K g n :=
  ⟨antitone_greedyError hK g, greedyError_zero K g, kolmogorovWidth_le_greedyError K g⟩

/-- **Existence of weak greedy sequences.** For a nonempty compact `K` and `γ ≤ 1` there is a weak
greedy sequence: choose each `g n` as a point of `K` farthest from the greedy space `V_n`. -/
theorem exists_isWeakGreedy {K : Set V} (hK : IsCompact K) (hne : K.Nonempty) {γ : ℝ}
    (hγ1 : γ ≤ 1) : ∃ g : ℕ → V, IsWeakGreedy K γ g := by
  have hmax (W : Submodule ℝ V) :=
    hK.exists_isMaxOn hne (continuous_infDist_pt (W : Set V)).continuousOn
  choose next hnextK hnext using hmax
  let W : ℕ → Submodule ℝ V := fun n ↦ Nat.rec ⊥ (fun _ W ↦ W ⊔ Submodule.span ℝ {next W}) n
  have hW (n : ℕ) : greedySpace (fun k ↦ next (W k)) n = W n := by
    induction n with
    | zero => simp [W]
    | succ n ih => rw [greedySpace_succ, ih]
  refine ⟨fun n ↦ next (W n), fun n ↦ ⟨hnextK _, ?_⟩⟩
  have : Nonempty K := hne.to_subtype
  have hσ : greedyError K (fun k ↦ next (W k)) n ≤ infDist (next (W n)) (SetLike.coe (W n)) := by
    rw [greedyError_def, hW]
    exact ciSup_le fun v ↦ hnext (W n) v.prop
  rw [hW]
  nlinarith [greedyError_nonneg K (fun k ↦ next (W k)) n]

end TauCeti
