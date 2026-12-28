/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Module.InfDist
import TauCeti.LinearAlgebra.Span.NatIndexed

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
unbounded real supremum may enter.

## Main results

* `TauCeti.kolmogorovWidth_spec`: for compact `K`, the widths are nonnegative and nonincreasing,
  `d_0(K)` is the largest norm on `K`, and `d_n(K) → 0`.
* `TauCeti.le_kolmogorovWidth_of_forall_norm_le`: in a real inner product space, if a bounded set
  contains the vectors of norm at most `r` of a subspace of rank greater than `n`, then its
  `n`-width is at least `r`.
* `TauCeti.exists_isWeakGreedy`: weak greedy sequences exist for nonempty compact `K` and every
  `γ ≤ 1`.
* `TauCeti.greedyError_spec`: for compact `K` and any sequence `g`, the greedy errors are
  nonincreasing, `σ_0 = d_0(K)`, and `d_n(K) ≤ σ_n`.
* `TauCeti.greedyError_le_kolmogorovWidth_zero`: for bounded `K`, `σ_n ≤ d_0(K)`.
* `TauCeti.IsWeakGreedy.greedyError_eq_zero`: for `γ > 1` every weak greedy error vanishes.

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
unbounded `K` the inner real supremum may take the junk value `0`. -/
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

/-! ### Kolmogorov widths -/

private instance (n : ℕ) : Inhabited {W : Submodule ℝ V // Module.rank ℝ W ≤ n} :=
  ⟨⟨⊥, by simp⟩⟩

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

/-- A lower bound for every admissible worst-case distance is a lower bound for the width. -/
theorem le_kolmogorovWidth {K : Set V} {n : ℕ} {c : ℝ}
    (h : ∀ W : Submodule ℝ V, Module.rank ℝ W ≤ n →
      c ≤ ⨆ v : K, infDist (v : V) (W : Set V)) : c ≤ kolmogorovWidth K n :=
  le_ciInf fun W ↦ h W.val W.prop

/-- If a bounded set `K` contains every vector of norm at most `r` of a subspace `U` of rank greater
than `n`, then the Kolmogorov `n`-width of `K` is at least `r`. -/
theorem le_kolmogorovWidth_of_forall_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : Bornology.IsBounded K) {U : Submodule ℝ E} {n : ℕ}
    (hU : n < Module.rank ℝ U) {r : ℝ} (hr : ∀ x ∈ U, ‖x‖ ≤ r → x ∈ K) :
    r ≤ kolmogorovWidth K n := by
  obtain hr0 | hr0 := lt_or_ge r 0
  · exact hr0.le.trans (kolmogorovWidth_nonneg K n)
  refine le_kolmogorovWidth fun W hW ↦ ?_
  have : FiniteDimensional ℝ W :=
    Module.rank_lt_aleph0_iff.1 (hW.trans_lt Cardinal.natCast_lt_aleph0)
  -- Every subspace of rank at most `n` is orthogonal to a nonzero vector of `U`.
  have hdisj : ¬Disjoint U Wᗮ := fun h ↦
    ((U.rank_le_of_disjoint_orthogonal W h).trans hW).not_gt hU
  obtain ⟨x, hxU, hxW, hx⟩ : ∃ x ∈ U, x ∈ Wᗮ ∧ x ≠ 0 := by
    simpa [Submodule.disjoint_def] using hdisj
  -- The multiple `y` of `x` of norm `r` lies in `K` and is at distance `r` from `W`.
  have hy : ‖(r / ‖x‖) • x‖ = r := by
    simpa only [div_eq_mul_inv, RCLike.ofReal_real_eq_id, id_eq] using
      norm_smul_inv_norm' (𝕜 := ℝ) hr0 hx
  have hdist : infDist ((r / ‖x‖) • x) (W : Set E) = r := by
    rw [← W.dist_starProjection_eq_infDist,
      W.starProjection_apply_eq_zero_iff.2 (Wᗮ.smul_mem _ hxW), dist_zero_right, hy]
  rw [← hdist]
  exact hK.infDist_le_iSup_infDist (hr _ (U.smul_mem _ hxU) hy.le) W

/-- If the width is less than `c`, some admissible subspace has worst-case distance less than
`c`. -/
theorem exists_lt_of_kolmogorovWidth_lt {K : Set V} {n : ℕ} {c : ℝ}
    (h : kolmogorovWidth K n < c) :
    ∃ W : Submodule ℝ V, Module.rank ℝ W ≤ n ∧ ⨆ v : K, infDist (v : V) (W : Set V) < c := by
  obtain ⟨W, hW⟩ := exists_lt_of_ciInf_lt h
  exact ⟨W.val, W.prop, hW⟩

/-- If the width of a bounded set `K` is less than `c`, some subspace of rank at most `n` is
within distance less than `c` of every point of `K`. -/
theorem exists_forall_infDist_lt_of_kolmogorovWidth_lt {K : Set V} (hK : Bornology.IsBounded K)
    {n : ℕ} {c : ℝ} (h : kolmogorovWidth K n < c) :
    ∃ W : Submodule ℝ V, Module.rank ℝ W ≤ n ∧ ∀ v ∈ K, infDist v (W : Set V) < c := by
  obtain ⟨W, hW, hc⟩ := exists_lt_of_kolmogorovWidth_lt h
  exact ⟨W, hW, fun v hv ↦ (hK.infDist_le_iSup_infDist hv W).trans_lt hc⟩

/-- The Kolmogorov widths are nonincreasing in `n`. -/
theorem antitone_kolmogorovWidth (K : Set V) : Antitone (kolmogorovWidth K) := fun _ _ hmn ↦
  le_kolmogorovWidth fun _ hW ↦ kolmogorovWidth_le (hW.trans (by exact_mod_cast hmn))

/-- The `0`-width of `K` is the supremum of the norms on `K`. -/
theorem kolmogorovWidth_zero (K : Set V) : kolmogorovWidth K 0 = ⨆ v : K, ‖(v : V)‖ := by
  have hW (W : {W : Submodule ℝ V // Module.rank ℝ W ≤ (0 : ℕ)}) : W.val = ⊥ :=
    Submodule.rank_eq_zero.1 (by simpa using W.prop)
  have : Unique {W : Submodule ℝ V // Module.rank ℝ W ≤ (0 : ℕ)} :=
    ⟨inferInstance, fun W ↦ Subtype.ext ((hW W).trans (hW default).symm)⟩
  rw [kolmogorovWidth_def, ciInf_unique]
  simp [hW]

/-- For totally bounded `K`, the Kolmogorov widths tend to `0`. -/
theorem tendsto_kolmogorovWidth {K : Set V} (hK : TotallyBounded K) :
    Tendsto (kolmogorovWidth K) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨t, ht, hKt⟩ := Metric.totallyBounded_iff.1 hK (ε / 2) (half_pos hε)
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
    tendsto_kolmogorovWidth hK.totallyBounded⟩

/-! ### Greedy spaces and greedy errors -/

/-- Each of the first `n` terms of `g` belongs to the greedy space `V_n`. -/
theorem mem_greedySpace_of_lt {g : ℕ → V} {k n : ℕ} (h : k < n) :
    g k ∈ greedySpace g n :=
  Submodule.subset_span (mem_image_of_mem g h)

/-- A greedy space is contained in `W` exactly when its generators belong to `W`. -/
@[simp]
theorem greedySpace_le_iff {g : ℕ → V} {n : ℕ} {W : Submodule ℝ V} :
    greedySpace g n ≤ W ↔ ∀ k < n, g k ∈ W := by
  simp [greedySpace_def, Submodule.span_le, Set.subset_def]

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
  rw [greedySpace_def, greedySpace_def, Submodule.span_image_Iio_succ]

/-- The greedy space `V_n` has rank at most `n`. -/
theorem rank_greedySpace_le (g : ℕ → V) (n : ℕ) : Module.rank ℝ (greedySpace g n) ≤ n := by
  rw [greedySpace_def]
  exact Submodule.rank_span_image_Iio_le g n

/-- The greedy spaces are finite-dimensional. -/
instance finiteDimensional_greedySpace (g : ℕ → V) (n : ℕ) :
    FiniteDimensional ℝ (greedySpace g n) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Iio n).image g)

/-- The greedy errors are nonnegative. -/
theorem greedyError_nonneg (K : Set V) (g : ℕ → V) (n : ℕ) : 0 ≤ greedyError K g n :=
  Real.iSup_nonneg fun _ ↦ infDist_nonneg

/-- The distance of a point of a bounded set to the greedy space is at most the greedy error. -/
theorem infDist_le_greedyError {K : Set V} (hK : Bornology.IsBounded K) {v : V}
    (hv : v ∈ K) (g : ℕ → V) (n : ℕ) :
    infDist v (greedySpace g n : Set V) ≤ greedyError K g n :=
  hK.infDist_le_iSup_infDist hv _

/-- A nonnegative pointwise bound on distances to the greedy space bounds the greedy error. -/
theorem greedyError_le {K : Set V} {g : ℕ → V} {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v ∈ K, infDist v (greedySpace g n : Set V) ≤ c) : greedyError K g n ≤ c :=
  Real.iSup_le (fun v ↦ h v v.prop) hc

/-- For bounded `K`, the greedy errors are nonincreasing in `n`. -/
theorem antitone_greedyError {K : Set V} (hK : Bornology.IsBounded K) (g : ℕ → V) :
    Antitone (greedyError K g) := by
  intro m n hmn
  refine greedyError_le (greedyError_nonneg K g m) fun v hv ↦ ?_
  exact (infDist_le_infDist_of_subset (monotone_greedySpace g hmn)
    ⟨0, Submodule.zero_mem _⟩).trans (infDist_le_greedyError hK hv g m)

/-- For bounded `K`, `(σ_(N+k)²)^k ≤ ∏_{i=1}^k σ_(N+i)²`: the `k`-th power of the last
squared greedy error is at most the product of the block. Combined with the product inequality,
this gives an upper bound on `σ_(N+k)`. -/
theorem greedyError_sq_pow_le_prod {K : Set V} (hK : Bornology.IsBounded K) (g : ℕ → V)
    (N k : ℕ) :
    (greedyError K g (N + k) ^ 2) ^ k ≤
      ∏ i ∈ Finset.Icc 1 k, greedyError K g (N + i) ^ 2 := by
  calc
    _ = ∏ _i ∈ Finset.Icc 1 k, greedyError K g (N + k) ^ 2 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i hi ↦
      pow_le_pow_left₀ (greedyError_nonneg K g (N + k))
        (antitone_greedyError hK g (Nat.add_le_add_left (Finset.mem_Icc.1 hi).2 N)) 2

/-- The `0`-th greedy error is the `0`-width. -/
@[simp]
theorem greedyError_zero (K : Set V) (g : ℕ → V) : greedyError K g 0 = kolmogorovWidth K 0 := by
  simp [greedyError_def, kolmogorovWidth_zero, Submodule.bot_coe]

/-- For bounded `K`, every greedy error is at most `σ_0 = d_0(K)`. -/
theorem greedyError_le_kolmogorovWidth_zero {K : Set V} (hK : Bornology.IsBounded K) (g : ℕ → V)
    (n : ℕ) : greedyError K g n ≤ kolmogorovWidth K 0 :=
  (antitone_greedyError hK g (Nat.zero_le n)).trans (greedyError_zero K g).le

/-- The greedy errors dominate the Kolmogorov widths. -/
theorem kolmogorovWidth_le_greedyError (K : Set V) (g : ℕ → V) (n : ℕ) :
    kolmogorovWidth K n ≤ greedyError K g n :=
  kolmogorovWidth_le (rank_greedySpace_le g n)

/-- For compact `K` and any sequence `g`, the greedy errors are nonincreasing, start at the
`0`-width `d_0(K)`, and dominate the Kolmogorov widths. -/
theorem greedyError_spec {K : Set V} (hK : IsCompact K) (g : ℕ → V) :
    Antitone (greedyError K g) ∧ greedyError K g 0 = kolmogorovWidth K 0 ∧
      ∀ n, kolmogorovWidth K n ≤ greedyError K g n :=
  ⟨antitone_greedyError hK.isBounded g, greedyError_zero K g, kolmogorovWidth_le_greedyError K g⟩

/-- **Existence of weak greedy sequences.** For a nonempty compact `K` and `γ ≤ 1` there is a weak
greedy sequence with constant `γ`. -/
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
  exact (mul_le_of_le_one_left (greedyError_nonneg _ _ n) hγ1).trans hσ

/-- A weak greedy sequence with constant `γ > 1` has vanishing errors: the greedy element `g n` lies
in `K`, so its distance to the greedy space is at most `σ_n`. (Where those distances are unbounded,
`σ_n` is the junk value `0` of an unbounded real supremum.) -/
theorem IsWeakGreedy.greedyError_eq_zero {K : Set V} {γ : ℝ} (hγ : 1 < γ) {g : ℕ → V}
    (hg : IsWeakGreedy K γ g) (n : ℕ) : greedyError K g n = 0 := by
  rw [greedyError_def]
  by_cases hb : BddAbove (range fun f : K ↦ infDist (f : V) (greedySpace g n : Set V))
  · have h := isWeakGreedy_iff.1 hg n
    rw [greedyError_def] at h
    have h1 := h.2.trans (le_ciSup hb ⟨g n, h.1⟩)
    have h0 := Real.iSup_nonneg fun f : K ↦ infDist_nonneg (x := (f : V))
      (s := (greedySpace g n : Set V))
    nlinarith
  · exact Real.iSup_of_not_bddAbove hb

end TauCeti
