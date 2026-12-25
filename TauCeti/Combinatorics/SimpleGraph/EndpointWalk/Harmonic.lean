/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.EndpointWalk
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonnegative harmonic weights on the walk-endpoint tower of a finite graph

Fix a graph `G`, a base vertex `v₀`, and write `E n = G.walkEndpoints v₀ n` for the vertices
reached from `v₀` by walks with `n` steps. A family of weights `c n v` on the vertices
`v ∈ E n` is *harmonic* when each weight is the sum of the weights of the neighbours one level
up, `c n u = ∑_{v ∼ u} c (n + 1) v`. These are the compatibility equations of a family of traces
on the path algebras of `G` (the Bratteli diagram whose `n`-th level is `E n`), and the
nonnegative harmonic families with `c 0 v₀ = 1` correspond to the tracial states of the
inductive limit.

Let `μ` be a positive eigenvector of the adjacency operator of a finite graph with eigenvalue
`δ`. Then `c n v = μ v / (μ v₀ * δ ^ n)` is such a family, and this file proves that it is the
only one, provided the walk-endpoint tower *mixes* after some number `K` of steps: from every
vertex of `E n`, walks with `K` steps reach all of `E (n + K)`. The argument is Doeblin's
contraction. Rescaled to `b n u = δ ^ n * c n u / μ u`, harmonicity says that `b n u` is the
average of `b (n + 1)` over the neighbours of `u` for the stochastic weights
`μ v / (δ * μ u)`. The normalisation bounds `b` uniformly, averaging over `K` steps contracts
the spread `max b n - min b n` by a fixed factor `1 - η ^ K < 1`, and so every `b n` is constant.

The mixing hypothesis is verified for the path graphs `A_N` in
`TauCeti.Combinatorics.SimpleGraph.PathGraph.WalkEndpoints`.

## Main results

* `SimpleGraph.eq_div_mul_pow_of_harmonic`: under the mixing hypothesis, a nonnegative harmonic
  family with `c 0 v₀ = 1` is `c n v = μ v / (μ v₀ * δ ^ n)`.

## References

* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989, §§2.3 and 2.7 (traces on inductive limits of path
  algebras and the Perron–Frobenius trace).
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, AMS, 2017, §4.3
  (Doeblin's contraction of the spread under a uniformly minorised stochastic matrix).
-/

public section

open Finset Filter Topology

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {v₀ : V}

/-! ### Doeblin's contraction along the tower -/

section Averaging

variable (G v₀) in
/-- `b` is *space-time harmonic* for the transition weights `P` on the walk-endpoint tower:
`b n u` is the `P`-weighted sum of `b (n + 1)` over the neighbours of `u`. -/
private def IsAveraging (P : V → V → ℝ) (b : ℕ → V → ℝ) : Prop :=
  ∀ n, ∀ u ∈ G.walkEndpoints v₀ n, b n u = ∑ v ∈ G.neighborFinset u, P u v * b (n + 1) v

variable {P : V → V → ℝ} {b : ℕ → V → ℝ}

private theorem IsAveraging.neg (hb : IsAveraging G v₀ P b) : IsAveraging G v₀ P (-b) :=
  fun n u hu ↦ by simp [hb n u hu, sum_neg_distrib]

variable (hP0 : ∀ u v, 0 ≤ P u v) (hP1 : ∀ u, ∑ v ∈ G.neighborFinset u, P u v = 1)
include hP0 hP1

/-- An average is at most the maximum: an upper bound one level up holds one level down. -/
private theorem IsAveraging.le_of_succ (hb : IsAveraging G v₀ P b) {n : ℕ} {S : ℝ}
    (hS : ∀ v ∈ G.walkEndpoints v₀ (n + 1), b (n + 1) v ≤ S) :
    ∀ u ∈ G.walkEndpoints v₀ n, b n u ≤ S := fun u hu ↦ by
  rw [hb n u hu]
  calc ∑ v ∈ G.neighborFinset u, P u v * b (n + 1) v
      ≤ ∑ v ∈ G.neighborFinset u, P u v * S := sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (hS v (neighborFinset_subset_walkEndpoints_succ hu hv)) (hP0 u v)
    _ = S := by rw [← sum_mul, hP1, one_mul]

/-- An upper bound at level `N` holds at every lower level. -/
private theorem IsAveraging.le_of_le (hb : IsAveraging G v₀ P b) {N : ℕ} {S : ℝ}
    (hS : ∀ v ∈ G.walkEndpoints v₀ N, b N v ≤ S) {j : ℕ} (hj : j ≤ N) :
    ∀ u ∈ G.walkEndpoints v₀ j, b j u ≤ S := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i generalizing j with
  | zero => exact hS
  | succ i ih =>
    have hji : j + 1 + i = j + (i + 1) := by omega
    exact hb.le_of_succ hP0 hP1 (ih (j := j + 1) (by rwa [hji]) (by omega))

/-- **One-sided Doeblin bound along a walk.** If `S` bounds `b` at level `n + k` and every
transition weight along edges is at least `η`, then a `k`-step walk from `x` to `y` gives
`η ^ k * (S - b (n + k) y) ≤ S - b n x`. -/
private theorem IsAveraging.pow_mul_sub_le (hb : IsAveraging G v₀ P b) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ u, ∀ v ∈ G.neighborFinset u, η ≤ P u v) {n : ℕ} {x : V}
    (hx : x ∈ G.walkEndpoints v₀ n) {S : ℝ} :
    ∀ k, (∀ v ∈ G.walkEndpoints v₀ (n + k), b (n + k) v ≤ S) →
      ∀ y ∈ G.walkEndpoints x k, η ^ k * (S - b (n + k) y) ≤ S - b n x := by
  intro k
  induction k with
  | zero => intro _ y hy; simp_all
  | succ k ih =>
    intro hS y hy
    obtain ⟨y', hy', hyy'⟩ := exists_mem_walkEndpoints_of_mem_succ hy
    have hy'E := walkEndpoints_subset_walkEndpoints_add hx k hy'
    have hyE := neighborFinset_subset_walkEndpoints_succ hy'E hyy'
    -- The averaging identity at `y'` isolates the term of `y`.
    have hstep : P y' y * (S - b (n + k + 1) y) ≤ S - b (n + k) y' := by
      have hsum : S - b (n + k) y' =
          ∑ z ∈ G.neighborFinset y', P y' z * (S - b (n + k + 1) z) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hP1, one_mul, hb _ _ hy'E]
      rw [hsum]
      exact single_le_sum (f := fun z ↦ P y' z * (S - b (n + k + 1) z))
        (fun z hz ↦ mul_nonneg (hP0 _ _)
          (sub_nonneg.2 (hS z (neighborFinset_subset_walkEndpoints_succ hy'E hz)))) hyy'
    have hSy : 0 ≤ S - b (n + k + 1) y := sub_nonneg.2 (hS y hyE)
    calc η ^ (k + 1) * (S - b (n + (k + 1)) y)
        = η ^ k * (η * (S - b (n + k + 1) y)) := by rw [pow_succ, mul_assoc]; rfl
      _ ≤ η ^ k * (S - b (n + k) y') := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (hη y' y hyy') hSy).trans hstep) (pow_nonneg hη0 k)
      _ ≤ S - b n x := ih (hb.le_of_succ hP0 hP1 hS) y' hy'

variable {η : ℝ} {K : ℕ} (hη0 : 0 < η) (hη1 : η ^ K ≤ 1)
  (hη : ∀ u, ∀ v ∈ G.neighborFinset u, η ≤ P u v)
  (hK : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, G.walkEndpoints v₀ (n + K) ⊆ G.walkEndpoints x K)
  (hne : ∀ n, (G.walkEndpoints v₀ n).Nonempty)
include hη0 hη1 hη hK hne

/-- **Doeblin's contraction.** Under the mixing hypothesis, averaging over `K` steps contracts
the spread of `b` by the factor `1 - η ^ K`. -/
private theorem IsAveraging.sub_le_mul_of_sub_le (hb : IsAveraging G v₀ P b) {n : ℕ} {D : ℝ}
    (hD : ∀ w ∈ G.walkEndpoints v₀ (n + K), ∀ w' ∈ G.walkEndpoints v₀ (n + K),
      b (n + K) w - b (n + K) w' ≤ D) :
    ∀ x ∈ G.walkEndpoints v₀ n, ∀ x' ∈ G.walkEndpoints v₀ n,
      b n x - b n x' ≤ (1 - η ^ K) * D := by
  intro x hx x' hx'
  obtain ⟨wM, hwM, hM⟩ := exists_max_image _ (b (n + K)) (hne (n + K))
  obtain ⟨wm, hwm, hm⟩ := exists_min_image _ (b (n + K)) (hne (n + K))
  have h1 := hb.pow_mul_sub_le hP0 hP1 hη0.le hη hx K hM wM (hK n x hx hwM)
  have h2 := hb.neg.pow_mul_sub_le hP0 hP1 hη0.le hη hx' K
    (S := -b (n + K) wm) (fun w hw ↦ neg_le_neg (hm w hw)) wM (hK n x' hx' hwM)
  simp only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub] at h2
  have h3 := mul_le_mul_of_nonneg_left (hD wM hwM wm hwm) (sub_nonneg.2 hη1)
  nlinarith

/-- A space-time harmonic function of bounded spread is constant on every level of a mixing
tower. -/
private theorem IsAveraging.le_of_mixing (hb : IsAveraging G v₀ P b) {B : ℝ}
    (hB : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, ∀ x' ∈ G.walkEndpoints v₀ n, b n x - b n x' ≤ B)
    {n : ℕ} {x x' : V} (hx : x ∈ G.walkEndpoints v₀ n) (hx' : x' ∈ G.walkEndpoints v₀ n) :
    b n x ≤ b n x' := by
  have hspread : ∀ j n, ∀ x ∈ G.walkEndpoints v₀ n, ∀ x' ∈ G.walkEndpoints v₀ n,
      b n x - b n x' ≤ (1 - η ^ K) ^ j * B := by
    intro j
    induction j with
    | zero => simpa using hB
    | succ j ih =>
      intro n x hx x' hx'
      rw [pow_succ, mul_comm _ (1 - η ^ K), mul_assoc]
      exact hb.sub_le_mul_of_sub_le hP0 hP1 hη0 hη1 hη hK hne (ih (n + K)) x hx x' hx'
  have hlim : Tendsto (fun j : ℕ ↦ (1 - η ^ K) ^ j * B) atTop (𝓝 (0 * B)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hη1)
      (sub_lt_self 1 (pow_pos hη0 K))).mul_const B
  rw [zero_mul] at hlim
  exact sub_nonpos.1 (ge_of_tendsto' hlim fun j ↦ hspread j n x hx x' hx')

end Averaging

/-! ### Uniqueness of nonnegative harmonic weights -/

section Harmonic

variable {μ : V → ℝ} {δ : ℝ} (hμ : ∀ v, 0 < μ v)
  (heig : ∀ v, ∑ u ∈ G.neighborFinset v, μ u = δ * μ v)
  {c : ℕ → V → ℝ} (hc0 : ∀ n, ∀ v ∈ G.walkEndpoints v₀ n, 0 ≤ c n v)
  (hc : ∀ n, ∀ u ∈ G.walkEndpoints v₀ n, c n u = ∑ v ∈ G.neighborFinset u, c (n + 1) v)
  (hc1 : c 0 v₀ = 1)

omit [DecidableEq V] in
include hμ heig in
/-- If the eigenvalue of a positive eigenvector is positive, every vertex has a neighbour. -/
private theorem neighborFinset_nonempty_of_eigen (hδ : 0 < δ) (v : V) :
    (G.neighborFinset v).Nonempty := by
  rw [← ne_empty_iff_nonempty]
  intro h
  have := heig v
  rw [h, sum_empty] at this
  exact (mul_pos hδ (hμ v)).ne' this.symm

include hμ heig hc hc1 in
/-- The eigenvalue is positive, since the normalisation forces `v₀` to have a neighbour. -/
private theorem pos_of_harmonic : 0 < δ := by
  have h1 := hc 0 v₀ (by simp)
  rw [hc1] at h1
  obtain ⟨w, hw⟩ : (G.neighborFinset v₀).Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro h; simp [h] at h1
  have hpos : 0 < ∑ u ∈ G.neighborFinset v₀, μ u := sum_pos (fun u _ ↦ hμ u) ⟨w, hw⟩
  exact pos_of_mul_pos_left (heig v₀ ▸ hpos) (hμ v₀).le

/-- Pushing a function of the endpoint one level down along walk counts. -/
private theorem sum_card_endpointWalk_succ_mul (n : ℕ) (g : V → ℝ) :
    ∑ x ∈ G.walkEndpoints v₀ (n + 1), (Fintype.card (G.EndpointWalk v₀ (n + 1) x) : ℝ) * g x =
      ∑ u ∈ G.walkEndpoints v₀ n,
        (Fintype.card (G.EndpointWalk v₀ n u) : ℝ) * ∑ v ∈ G.neighborFinset u, g v := by
  simp_rw [card_endpointWalk_succ, Nat.cast_sum, sum_mul, mul_sum]
  exact G.sum_walkEndpoints_succ v₀ n (fun x u ↦ (Fintype.card (G.EndpointWalk v₀ n u) : ℝ) * g x)
    fun _ _ hu ↦ by
      have := G.isEmpty_endpointWalk_of_notMem v₀ hu
      simp

include hc hc1 in
/-- Harmonic weights with `c 0 v₀ = 1` are normalised against the walk counts. -/
private theorem sum_card_endpointWalk_mul_harmonic (n : ℕ) :
    ∑ x ∈ G.walkEndpoints v₀ n, (Fintype.card (G.EndpointWalk v₀ n x) : ℝ) * c n x = 1 := by
  induction n with
  | zero => simp [hc1]
  | succ n ih =>
    rw [sum_card_endpointWalk_succ_mul, ← ih]
    exact sum_congr rfl fun u hu ↦ by rw [hc n u hu]

include heig in
/-- The eigenvector against the walk counts. -/
private theorem sum_card_endpointWalk_mul_eigen (n : ℕ) :
    ∑ x ∈ G.walkEndpoints v₀ n, (Fintype.card (G.EndpointWalk v₀ n x) : ℝ) * μ x =
      δ ^ n * μ v₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [sum_card_endpointWalk_succ_mul, heig, mul_left_comm _ δ, ← mul_sum, ih]
    ring

include hc0 hc in
/-- Nonnegative harmonic weights decrease along walks. -/
private theorem harmonic_le_of_mem_walkEndpoints {n : ℕ} {x : V} (hx : x ∈ G.walkEndpoints v₀ n) :
    ∀ k, ∀ y ∈ G.walkEndpoints x k, c (n + k) y ≤ c n x := by
  intro k
  induction k with
  | zero => intro y hy; simp_all
  | succ k ih =>
    intro y hy
    obtain ⟨y', hy', hyy'⟩ := exists_mem_walkEndpoints_of_mem_succ hy
    have hy'E := walkEndpoints_subset_walkEndpoints_add hx k hy'
    calc c (n + (k + 1)) y ≤ ∑ z ∈ G.neighborFinset y', c (n + k + 1) z :=
          single_le_sum (fun z hz ↦ hc0 _ z (neighborFinset_subset_walkEndpoints_succ hy'E hz))
            hyy'
      _ = c (n + k) y' := (hc _ _ hy'E).symm
      _ ≤ c n x := ih y' hy'

include hμ heig hc0 hc hc1 in
/-- Under the mixing hypothesis, harmonic weights `K` levels above `n` are bounded by
`μ vmax / (μ v₀ * δ ^ n)` for any upper bound `μ vmax` of `μ`. -/
private theorem mul_harmonic_le {K : ℕ}
    (hK : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, G.walkEndpoints v₀ (n + K) ⊆ G.walkEndpoints x K)
    {M : ℝ} (hM : ∀ v, μ v ≤ M) {n : ℕ} {w : V} (hw : w ∈ G.walkEndpoints v₀ (n + K)) :
    δ ^ n * μ v₀ * c (n + K) w ≤ M := by
  -- `c (n + K) w` is at most every weight at level `n`, and these are normalised.
  set W := ∑ x ∈ G.walkEndpoints v₀ n, (Fintype.card (G.EndpointWalk v₀ n x) : ℝ)
  have hW : δ ^ n * μ v₀ ≤ W * M := by
    rw [← sum_card_endpointWalk_mul_eigen heig, sum_mul]
    exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hM x) (Nat.cast_nonneg _)
  have hcW : c (n + K) w * W ≤ 1 := by
    rw [← sum_card_endpointWalk_mul_harmonic hc hc1 n, mul_sum]
    exact sum_le_sum fun x hx ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (harmonic_le_of_mem_walkEndpoints hc0 hc hx K w (hK n x hx hw)) (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hW (hc0 _ w hw), (hμ v₀).trans_le (hM v₀)]

include hμ hc in
/-- The rescaled weights `δ ^ n * c n u / μ u` average the next level for the stochastic weights
`μ v / (δ * μ u)`. -/
private theorem isAveraging_rescale (hδ : 0 < δ) :
    IsAveraging G v₀ (fun u v ↦ μ v / (δ * μ u)) (fun n u ↦ δ ^ n * c n u / μ u) :=
  fun n u hu ↦ by
    simp only [hc n u hu, mul_sum, sum_div]
    refine sum_congr rfl fun w _ ↦ ?_
    have := (hμ u).ne'
    have := (hμ w).ne'
    field_simp
    ring

include hμ heig hc0 hc hc1 in
/-- Under the mixing hypothesis the rescaled weights are uniformly bounded. -/
private theorem rescale_le (hδ : 0 < δ) {K : ℕ}
    (hK : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, G.walkEndpoints v₀ (n + K) ⊆ G.walkEndpoints x K)
    {vmin vmax : V} (hvmin : ∀ v, μ vmin ≤ μ v) (hvmax : ∀ v, μ v ≤ μ vmax) {n : ℕ} {w : V}
    (hw : w ∈ G.walkEndpoints v₀ n) :
    δ ^ n * c n w / μ w ≤ δ ^ K * μ vmax / (μ v₀ * μ vmin) := by
  have hbK : ∀ n, ∀ w ∈ G.walkEndpoints v₀ (n + K), δ ^ (n + K) * c (n + K) w / μ w ≤
      δ ^ K * μ vmax / (μ v₀ * μ vmin) := fun n w hw ↦ by
    have hkey := mul_harmonic_le hμ heig hc0 hc hc1 hK hvmax hw
    rw [div_le_div_iff₀ (hμ w) (mul_pos (hμ v₀) (hμ vmin)), pow_add]
    have h1 := mul_le_mul_of_nonneg_left hkey (mul_nonneg (pow_nonneg hδ.le K) (hμ vmin).le)
    have h2 := mul_le_mul_of_nonneg_left (hvmin w)
      (mul_nonneg (pow_nonneg hδ.le K) (hμ vmax).le)
    linarith
  rcases le_or_gt K n with hKn | hnK
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hKn
    exact hbK j w hw
  · have hP1 (u : V) : ∑ v ∈ G.neighborFinset u, μ v / (δ * μ u) = 1 := by
      rw [← sum_div, heig, div_self (mul_pos hδ (hμ u)).ne']
    exact (isAveraging_rescale hμ hc hδ).le_of_le
      (fun u v ↦ div_nonneg (hμ v).le (mul_pos hδ (hμ u)).le) hP1 (by simpa using hbK 0) hnK.le
      w hw

variable [Finite V]

include hμ heig hc0 hc hc1 in
/-- Under the mixing hypothesis the rescaled weights are constant, equal to `(μ v₀)⁻¹`. -/
private theorem rescale_eq (hδ : 0 < δ) {K : ℕ}
    (hK : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, G.walkEndpoints v₀ (n + K) ⊆ G.walkEndpoints x K)
    {n : ℕ} {v : V} (hv : v ∈ G.walkEndpoints v₀ n) :
    δ ^ n * c n v / μ v = (μ v₀)⁻¹ := by
  have := Fintype.ofFinite V
  have hne : ∀ n, (G.walkEndpoints v₀ n).Nonempty := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨w, hw⟩ := neighborFinset_nonempty_of_eigen hμ heig hδ u
      exact ⟨w, neighborFinset_subset_walkEndpoints_succ hu hw⟩
  obtain ⟨vmin, -, hvmin⟩ := exists_min_image univ μ ⟨v₀, mem_univ _⟩
  obtain ⟨vmax, -, hvmax⟩ := exists_max_image univ μ ⟨v₀, mem_univ _⟩
  set b : ℕ → V → ℝ := fun n u ↦ δ ^ n * c n u / μ u
  set P : V → V → ℝ := fun u v ↦ μ v / (δ * μ u)
  have hb : IsAveraging G v₀ P b := isAveraging_rescale hμ hc hδ
  have hP0 : ∀ u v, 0 ≤ P u v := fun u v ↦ div_nonneg (hμ v).le (mul_pos hδ (hμ u)).le
  have hP1 : ∀ u, ∑ v ∈ G.neighborFinset u, P u v = 1 := fun u ↦ by
    rw [← sum_div, heig, div_self (mul_pos hδ (hμ u)).ne']
  -- Every transition weight is at least `η = μ vmin / (δ * μ vmax)`.
  have hη : ∀ u, ∀ w ∈ G.neighborFinset u, μ vmin / (δ * μ vmax) ≤ P u w := fun u w _ ↦
    div_le_div₀ (hμ w).le (hvmin w (mem_univ _)) (mul_pos hδ (hμ u))
      (mul_le_mul_of_nonneg_left (hvmax u (mem_univ _)) hδ.le)
  have hη0 : 0 < μ vmin / (δ * μ vmax) := div_pos (hμ vmin) (mul_pos hδ (hμ vmax))
  have hη1 : (μ vmin / (δ * μ vmax)) ^ K ≤ 1 := by
    obtain ⟨w, hw⟩ := neighborFinset_nonempty_of_eigen hμ heig hδ v₀
    refine pow_le_one₀ hη0.le ((hη v₀ w hw).trans ?_)
    rw [← hP1 v₀]
    exact single_le_sum (fun z _ ↦ hP0 v₀ z) hw
  -- `b` is nonnegative and bounded, so it is constant on every level.
  have hB : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, ∀ x' ∈ G.walkEndpoints v₀ n,
      b n x - b n x' ≤ δ ^ K * μ vmax / (μ v₀ * μ vmin) := fun n x hx x' hx' ↦
    sub_le_self_iff _ |>.2 (div_nonneg (mul_nonneg (pow_nonneg hδ.le n) (hc0 n x' hx'))
      (hμ x').le) |>.trans' (sub_le_sub_right (rescale_le hμ heig hc0 hc hc1 hδ hK
        (fun v ↦ hvmin v (mem_univ _)) (fun v ↦ hvmax v (mem_univ _)) hx) _)
  have hconst : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, ∀ x' ∈ G.walkEndpoints v₀ n, b n x = b n x' :=
    fun n x hx x' hx' ↦ le_antisymm (hb.le_of_mixing hP0 hP1 hη0 hη1 hη hK hne hB hx hx')
      (hb.le_of_mixing hP0 hP1 hη0 hη1 hη hK hne hB hx' hx)
  -- The constant value of `b n` is `b 0 v₀ = 1 / μ v₀` at every level.
  induction n generalizing v with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨u, hu, -⟩ := exists_mem_walkEndpoints_of_mem_succ hv
    change b (n + 1) v = _
    rw [← ih hu, show δ ^ n * c n u / μ u = b n u from rfl, hb n u hu, sum_congr rfl fun w hw ↦ by
      rw [hconst _ w (neighborFinset_subset_walkEndpoints_succ hu hw) v hv], ← sum_mul, hP1,
      one_mul]

include hμ heig hc0 hc hc1 in
/-- **Uniqueness of nonnegative harmonic weights on the walk-endpoint tower.** Let `μ` be a
positive eigenvector, with eigenvalue `δ`, of the adjacency operator of a finite graph, and
suppose that from every `n`-step endpoint of `v₀`, walks with `K` steps reach every
`(n + K)`-step endpoint. If the weights `c n v ≥ 0` on the `n`-step endpoints satisfy
`c n u = ∑_{v ∼ u} c (n + 1) v` and `c 0 v₀ = 1`, then `c n v = μ v / (μ v₀ * δ ^ n)`. -/
theorem eq_div_mul_pow_of_harmonic (K : ℕ)
    (hK : ∀ n, ∀ x ∈ G.walkEndpoints v₀ n, G.walkEndpoints v₀ (n + K) ⊆ G.walkEndpoints x K)
    {n : ℕ} {v : V} (hv : v ∈ G.walkEndpoints v₀ n) :
    c n v = μ v / (μ v₀ * δ ^ n) := by
  have hδ : 0 < δ := pos_of_harmonic hμ heig hc hc1
  have h := rescale_eq hμ heig hc0 hc hc1 hδ hK hv
  rw [div_eq_iff (hμ v).ne'] at h
  rw [eq_div_iff (mul_pos (hμ v₀) (pow_pos hδ n)).ne']
  calc c n v * (μ v₀ * δ ^ n) = μ v₀ * (δ ^ n * c n v) := by ring
    _ = μ v := by rw [h, ← mul_assoc, mul_inv_cancel₀ (hμ v₀).ne', one_mul]

end Harmonic

end SimpleGraph
