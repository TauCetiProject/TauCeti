/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.EquilibriumState
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Specification
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Unique
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.Dynamics.Expansive.FiniteWindow
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.Dynamics.TopologicalEntropy.Separated

/-!
# Ergodicity of Gibbs measures and Bowen's uniqueness theorem under weak specification

Let `T` be an expansive homeomorphism (or a continuous positively expansive map) of a compact
metric space with weak specification, and let `μ` be a finite invariant Gibbs measure for a
potential `φ`. Weak specification glues any two points from maximal `(n, r)`-separated covers of
`T^[m] ⁻¹' F₁` and `T^[m] ⁻¹' F₂` with a gap `g ≤ τ`. For each fixed `g`, the Bowen balls of
radius `r / 4` around the glued orbits are pairwise disjoint inside
`T^[m] ⁻¹' (O₁ ∩ T^[n + g] ⁻¹' O₂)`. Combining the Gibbs lower bound on those balls with the Gibbs
upper bound on the covers gives a uniform constant `c > 0` with
`c * μ.real F₁ * μ.real F₂ ≤ μ.real (O₁ ∩ T^[n + g] ⁻¹' O₂)` for some `g ≤ τ`. By
`MeasureTheory.MeasurePreserving.ergodic_of_exists_mul_le_measureReal_inter`, `μ` is ergodic.

Combining ergodicity with the existence of an invariant Gibbs equilibrium state
(`TauCeti.IsExpansive.exists_isGibbsMeasure_isEquilibriumState`) and the uniqueness of an ergodic
invariant Gibbs measure (`TauCeti.IsGibbsMeasure.existsUnique_isEquilibriumState`) yields Bowen's
uniqueness theorem under weak specification: every continuous potential with the Bowen property has
a unique equilibrium state, characterized as its unique invariant Gibbs probability (hence ergodic
and positive on nonempty open sets).

## Main results

* `TauCeti.IsGibbsMeasure.ergodic`: every finite invariant Gibbs measure of an expansive
  homeomorphism with weak specification is ergodic.
* `TauCeti.IsGibbsMeasure.ergodic_of_isPositivelyExpansive`: the one-sided form for positively
  expansive continuous maps.
* `TauCeti.IsExpansive.existsUnique_isEquilibriumState_of_hasWeakSpecification`: Bowen's uniqueness
  theorem for expansive homeomorphisms with weak specification.
* `TauCeti.IsExpansive.isEquilibriumState_iff_isGibbsMeasure`: under these hypotheses, the
  equilibrium states are precisely the invariant Gibbs probabilities.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974),
  193–202.
* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Math. 470, Springer, 1975, Theorem 1.22.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Theorem 5.5 and Proposition 6.16.
-/

public section

open Dynamics Function MeasureTheory Set

namespace TauCeti

variable {X : Type*}

/-- Lower bound on the normalized exponential weight of an orbit `z` that follows `x` for `n`
steps, takes a gap of length `g ≤ τ`, and then follows `y` for `n` steps. -/
private theorem birkhoffSum_glued_lower_bound [PseudoMetricSpace X] {T : X → X} {φ : X → ℝ}
    {r K_B M P : ℝ} {n g τ : ℕ} {x y z : X} (hg : g ≤ τ) (hM₀ : 0 ≤ M) (hM : ∀ w, 0 ≤ φ w + M)
    (hB : ∀ (k : ℕ) (a b : X), (∀ j < k, dist (T^[j] a) (T^[j] b) ≤ r / 4) →
      |birkhoffSum T φ k a - birkhoffSum T φ k b| ≤ K_B)
    (hzx : ∀ i < n, dist (T^[i] z) (T^[i] x) < r / 4)
    (hzy : ∀ i < n, dist (T^[i] (T^[n + g] z)) (T^[i] y) < r / 4) :
    Real.exp (-(2 * K_B + τ * (|P| + M))) *
        (Real.exp (-(n * P) + birkhoffSum T φ n x) * Real.exp (-(n * P) + birkhoffSum T φ n y)) ≤
      Real.exp (-((n + g + n : ℕ) * P) + birkhoffSum T φ (n + g + n) z) := by
  have h₁ := (abs_le.1 (hB n z x fun i hi ↦ (hzx i hi).le)).1
  have h₂ := (abs_le.1 (hB n (T^[n + g] z) y fun i hi ↦ (hzy i hi).le)).1
  have hgap : -((g : ℝ) * M) ≤ birkhoffSum T φ g (T^[n] z) := by
    simpa using nsmul_le_birkhoffSum (f := T) (fun w ↦ neg_le_iff_add_nonneg.2 (hM w)) g (T^[n] z)
  have hsplit : birkhoffSum T φ (n + g + n) z =
      birkhoffSum T φ n z + birkhoffSum T φ g (T^[n] z) + birkhoffSum T φ n (T^[n + g] z) := by
    rw [birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
  have hgp : (g : ℝ) * P ≤ (τ : ℝ) * |P| := by
    calc (g : ℝ) * P ≤ (g : ℝ) * |P| :=
          mul_le_mul_of_nonneg_left (le_abs_self P) (Nat.cast_nonneg g)
      _ ≤ (τ : ℝ) * |P| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hg) (abs_nonneg P)
  have hgm : (g : ℝ) * M ≤ (τ : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hg) hM₀
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [hsplit]
  push_cast
  linarith

/-- For fixed `g`, the Bowen balls of radius `r / 4` around orbits glued from `(n, r)`-separated
sets `E₁`, `E₂` lie inside `T^[m] ⁻¹' (O₁ ∩ T^[n + g] ⁻¹' O₂)` and are pairwise disjoint. -/
private theorem glued_balls_subset_and_disjoint [PseudoMetricSpace X] {T : X → X}
    {r : ℝ} {O₁ O₂ : Set X} {m n : ℕ} {E₁ E₂ : Finset X}
    (hE₁ : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E₁ : Set X))
    (hE₂ : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E₂ : Set X))
    (hw₁ : ∀ x ∈ E₁, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) < r / 2) → y ∈ T^[m] ⁻¹' O₁)
    (hw₂ : ∀ x ∈ E₂, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) < r / 2) → y ∈ T^[m] ⁻¹' O₂)
    {z : X × X → X} {g : X × X → ℕ}
    (hzx : ∀ q, ∀ i < n, dist (T^[i] (z q)) (T^[i] q.1) < r / 4)
    (hzy : ∀ q, ∀ i < n, dist (T^[i] (T^[n + g q] (z q))) (T^[i] q.2) < r / 4) :
    let B (q : X × X) : Set X :=
      (dynEntourage T {p | dist p.1 p.2 < r / 4} (n + g q + n)).ball (z q)
    (∀ q ∈ E₁ ×ˢ E₂, B q ⊆ T^[m] ⁻¹' (O₁ ∩ T^[n + g q] ⁻¹' O₂)) ∧
    ∀ i : ℕ, ((E₁ ×ˢ E₂).filter (fun q ↦ g q = i) : Set (X × X)).PairwiseDisjoint B := by
  intro B
  have hleft (q : X × X) {w : X} (hw : w ∈ B q) {j : ℕ} (hj : j < n) :
      dist (T^[j] w) (T^[j] q.1) < r / 2 := by
    have h := (mem_ball_dynEntourage.1 hw) j (by omega)
    rw [SetRel.mem_ball, mem_ofPred_eq] at h
    dsimp only at h
    linarith [dist_triangle (T^[j] w) (T^[j] (z q)) (T^[j] q.1), hzx q j hj]
  have hright (q : X × X) {w : X} (hw : w ∈ B q) {j : ℕ} (hj : j < n) :
      dist (T^[j] (T^[n + g q] w)) (T^[j] q.2) < r / 2 := by
    have h := (mem_ball_dynEntourage.1 hw) (j + (n + g q)) (by omega)
    rw [SetRel.mem_ball, mem_ofPred_eq, iterate_add_apply T j, iterate_add_apply T j] at h
    dsimp only at h
    linarith [dist_triangle (T^[j] (T^[n + g q] w)) (T^[j] (T^[n + g q] (z q))) (T^[j] q.2),
      hzy q j hj]
  refine ⟨fun q hq w hw ↦ ?_, fun i q hq q' hq' hne ↦ Set.disjoint_left.2 fun w hw hw' ↦ ?_⟩
  · obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.1 hq
    refine ⟨hw₁ q.1 hq₁ w fun j hj ↦ hleft q hw hj, ?_⟩
    have h₂ := hw₂ q.2 hq₂ (T^[n + g q] w) fun j hj ↦ hright q hw hj
    simp only [Set.mem_preimage] at h₂ ⊢
    rwa [← iterate_add_apply, add_comm (n + g q) m, iterate_add_apply]
  · obtain ⟨hq, hgi⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    obtain ⟨hq', hg'i⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq')
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.1 hq
    obtain ⟨hq'₁, hq'₂⟩ := Finset.mem_product.1 hq'
    by_cases h1 : q.1 = q'.1
    · refine hE₂ hq₂ hq'₂ (fun h2 ↦ hne (Prod.ext h1 h2)) (mem_dynEntourage.2 fun j hj ↦ ?_)
      have a := hright q hw hj
      have b := hright q' hw' hj
      rw [hgi] at a; rw [hg'i] at b
      dsimp only [mem_ofPred_eq]
      linarith [dist_triangle_left (T^[j] q.2) (T^[j] q'.2) (T^[j] (T^[n + i] w))]
    · refine hE₁ hq₁ hq'₁ h1 (mem_dynEntourage.2 fun j hj ↦ ?_)
      dsimp only [mem_ofPred_eq]
      linarith [dist_triangle_left (T^[j] q.1) (T^[j] q'.1) (T^[j] w),
        hleft q hw hj, hleft q' hw' hj]

/-- Summing the Gibbs lower bound over pairs from two `(n, r)`-separated sets, grouped by the
gluing gap `g ≤ τ`, bounds the product of their weights by the sum of return-intersection masses. -/
private theorem sum_measureReal_inter_ge_of_separated [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} {φ : X → ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {r K₁ K_B M : ℝ} {τ m n : ℕ} (hK₁ : 1 ≤ K₁) (hM₀ : 0 ≤ M) (hM : ∀ w, 0 ≤ φ w + M)
    (hG₁ : ∀ x, ∀ k : ℕ, 1 ≤ k →
      K₁⁻¹ * Real.exp (-(k * (topologicalPressure T φ).toReal) + birkhoffSum T φ k x) ≤
        μ.real ((dynEntourage T {p | dist p.1 p.2 < r / 4} k).ball x))
    (hB : ∀ (k : ℕ) (a b : X), (∀ j < k, dist (T^[j] a) (T^[j] b) ≤ r / 4) →
      |birkhoffSum T φ k a - birkhoffSum T φ k b| ≤ K_B)
    (hτ : ∀ (x y : X) (n : ℕ), ∃ (z : X) (g : ℕ), g ≤ τ ∧
      (∀ i < n, dist (T^[i] z) (T^[i] x) < r / 4) ∧
      ∀ i < n, dist (T^[i] (T^[n + g] z)) (T^[i] y) < r / 4)
    {O₁ O₂ : Set X} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hn : 1 ≤ n)
    {E₁ E₂ : Finset X}
    (hE₁ : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E₁ : Set X))
    (hE₂ : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E₂ : Set X))
    (hw₁ : ∀ x ∈ E₁, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) < r / 2) → y ∈ T^[m] ⁻¹' O₁)
    (hw₂ : ∀ x ∈ E₂, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) < r / 2) → y ∈ T^[m] ⁻¹' O₂) :
    (K₁ * Real.exp (2 * K_B + τ * (|(topologicalPressure T φ).toReal| + M)))⁻¹ *
      ((∑ x ∈ E₁, Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x)) *
       (∑ y ∈ E₂, Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n y))) ≤
      ∑ g ∈ Finset.range (τ + 1), μ.real (O₁ ∩ T^[n + g] ⁻¹' O₂) := by
  classical
  set P := (topologicalPressure T φ).toReal
  let W (x : X) : ℝ := Real.exp (-(n * P) + birkhoffSum T φ n x)
  choose z g hg hzx hzy using fun q : X × X ↦ hτ q.1 q.2 n
  let B (q : X × X) : Set X :=
    (dynEntourage T {p | dist p.1 p.2 < r / 4} (n + g q + n)).ball (z q)
  obtain ⟨hBsub, hBdisj⟩ := glued_balls_subset_and_disjoint hE₁ hE₂ hw₁ hw₂ hzx hzy
  have hBmeas (q : X × X) : MeasurableSet (B q) :=
    (isOpen_dynEntourage_dist_lt_ball hT (r / 4) (n + g q + n) (z q)).measurableSet
  have hfiber (i : ℕ) :
      ∑ q ∈ (E₁ ×ˢ E₂).filter (fun q ↦ g q = i), μ.real (B q) ≤
        μ.real (O₁ ∩ T^[n + i] ⁻¹' O₂) := by
    rw [← measureReal_biUnion_finset (hBdisj i) fun q _ ↦ hBmeas q]
    have hsub : (⋃ q ∈ (E₁ ×ˢ E₂).filter (fun q ↦ g q = i), B q) ⊆
        T^[m] ⁻¹' (O₁ ∩ T^[n + i] ⁻¹' O₂) :=
      iUnion₂_subset fun q hq ↦ by
        obtain ⟨hqE, hgi⟩ := Finset.mem_filter.1 hq
        exact hgi ▸ hBsub q hqE
    have hOmeas : MeasurableSet (O₁ ∩ T^[n + i] ⁻¹' O₂) :=
      hO₁.measurableSet.inter ((hμT.iterate (n + i)).measurable hO₂.measurableSet)
    exact (measureReal_mono hsub).trans_eq
      ((hμT.iterate m).measureReal_preimage hOmeas.nullMeasurableSet)
  have hpair (q : X × X) :
      (K₁ * Real.exp (2 * K_B + τ * (|P| + M)))⁻¹ * (W q.1 * W q.2) ≤ μ.real (B q) := by
    have hglued := birkhoffSum_glued_lower_bound (hg q) hM₀ hM hB (hzx q) (hzy q) (P := P)
    have hlow := hG₁ (z q) (n + g q + n) (by omega)
    calc (K₁ * Real.exp (2 * K_B + τ * (|P| + M)))⁻¹ * (W q.1 * W q.2)
        = K₁⁻¹ * (Real.exp (-(2 * K_B + τ * (|P| + M))) * (W q.1 * W q.2)) := by
          rw [mul_inv, Real.exp_neg, mul_assoc]
      _ ≤ K₁⁻¹ * Real.exp (-((n + g q + n : ℕ) * P) + birkhoffSum T φ (n + g q + n) (z q)) :=
          mul_le_mul_of_nonneg_left hglued (inv_pos.2 (one_pos.trans_le hK₁)).le
      _ ≤ μ.real (B q) := hlow
  calc (K₁ * Real.exp (2 * K_B + τ * (|P| + M)))⁻¹ * ((∑ x ∈ E₁, W x) * (∑ y ∈ E₂, W y))
      = ∑ q ∈ E₁ ×ˢ E₂, (K₁ * Real.exp (2 * K_B + τ * (|P| + M)))⁻¹ * (W q.1 * W q.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        simp only [Finset.mul_sum]
    _ ≤ ∑ q ∈ E₁ ×ˢ E₂, μ.real (B q) := Finset.sum_le_sum fun q _ ↦ hpair q
    _ = ∑ i ∈ Finset.range (τ + 1),
          ∑ q ∈ (E₁ ×ˢ E₂).filter (fun q ↦ g q = i), μ.real (B q) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun q _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hg q))) _).symm
    _ ≤ ∑ i ∈ Finset.range (τ + 1), μ.real (O₁ ∩ T^[n + i] ⁻¹' O₂) :=
        Finset.sum_le_sum fun i _ ↦ hfiber i

/-- Upper bound on the mass of a closed set `F` from a dynamical `(n, r)`-cover `E` of `T^[m] ⁻¹' F`
and a Gibbs upper bound at scale `2 * r`. -/
private theorem measureReal_le_of_isDynCoverOf [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} {φ : X → ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hμT : MeasurePreserving T μ μ) {r K₂ P : ℝ} {m n : ℕ} (hr : 0 < r)
    (hG₂ : ∀ x, μ.real ((dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball x) ≤
      K₂ * Real.exp (-(n * P) + birkhoffSum T φ n x))
    {F : Set X} (hFc : IsClosed F) {E : Finset X}
    (hEcov : IsDynCoverOf T (T^[m] ⁻¹' F) {p | dist p.1 p.2 ≤ r} n (E : Set X)) :
    μ.real F ≤ K₂ * ∑ x ∈ E, Real.exp (-(n * P) + birkhoffSum T φ n x) := by
  rw [← (hμT.iterate m).measureReal_preimage hFc.measurableSet.nullMeasurableSet]
  have hsub : T^[m] ⁻¹' F ⊆ ⋃ x ∈ E, (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball x :=
    fun y hy ↦ by
      obtain ⟨x, hxE, hxy⟩ := hEcov hy
      refine mem_iUnion₂.2 ⟨x, hxE, mem_ball_dynEntourage.2 fun j hj ↦ ?_⟩
      have hxyj := (mem_dynEntourage.1 hxy) j hj
      rw [SetRel.mem_ball, mem_ofPred_eq]
      dsimp only [mem_ofPred_eq] at hxyj ⊢
      linarith
  calc μ.real (T^[m] ⁻¹' F)
      ≤ ∑ x ∈ E, μ.real ((dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball x) :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ x ∈ E, K₂ * Real.exp (-(n * P) + birkhoffSum T φ n x) :=
        Finset.sum_le_sum fun x _ ↦ hG₂ x
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Pigeonhole step: from maximal `(n, r)`-separated covers of `T^[m] ⁻¹' F₁` and `T^[m] ⁻¹' F₂`,
some gap `g ≤ τ` achieves the uniform lower bound on `μ.real (O₁ ∩ T^[n + g] ⁻¹' O₂)`. -/
private theorem exists_mul_le_measureReal_inter_of_covers [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {T : X → X} {φ : X → ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : Continuous T) (hμT : MeasurePreserving T μ μ)
    {r K₁ K₂ K_B M : ℝ} {τ m n : ℕ} (hr : 0 < r) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hM₀ : 0 ≤ M)
    (hM : ∀ w, 0 ≤ φ w + M)
    (hG₁ : ∀ x, ∀ k : ℕ, 1 ≤ k →
      K₁⁻¹ * Real.exp (-(k * (topologicalPressure T φ).toReal) + birkhoffSum T φ k x) ≤
        μ.real ((dynEntourage T {p | dist p.1 p.2 < r / 4} k).ball x))
    (hG₂ : ∀ x, μ.real ((dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball x) ≤
      K₂ * Real.exp (-(n * (topologicalPressure T φ).toReal) + birkhoffSum T φ n x))
    (hB : ∀ (k : ℕ) (a b : X), (∀ j < k, dist (T^[j] a) (T^[j] b) ≤ r / 4) →
      |birkhoffSum T φ k a - birkhoffSum T φ k b| ≤ K_B)
    (hτ : ∀ (x y : X) (n : ℕ), ∃ (z : X) (g : ℕ), g ≤ τ ∧
      (∀ i < n, dist (T^[i] z) (T^[i] x) < r / 4) ∧
      ∀ i < n, dist (T^[i] (T^[n + g] z)) (T^[i] y) < r / 4)
    {F₁ F₂ O₁ O₂ : Set X} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂)
    (hn : 1 ≤ n)
    (hw₁ : ∀ x ∈ T^[m] ⁻¹' F₁, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) < r / 2) → y ∈ T^[m] ⁻¹' O₁)
    (hw₂ : ∀ x ∈ T^[m] ⁻¹' F₂, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) < r / 2) →
      y ∈ T^[m] ⁻¹' O₂) :
    ∃ k : ℕ, (K₁ * K₂ * K₂ * (τ + 1 : ℕ) *
        Real.exp (2 * K_B + τ * (|(topologicalPressure T φ).toReal| + M)))⁻¹ *
      μ.real F₁ * μ.real F₂ ≤ μ.real (O₁ ∩ T^[k] ⁻¹' O₂) := by
  set P := (topologicalPressure T φ).toReal
  set c := (K₁ * K₂ * K₂ * (τ + 1 : ℕ) * Real.exp (2 * K_B + τ * (|P| + M)))⁻¹
  have hsymm : SetRel.IsSymm {p : X × X | dist p.1 p.2 ≤ r} :=
    ⟨fun _ _ h ↦ by simpa [dist_comm] using h⟩
  have hU : {p : X × X | dist p.1 p.2 ≤ r} ∈ uniformity X :=
    Metric.uniformity_basis_dist_le.mem_of_mem hr
  obtain ⟨E₁, hE₁sub, hE₁sep, hE₁cov⟩ := exists_isSeparated_isDynCoverOf_subset isCompact_univ
    (mapsTo_univ T univ) (subset_univ _) hU n (A := T^[m] ⁻¹' F₁)
  obtain ⟨E₂, hE₂sub, hE₂sep, hE₂cov⟩ := exists_isSeparated_isDynCoverOf_subset isCompact_univ
    (mapsTo_univ T univ) (subset_univ _) hU n (A := T^[m] ⁻¹' F₂)
  have h₁ := measureReal_le_of_isDynCoverOf hμT hr hG₂ hF₁ hE₁cov
  have h₂ := measureReal_le_of_isDynCoverOf hμT hr hG₂ hF₂ hE₂cov
  have hsum := sum_measureReal_inter_ge_of_separated hT hμT hK₁ hM₀ hM hG₁ hB hτ hO₁ hO₂ hn
    hE₁sep hE₂sep (fun x hx ↦ hw₁ x (hE₁sub hx)) (fun x hx ↦ hw₂ x (hE₂sub hx))
  have hm : μ.real F₁ * μ.real F₂ ≤ K₂ * K₂ *
      ((∑ x ∈ E₁, Real.exp (-(n * P) + birkhoffSum T φ n x)) *
       (∑ y ∈ E₂, Real.exp (-(n * P) + birkhoffSum T φ n y))) :=
    (mul_le_mul h₁ h₂ measureReal_nonneg (measureReal_nonneg.trans h₁)).trans_eq (by ring)
  have hc' : ((τ + 1 : ℕ) : ℝ) * c * (K₂ * K₂) =
      (K₁ * Real.exp (2 * K_B + τ * (|P| + M)))⁻¹ := by
    have hτpos : ((τ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero τ)
    have hK₂ne : K₂ ≠ 0 := (one_pos.trans_le hK₂).ne'
    simp only [c]
    field_simp
  have hprod : ((τ + 1 : ℕ) : ℝ) * (c * μ.real F₁ * μ.real F₂) ≤
      ∑ g ∈ Finset.range (τ + 1), μ.real (O₁ ∩ T^[n + g] ⁻¹' O₂) := by
    calc ((τ + 1 : ℕ) : ℝ) * (c * μ.real F₁ * μ.real F₂)
        = ((τ + 1 : ℕ) : ℝ) * c * (μ.real F₁ * μ.real F₂) := by ring
      _ ≤ ((τ + 1 : ℕ) : ℝ) * c * (K₂ * K₂ * _) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [← mul_assoc, hc']
      _ ≤ _ := hsum
  by_contra! hlt
  have hstrict : ∑ g ∈ Finset.range (τ + 1), μ.real (O₁ ∩ T^[n + g] ⁻¹' O₂) <
      ∑ _g ∈ Finset.range (τ + 1), (c * μ.real F₁ * μ.real F₂) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero τ))
      fun g _ ↦ hlt (n + g)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
  exact (hstrict.trans_le hprod).false

/-- Ergodicity of a finite invariant Gibbs measure from weak specification and a finite-window
inclusion property separating closed sets from open supersets. -/
private theorem ergodic_of_window [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {T : X → X} {φ : X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : IsGibbsMeasure T φ μ) (hT : Continuous T) (hspec : HasWeakSpecification T)
    (hμT : MeasurePreserving T μ μ) {δ : ℝ} (hδ : 0 < δ)
    (hwin : ∀ {F₁ F₂ O₁ O₂ : Set X}, IsClosed F₁ → IsClosed F₂ → IsOpen O₁ → IsOpen O₂ →
      F₁ ⊆ O₁ → F₂ ⊆ O₂ →
      ∃ m n : ℕ, 1 ≤ n ∧
        (∀ x ∈ T^[m] ⁻¹' F₁, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) ≤ δ) → y ∈ T^[m] ⁻¹' O₁) ∧
        (∀ x ∈ T^[m] ⁻¹' F₂, ∀ y, (∀ k < n, dist (T^[k] y) (T^[k] x) ≤ δ) → y ∈ T^[m] ⁻¹' O₂)) :
    Ergodic T μ := by
  obtain ⟨ε₀, hε₀, hG⟩ := isGibbsMeasure_iff_le.1 hμ
  obtain ⟨ε₁, hε₁, K_B, -, hB⟩ := hasBowenProperty_iff.1 hμ.hasBowenProperty
  obtain ⟨M₀, hM₀⟩ := hμ.bddBelow_range
  set M := max (-M₀) 0
  have hM (w : X) : 0 ≤ φ w + M := by
    have : M₀ ≤ φ w := hM₀ ⟨w, rfl⟩
    have : -M₀ ≤ M := le_max_left _ _
    linarith
  set r := min (ε₀ / 2) (min δ ε₁)
  have hr : 0 < r := lt_min (half_pos hε₀) (lt_min hδ hε₁)
  have hrε₀ : r ≤ ε₀ / 2 := min_le_left _ _
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hrε₁ : r ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₁, hK₁, hG₁⟩ := hG (r / 4) (by positivity) (by linarith)
  obtain ⟨K₂, hK₂, hG₂⟩ := hG (2 * r) (by positivity) (by linarith)
  obtain ⟨τ, hτ₃⟩ := hspec.exists_shadow_three (show 0 < r / 4 by positivity)
  have hτ (x y : X) (n : ℕ) : ∃ (z : X) (g : ℕ), g ≤ τ ∧
      (∀ i < n, dist (T^[i] z) (T^[i] x) < r / 4) ∧
      ∀ i < n, dist (T^[i] (T^[n + g] z)) (T^[i] y) < r / 4 := by
    obtain ⟨z, g, -, hg, -, hzx, hzy, -⟩ := hτ₃ x y x n n 0
    exact ⟨z, g, hg, hzx, hzy⟩
  set c := (K₁ * K₂ * K₂ * (τ + 1 : ℕ) *
    Real.exp (2 * K_B + τ * (|(topologicalPressure T φ).toReal| + M)))⁻¹
  refine hμT.ergodic_of_exists_mul_le_measureReal_inter (c := c) (by positivity)
    fun F₁ F₂ O₁ O₂ hF₁ hF₂ hO₁ hO₂ hFO₁ hFO₂ ↦ ?_
  obtain ⟨m, n, hn, hw₁, hw₂⟩ := hwin hF₁ hF₂ hO₁ hO₂ hFO₁ hFO₂
  exact exists_mul_le_measureReal_inter_of_covers hT hμT hr hK₁ hK₂ (le_max_right _ _) hM
    (fun x k hk ↦ (hG₁ x k hk).1) (fun x ↦ (hG₂ x n hn).2)
    (fun k a b hab ↦ hB k fun j hj ↦ (hab j hj).trans (by linarith))
    hτ hF₁ hF₂ hO₁ hO₂ hn
    (fun x hx y hy ↦ hw₁ x hx y fun k hk ↦ (hy k hk).le.trans (by linarith))
    (fun x hx y hy ↦ hw₂ x hx y fun k hk ↦ (hy k hk).le.trans (by linarith))

/-- **Ergodicity of Gibbs measures under weak specification.** Let `T` be an expansive
homeomorphism of a compact pseudometric space, given as a continuous permutation with continuous
inverse, with weak specification. Every finite invariant Gibbs measure for `T` is ergodic. -/
theorem IsGibbsMeasure.ergodic {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : Equiv.Perm X} {φ : X → ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (hspec : HasWeakSpecification T) (hμT : MeasurePreserving T μ μ) :
    Ergodic T μ := by
  refine ergodic_of_window hμ hT hspec hμT hδ fun {F₁ F₂ O₁ O₂} hF₁ hF₂ hO₁ hO₂ hFO₁ hFO₂ ↦ ?_
  obtain ⟨ρ₁, hρ₁, hth₁⟩ := hF₁.isCompact.exists_thickening_subset_open hO₁ hFO₁
  obtain ⟨ρ₂, hρ₂, hth₂⟩ := hF₂.isCompact.exists_thickening_subset_open hO₂ hFO₂
  obtain ⟨m, hm⟩ := h.exists_window hT hT' (lt_min hρ₁ hρ₂)
  have hstep {F O : Set X} {ρ : ℝ} (hρ : min ρ₁ ρ₂ ≤ ρ)
      (hth : Metric.thickening ρ F ⊆ O) {x y : X} (hx : T^[m] x ∈ F)
      (hxy : ∀ k < 2 * m + 1, dist (T^[k] y) (T^[k] x) ≤ δ) : T^[m] y ∈ O := by
    refine hth (Metric.mem_thickening_iff.2 ⟨T^[m] x, hx, (hm _ _ fun j hj ↦ ?_).trans_le hρ⟩)
    obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
    have hl : (((j + m).toNat : ℕ) : ℤ) = j + m := Int.toNat_of_nonneg (by omega)
    have hit (w : X) : (T ^ j) (T^[m] w) = T^[(j + m).toNat] w := by
      simp only [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, hl]
    rw [hit, hit]
    exact hxy (j + m).toNat (by omega)
  exact ⟨m, 2 * m + 1, by omega,
    fun x hx y hxy ↦ hstep (min_le_left _ _) hth₁ hx hxy,
    fun x hx y hxy ↦ hstep (min_le_right _ _) hth₂ hx hxy⟩

/-- **Ergodicity of Gibbs measures under weak specification, one-sided form.** Let `T` be a
continuous positively expansive map of a compact pseudometric space with weak specification. Every
finite invariant Gibbs measure for `T` is ergodic. -/
theorem IsGibbsMeasure.ergodic_of_isPositivelyExpansive {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} {φ : X → ℝ} {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : IsGibbsMeasure T φ μ) {δ : ℝ} (h : IsPositivelyExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (hspec : HasWeakSpecification T)
    (hμT : MeasurePreserving T μ μ) :
    Ergodic T μ := by
  refine ergodic_of_window hμ hT hspec hμT hδ fun {F₁ F₂ O₁ O₂} hF₁ hF₂ hO₁ hO₂ hFO₁ hFO₂ ↦ ?_
  obtain ⟨ρ₁, hρ₁, hth₁⟩ := hF₁.isCompact.exists_thickening_subset_open hO₁ hFO₁
  obtain ⟨ρ₂, hρ₂, hth₂⟩ := hF₂.isCompact.exists_thickening_subset_open hO₂ hFO₂
  obtain ⟨N, hN⟩ := h.exists_window hT (lt_min hρ₁ hρ₂)
  refine ⟨0, N + 1, Nat.succ_pos N, ?_, ?_⟩
  · intro x hx y hxy
    exact hth₁ (Metric.mem_thickening_iff.2 ⟨x, hx,
      (hN y x fun k hk ↦ hxy k (Nat.lt_succ_of_le hk)).trans_le (min_le_left _ _)⟩)
  · intro x hx y hxy
    exact hth₂ (Metric.mem_thickening_iff.2 ⟨x, hx,
      (hN y x fun k hk ↦ hxy k (Nat.lt_succ_of_le hk)).trans_le (min_le_right _ _)⟩)

/-- **Bowen's theorem under weak specification.** Let `T` be an expansive homeomorphism of a
compact metric space, given as a continuous permutation, with weak specification, and let `φ` be a
continuous potential with the Bowen property. Then `φ` has a unique equilibrium state. By
`TauCeti.IsExpansive.isEquilibriumState_iff_isGibbsMeasure`, `TauCeti.IsGibbsMeasure.ergodic`, and
`TauCeti.IsGibbsMeasure.isOpenPosMeasure`, this unique equilibrium state is a Gibbs measure, is
ergodic, and gives positive mass to every nonempty open set. -/
theorem IsExpansive.existsUnique_isEquilibriumState_of_hasWeakSpecification
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Equiv.Perm X} {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃! ν : ProbabilityMeasure X, IsEquilibriumState T φ ν := by
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  obtain ⟨μ, hG, hμ⟩ := h.exists_isGibbsMeasure_isEquilibriumState hδ hT hT' hspec φ hφ
  have hμe := hG.ergodic h hδ hT hT' hspec
    (mem_invariantProbabilities.1 hμ.mem_invariantProbabilities)
  exact hG.existsUnique_isEquilibriumState h hδ hT hμe

/-- Under expansivity, weak specification, and the Bowen property, the equilibrium states of a
continuous potential are precisely its invariant Gibbs probabilities. In particular, the unique
equilibrium state of `TauCeti.IsExpansive.existsUnique_isEquilibriumState_of_hasWeakSpecification`
is a Gibbs measure, hence ergodic (`TauCeti.IsGibbsMeasure.ergodic`) and positive on nonempty open
sets (`TauCeti.IsGibbsMeasure.isOpenPosMeasure`). -/
theorem IsExpansive.isEquilibriumState_iff_isGibbsMeasure
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Equiv.Perm X} {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) {φ : C(X, ℝ)} (hφ : HasBowenProperty T φ)
    {ν : ProbabilityMeasure X} :
    IsEquilibriumState T φ ν ↔ ν ∈ invariantProbabilities T ∧ IsGibbsMeasure T φ ν := by
  refine ⟨fun hν ↦ ?_, fun ⟨hinv, hG⟩ ↦ hG.isEquilibriumState hinv hT φ.continuous⟩
  have hT' : Continuous T.symm := hT.continuous_symm_of_equiv_compact_to_t2
  obtain ⟨μ, hG, hμ⟩ := h.exists_isGibbsMeasure_isEquilibriumState hδ hT hT' hspec φ hφ
  have hμe := hG.ergodic h hδ hT hT' hspec
    (mem_invariantProbabilities.1 hμ.mem_invariantProbabilities)
  have heq : ν = μ := (hG.isEquilibriumState_iff_eq h hδ hT hμe).1 hν
  subst heq
  exact ⟨hμ.mem_invariantProbabilities, hG⟩

end TauCeti
