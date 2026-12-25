/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
public import TauCeti.Dynamics.Ergodic.MeasureOrbitAverage
public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.Specification.Basic
public import TauCeti.InformationTheory.LabelEntropy.Gibbs
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.EquilibriumState
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Entropy.Pressure.Separated
import TauCeti.Dynamics.Entropy.Pressure.Specification
import TauCeti.Dynamics.Expansive.Entropy
import TauCeti.Dynamics.Expansive.FiniteWindow
import TauCeti.Dynamics.Expansive.Pressure.LowerBound
import TauCeti.Dynamics.TopologicalEntropy.Separated
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Existence of Gibbs measures under expansiveness and specification

Let `T` be an expansive homeomorphism of a compact metric space, or a positively expansive
continuous map, with weak specification, and let `φ` be a continuous potential with the Bowen
property and pressure `P`. This file constructs an invariant Gibbs measure for `φ`; it is an
equilibrium state by `TauCeti.IsGibbsMeasure.isEquilibriumState`. This is the existence half of
Bowen's theorem. Uniqueness and the description by periodic orbits are not treated here.

For each `N`, take a maximal `(N, ρ)`-separated set `s`, give each `x ∈ s` a mass proportional to
`exp (S_N φ x)`, and average along the orbits for `N` steps. Let `ν` be a weak limit.

* **Upper bound.** The points of `s` whose orbits pass through `B_n(x, ε)` at the time `j` are
  determined by their first `j` and last `N - j - n` steps, up to the scale `ρ / 2`. So their
  weights add up to at most a constant times `exp ((N - n) P + S_n φ x)`, by the upper bound for
  pressure sums `TauCeti.HasWeakSpecification.exists_pressureNetSum_le`.
* **Lower bound.** Specification glues any orbit segment of length `a`, the segment of `x` of length
  `n`, and any segment of length `b`. A point of `s` stays `ρ`-close to the glued orbit, hence
  arbitrarily close to it away from the ends, by expansiveness. So the points of `s` that pass
  through `B_n(x, ε)` at one of the times `a, …, a + τ` have weights adding up to at least a
  constant times `exp ((N - n) P + S_n φ x)`, by the lower bound
  `TauCeti.IsExpansive.exists_le_pressureNetSum`.

## Main results

* `TauCeti.IsExpansive.exists_forall_isGibbsMeasure_of_mapClusterPt`: every weak limit in this
  construction is an invariant Gibbs measure.
* `TauCeti.IsExpansive.exists_isGibbsMeasure_isEquilibriumState`: `φ` has an equilibrium state that
  is a Gibbs measure.
* `TauCeti.IsExpansive.exists_isGibbsMeasure_iff_hasBowenProperty`: a continuous potential has an
  invariant Gibbs probability if and only if it has the Bowen property.

The same names in the namespace `TauCeti.IsPositivelyExpansive` are the one-sided forms.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

section Counting

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {φ : X → ℝ}

/-- Two orbits that each stay `r`-close to the same orbit stay `2 r`-close to one another. -/
private theorem dist_le_two_mul {r : ℝ} {x y z : X} (hx : dist x z ≤ r) (hy : dist y z ≤ r) :
    dist x y ≤ 2 * r := by
  linarith [dist_triangle_right x y z]

/-- Two orbits that stay `r`-close to the same three successive orbit segments stay `2 r`-close to
one another. -/
private theorem dist_iterate_le_of_segments {r : ℝ} {j n b : ℕ} {y y' u x v : X}
    (hu : ∀ i < j, dist (T^[i] y) (T^[i] u) ≤ r) (hu' : ∀ i < j, dist (T^[i] y') (T^[i] u) ≤ r)
    (hx : ∀ i < n, dist (T^[i] (T^[j] y)) (T^[i] x) ≤ r)
    (hx' : ∀ i < n, dist (T^[i] (T^[j] y')) (T^[i] x) ≤ r)
    (hv : ∀ i < b, dist (T^[i] (T^[j + n] y)) (T^[i] v) ≤ r)
    (hv' : ∀ i < b, dist (T^[i] (T^[j + n] y')) (T^[i] v) ≤ r) :
    ∀ k < j + n + b, dist (T^[k] y) (T^[k] y') ≤ 2 * r := by
  intro k hk
  rcases lt_or_ge k j with hkj | hkj
  · exact dist_le_two_mul (hu k hkj) (hu' k hkj)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hkj
  rcases lt_or_ge i n with hi | hi
  · rw [iterate_add_apply T i j, iterate_add_apply T i j]
    exact dist_le_two_mul (hx i hi) (hx' i hi)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [add_assoc, add_comm n j, iterate_add_apply T i (j + n), iterate_add_apply T i (j + n)]
  exact dist_le_two_mul (hv i (by omega)) (hv' i (by omega))

/-- **Separated orbits through a Bowen ball.** Let `A` be a set of points, separated at the scale
`2 r` up to the time `j + n + b`, whose orbits stay `r`-close to the orbit of `x` during the times
`j, …, j + n - 1`. If the sums of `exp (S_k φ)` over the `(k, r)`-separated sets are at most
`C exp (k p)`, then the weights `exp (S_(j + n + b) φ)` of the points of `A` add up to at most a
constant times `exp ((j + b) p + S_n φ x)`: such a point is determined by its first `j` and its
last `b` steps, up to the scale `r`. -/
private theorem sum_exp_le_of_dist_le [CompactSpace X] {r K C p : ℝ} (hr : 0 < r)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ r) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hC : ∀ (n : ℕ) (E : Finset X),
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E : Set X) →
        ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) ≤ C * Real.exp (n * p))
    {j n b : ℕ} {A : Finset X} (x : X)
    (hA : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * r} (j + n + b)) (A : Set X))
    (hx : ∀ y ∈ A, ∀ i < n, dist (T^[i] (T^[j] y)) (T^[i] x) ≤ r) :
    ∑ y ∈ A, Real.exp (birkhoffSum T φ (j + n + b) y) ≤
      Real.exp (3 * K + birkhoffSum T φ n x) *
        (C * Real.exp (j * p) * (C * Real.exp (b * p))) := by
  classical
  have hsymm : SetRel.IsSymm {p : X × X | dist p.1 p.2 ≤ r} :=
    ⟨fun x y h ↦ by simpa [dist_comm] using h⟩
  have hU : {p : X × X | dist p.1 p.2 ≤ r} ∈ uniformity X :=
    Metric.uniformity_basis_dist_le.mem_of_mem hr
  obtain ⟨E₁, -, hE₁, hc₁⟩ :=
    exists_isSeparated_isDynCoverOf isCompact_univ (mapsTo_univ T univ) hU j
  obtain ⟨E₂, -, hE₂, hc₂⟩ :=
    exists_isSeparated_isDynCoverOf isCompact_univ (mapsTo_univ T univ) hU b
  choose e₁ he₁ hd₁ using fun y ↦ hc₁ (mem_univ y)
  choose e₂ he₂ hd₂ using fun y ↦ hc₂ (mem_univ y)
  simp only [mem_dynEntourage, mem_ofPred_eq] at hd₁ hd₂
  let f (y : X) : X × X := (e₁ y, e₂ (T^[j + n] y))
  let g (q : X × X) : ℝ :=
    Real.exp (birkhoffSum T φ j q.1) * Real.exp (birkhoffSum T φ b q.2)
  have hinj : (A : Set X).InjOn f := by
    intro y hy y' hy' he
    obtain ⟨he, he'⟩ := Prod.ext_iff.1 he
    dsimp only [f] at he he'
    by_contra hne
    exact hA hy hy' hne (mem_dynEntourage.2 (dist_iterate_le_of_segments (hd₁ y) (he ▸ hd₁ y')
      (hx y hy) (hx y' hy') (hd₂ _) (he' ▸ hd₂ _)))
  have hle (y : X) (hy : y ∈ A) : Real.exp (birkhoffSum T φ (j + n + b) y) ≤
      Real.exp (3 * K + birkhoffSum T φ n x) * g (f y) := by
    simp only [g, f, ← Real.exp_add]
    rw [Real.exp_le_exp, birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
    linarith [hK _ _ _ (hd₁ y), hK _ _ _ (hx y hy), hK _ _ _ (hd₂ (T^[j + n] y))]
  calc ∑ y ∈ A, Real.exp (birkhoffSum T φ (j + n + b) y)
      ≤ Real.exp (3 * K + birkhoffSum T φ n x) * ∑ y ∈ A, g (f y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hle
    _ ≤ Real.exp (3 * K + birkhoffSum T φ n x) * ∑ q ∈ E₁ ×ˢ E₂, g q := by
        gcongr
        rw [← Finset.sum_image (f := g) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.2 fun y _ ↦ Finset.mem_product.2 ⟨he₁ _, he₂ _⟩)
          fun _ _ _ ↦ by positivity
    _ ≤ _ := by
        rw [show ∑ q ∈ E₁ ×ˢ E₂, g q = (∑ u ∈ E₁, Real.exp (birkhoffSum T φ j u)) *
          ∑ v ∈ E₂, Real.exp (birkhoffSum T φ b v) by rw [Finset.sum_mul_sum, Finset.sum_product]]
        gcongr
        · exact (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hC j E₁ hE₁)
        · exact hC j E₁ hE₁
        · exact hC b E₂ hE₂

omit [PseudoMetricSpace X] in
/-- Three disjoint segments of an orbit segment of length `N`, of lengths `a`, `n` and `b`, carry at
most the whole Birkhoff sum plus `(N - a - n - b) M`, if `φ` is bounded below by `-M`. -/
private theorem add_add_le_birkhoffSum {M : ℝ} (hM : ∀ x, 0 ≤ φ x + M) {a g n g' b N : ℕ}
    (hN : a + g + n + g' + b ≤ N) (y : X) :
    birkhoffSum T φ a y + birkhoffSum T φ n (T^[a + g] y) +
        birkhoffSum T φ b (T^[a + g + n + g'] y) ≤
      birkhoffSum T φ N y + (N - a - n - b) * M := by
  have hlow (k : ℕ) (z : X) : -(k * M) ≤ birkhoffSum T φ k z := by
    have h := Finset.sum_nonneg (s := Finset.range k) fun i _ ↦ hM (T^[i] z)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [birkhoffSum]
    linarith
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hN
  simp only [birkhoffSum_add_right_apply]
  push_cast
  linarith [hlow g (T^[a] y), hlow g' (T^[a + g + n] y), hlow c (T^[a + g + n + g' + b] y)]

/-- Weak specification for three segments: an orbit follows `u` for `a` steps, then, after a gap
`g ≤ τ`, `x` for `n` steps and, after a gap `g' ≤ τ`, `v` for `b` steps. -/
private theorem exists_shadow_three (h : HasWeakSpecification T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℕ, ∀ (u x v : X) (a n b : ℕ), ∃ (z : X) (g g' : ℕ), g ≤ τ ∧ g' ≤ τ ∧
      (∀ i < a, dist (T^[i] z) (T^[i] u) < δ) ∧
      (∀ i < n, dist (T^[i] (T^[a + g] z)) (T^[i] x) < δ) ∧
      ∀ i < b, dist (T^[i] (T^[a + g + n + g'] z)) (T^[i] v) < δ := by
  obtain ⟨τ, hτ⟩ := hasWeakSpecification_iff.1 h δ hδ
  refine ⟨τ, fun u x v a n b ↦ ?_⟩
  obtain ⟨z, gap, hgap, hz⟩ := hτ 3 ![u, x, v] ![a, n, b]
  have h₀ : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h₁ : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h₂ : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
  refine ⟨z, gap 0, gap 1, hgap 0, hgap 1, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [h₀] using hz 0 i hi
  · rw [← iterate_add_apply, add_comm i]
    simpa [h₁] using hz 1 i hi
  · rw [← iterate_add_apply, add_comm i]
    simpa [h₂, add_assoc] using hz 2 i hi

/-- One step of the lower bound: for all `u`, `v`, a point of a spanning set `s` follows `u`, then
`x`, then `v`, and its weight is at least a constant times the product of the three weights. -/
private theorem exists_mem_cover_shadow {δ ρ η K M : ℝ} (hδρ : δ ≤ ρ) {τ m : ℕ}
    (hτ : ∀ (u x v : X) (a n b : ℕ), ∃ (z : X) (g g' : ℕ), g ≤ τ ∧ g' ≤ τ ∧
      (∀ i < a, dist (T^[i] z) (T^[i] u) < δ) ∧
      (∀ i < n, dist (T^[i] (T^[a + g] z)) (T^[i] x) < δ) ∧
      ∀ i < b, dist (T^[i] (T^[a + g + n + g'] z)) (T^[i] v) < δ)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hM : ∀ x, 0 ≤ φ x + M)
    (hwin : ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ ρ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    {a n b : ℕ} (ha : m ≤ a) (hb : m ≤ b) {s : Set X}
    (hs : IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (a + n + b + 2 * τ) s) (u x v : X) :
    ∃ y ∈ s, ∃ g ≤ τ, ∃ g' ≤ τ,
      (∀ i < a, dist (T^[i] y) (T^[i] u) ≤ 2 * ρ) ∧
      (∀ i < n, dist (T^[i] (T^[a + g] y)) (T^[i] x) < η + δ) ∧
      (∀ i < b, dist (T^[i] (T^[a + g + n + g'] y)) (T^[i] v) ≤ 2 * ρ) ∧
      birkhoffSum T φ a u + birkhoffSum T φ n x + birkhoffSum T φ b v ≤
        birkhoffSum T φ (a + n + b + 2 * τ) y + (3 * K + 2 * τ * M) := by
  obtain ⟨z, g, g', hg, hg', hu, hx, hv⟩ := hτ u x v a n b
  obtain ⟨y, hy, hzy⟩ := hs (mem_univ z)
  simp only [mem_dynEntourage, mem_ofPred_eq] at hzy
  have hyz (i : ℕ) (hi : i < a + n + b + 2 * τ) : dist (T^[i] y) (T^[i] z) ≤ ρ :=
    dist_comm (T^[i] z) _ ▸ hzy i hi
  -- The orbit of `y` is `ρ`-close to that of `z`, and `η`-close away from the ends.
  have hu' (i : ℕ) (hi : i < a) : dist (T^[i] y) (T^[i] u) ≤ 2 * ρ := by
    linarith [dist_triangle (T^[i] y) (T^[i] z) (T^[i] u), hyz i (by omega), hu i hi]
  have hv' (i : ℕ) (hi : i < b) :
      dist (T^[i] (T^[a + g + n + g'] y)) (T^[i] v) ≤ 2 * ρ := by
    have h := hyz (i + (a + g + n + g')) (by omega)
    rw [iterate_add_apply T i, iterate_add_apply T i] at h
    linarith [dist_triangle (T^[i] (T^[a + g + n + g'] y)) (T^[i] (T^[a + g + n + g'] z)) (T^[i] v),
      hv i hi]
  have hx₀ (i : ℕ) (hi : i < n) :
      dist (T^[i] (T^[a + g] y)) (T^[i] (T^[a + g] z)) < η := by
    rw [← iterate_add_apply, ← iterate_add_apply]
    exact hwin _ y z hyz _ (by omega) (by omega)
  have hx₁ (i : ℕ) (hi : i < n) : dist (T^[i] (T^[a + g] y)) (T^[i] x) ≤ 2 * ρ := by
    have h := hyz (i + (a + g)) (by omega)
    rw [iterate_add_apply T i, iterate_add_apply T i] at h
    linarith [dist_triangle (T^[i] (T^[a + g] y)) (T^[i] (T^[a + g] z)) (T^[i] x), hx i hi]
  refine ⟨y, hy, g, hg, g', hg', hu', fun i hi ↦ ?_, hv', ?_⟩
  · linarith [dist_triangle (T^[i] (T^[a + g] y)) (T^[i] (T^[a + g] z)) (T^[i] x), hx i hi,
      hx₀ i hi]
  · have h := add_add_le_birkhoffSum (T := T) hM
      (show a + g + n + g' + b ≤ a + n + b + 2 * τ by omega) y
    push_cast at h
    have h₁ := hK a u y fun i hi ↦ dist_comm (T^[i] y) _ ▸ hu' i hi
    have h₂ := hK n x (T^[a + g] y) fun i hi ↦ dist_comm (T^[i] (T^[a + g] y)) _ ▸ hx₁ i hi
    have h₃ := hK b v (T^[a + g + n + g'] y) fun i hi ↦
      dist_comm (T^[i] (T^[a + g + n + g'] y)) _ ▸ hv' i hi
    linarith

omit [PseudoMetricSpace X] in
/-- Let `y` map a finite set `Q` to `X` so that `y q ∈ A (g q)`, and suppose that the values of `y`,
`g` and `g'` together determine `q ∈ Q`, where `g, g' ≤ τ`. Then the sum of a nonnegative weight over
the points `y q` is at most `τ + 1` times its sum over the sets `A 0, …, A τ`. -/
private theorem sum_comp_le_mul_sum_range {ι : Type*} {Q : Finset ι} {y : ι → X} {g g' : ι → ℕ}
    {τ : ℕ} (hg : ∀ q, g q ≤ τ) (hg' : ∀ q, g' q ≤ τ)
    (hinj : ∀ q ∈ Q, ∀ q' ∈ Q, g q = g q' → g' q = g' q' → y q = y q' → q = q')
    {A : ℕ → Finset X} (hA : ∀ q ∈ Q, y q ∈ A (g q)) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∑ q ∈ Q, w (y q) ≤ (τ + 1) * ∑ i ∈ Finset.range (τ + 1), ∑ x ∈ A i, w x := by
  classical
  have hfiber (r : ℕ × ℕ) : ∑ q ∈ Q with (g q, g' q) = r, w (y q) ≤ ∑ x ∈ A r.1, w x := by
    rw [← Finset.sum_image (f := w) (g := y) fun q hq q' hq' he ↦ ?_]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun q hq ↦ ?_)
        fun x _ _ ↦ hw x
      obtain ⟨hqQ, rfl⟩ := Finset.mem_filter.1 hq
      exact hA q hqQ
    · obtain ⟨hqQ, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      obtain ⟨hqQ', hr⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq')
      exact hinj q hqQ q' hqQ' (Prod.ext_iff.1 hr).1.symm (Prod.ext_iff.1 hr).2.symm he
  have hmaps : ∀ q ∈ Q, (g q, g' q) ∈ Finset.range (τ + 1) ×ˢ Finset.range (τ + 1) := fun q _ ↦
    Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hg q)),
      Finset.mem_range.2 (Nat.lt_succ_of_le (hg' q))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun r _ ↦ hfiber r).trans_eq ?_
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  rfl

/-- **Spanning orbits through a Bowen ball.** Let `s` span at the scale `ρ` up to the time
`a + n + b + 2 τ`, and let `A g` contain the points of `s` whose orbits stay `(η + δ)`-close to the
orbit of `x` during the times `a + g, …, a + g + n - 1`. For sets `E₁`, `E₂` separated at the scale
`4 ρ` up to the times `a` and `b`, the product of their sums and of `exp (S_n φ x)` is at most a
constant times the sum of the weights of the points of the sets `A g`, `g ≤ τ`. -/
private theorem mul_exp_le_sum_of_cover {δ ρ η K M : ℝ} (hδρ : δ ≤ ρ) {τ m : ℕ}
    (hτ : ∀ (u x v : X) (a n b : ℕ), ∃ (z : X) (g g' : ℕ), g ≤ τ ∧ g' ≤ τ ∧
      (∀ i < a, dist (T^[i] z) (T^[i] u) < δ) ∧
      (∀ i < n, dist (T^[i] (T^[a + g] z)) (T^[i] x) < δ) ∧
      ∀ i < b, dist (T^[i] (T^[a + g + n + g'] z)) (T^[i] v) < δ)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hM : ∀ x, 0 ≤ φ x + M)
    (hwin : ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ ρ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    {a n b : ℕ} (ha : m ≤ a) (hb : m ≤ b) {s : Set X}
    (hs : IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (a + n + b + 2 * τ) s) (x : X)
    {A : ℕ → Finset X}
    (hA : ∀ g, ∀ y ∈ s, (∀ i < n, dist (T^[i] (T^[a + g] y)) (T^[i] x) < η + δ) → y ∈ A g)
    {E₁ E₂ : Finset X}
    (hE₁ : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} a) (E₁ : Set X))
    (hE₂ : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} b) (E₂ : Set X)) :
    (∑ u ∈ E₁, Real.exp (birkhoffSum T φ a u)) * (∑ v ∈ E₂, Real.exp (birkhoffSum T φ b v)) *
        Real.exp (birkhoffSum T φ n x) ≤
      Real.exp (3 * K + 2 * τ * M) * ((τ + 1) * ∑ g ∈ Finset.range (τ + 1),
        ∑ y ∈ A g, Real.exp (birkhoffSum T φ (a + n + b + 2 * τ) y)) := by
  classical
  let w (y : X) : ℝ := Real.exp (birkhoffSum T φ (a + n + b + 2 * τ) y)
  choose y hy g hg g' hg' hu hx hv hw using fun q : X × X ↦
    exists_mem_cover_shadow hδρ hτ hK hM hwin ha hb hs q.1 x q.2
  -- For fixed gaps the point `y q` determines `q`.
  have hinj : ∀ q ∈ E₁ ×ˢ E₂, ∀ q' ∈ E₁ ×ˢ E₂, g q = g q' → g' q = g' q' → y q = y q' →
      q = q' := by
    intro q hq q' hq' h₁ h₂ he
    refine Prod.ext (by_contra fun hne ↦ ?_) (by_contra fun hne ↦ ?_)
    · refine hE₁ (Finset.mem_product.1 hq).1 (Finset.mem_product.1 hq').1 hne
        (mem_dynEntourage.2 fun i hi ↦ dist_le_two_mul (z := T^[i] (y q)) ?_ ?_)
      · exact dist_comm (T^[i] (y q)) _ ▸ hu q i hi
      · exact dist_comm (T^[i] (y q)) _ ▸ he ▸ hu q' i hi
    · refine hE₂ (Finset.mem_product.1 hq).2 (Finset.mem_product.1 hq').2 hne
        (mem_dynEntourage.2 fun i hi ↦
          dist_le_two_mul (z := T^[i] (T^[a + g q + n + g' q] (y q))) ?_ ?_)
      · exact dist_comm (T^[i] (T^[a + g q + n + g' q] (y q))) _ ▸ hv q i hi
      · have h := hv q' i hi
        rw [← h₁, ← h₂, ← he, dist_comm] at h
        exact h
  calc _ = ∑ q ∈ E₁ ×ˢ E₂, Real.exp (birkhoffSum T φ a q.1 + birkhoffSum T φ n x +
          birkhoffSum T φ b q.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by
          rw [← Real.exp_add, ← Real.exp_add, add_right_comm]
    _ ≤ ∑ q ∈ E₁ ×ˢ E₂, Real.exp (3 * K + 2 * τ * M) * w (y q) :=
        Finset.sum_le_sum fun q _ ↦ by
          rw [← Real.exp_add, add_comm (3 * K + _)]
          exact Real.exp_le_exp.2 (hw q)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_comp_le_mul_sum_range hg hg' hinj (fun q _ ↦ hA _ _ (hy q) (hx q))
          fun _ ↦ (Real.exp_pos _).le

end Counting

section Averages

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : X → X} {φ : X → ℝ}

/-- The upper bound at a single time: the Gibbs probability of a separated set gives the preimage
under `T^[j]` of a set of orbits close to that of `x` a mass at most `D exp (-n p + S_n φ x)`. -/
private theorem gibbsFinset_real_preimage_le [CompactSpace X] (hT : Continuous T)
    {r K C c p : ℝ} (hr : 0 < r) (hC₀ : 0 ≤ C)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ r) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hC : ∀ (n : ℕ) (E : Finset X),
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E : Set X) →
        ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) ≤ C * Real.exp (n * p))
    {j n N : ℕ} (hN : j + n ≤ N) {s : Finset X} (hne : s.Nonempty)
    (hs : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * r} N) (s : Set X))
    (hc : Real.exp (N * p) ≤ c * ∑ y ∈ s, Real.exp (birkhoffSum T φ N y)) (x : X) {B : Set X}
    (hB : MeasurableSet B) (hBx : ∀ y ∈ B, ∀ i < n, dist (T^[i] y) (T^[i] x) ≤ r) :
    (gibbsFinsetProbability s hne (birkhoffSum T φ N) : Measure X).real (T^[j] ⁻¹' B) ≤
      Real.exp (3 * K) * C * C * c * Real.exp (-(n * p) + birkhoffSum T φ n x) := by
  classical
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hW : 0 < ∑ y ∈ s, Real.exp (birkhoffSum T φ (j + n + b) y) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  rw [measureReal_gibbsFinsetProbability hne _ ((hT.iterate j).measurable hB), div_le_iff₀ hW]
  refine (sum_exp_le_of_dist_le hr hK hC x (hs.mono_right (Finset.coe_subset.2
    (Finset.filter_subset _ _))) fun y hy ↦ hBx _ (Finset.mem_filter.1 hy).2).trans ?_
  calc Real.exp (3 * K + birkhoffSum T φ n x) * (C * Real.exp (j * p) * (C * Real.exp (b * p)))
      = Real.exp (3 * K) * C * C * Real.exp (-(n * p) + birkhoffSum T φ n x) *
          Real.exp ((j + n + b : ℕ) * p) := by
        have h : Real.exp (3 * K + birkhoffSum T φ n x) * (Real.exp (j * p) * Real.exp (b * p)) =
            Real.exp (3 * K) * (Real.exp (-(n * p) + birkhoffSum T φ n x) *
              Real.exp ((j + n + b : ℕ) * p)) := by
          simp only [← Real.exp_add]
          congr 1
          push_cast
          ring
        linear_combination C * C * h
    _ ≤ Real.exp (3 * K) * C * C * Real.exp (-(n * p) + birkhoffSum T φ n x) *
          (c * ∑ y ∈ s, Real.exp (birkhoffSum T φ (j + n + b) y)) := by gcongr
    _ = _ := by ring

/-- The upper bound for orbit averages: the `n` times at the end of the orbit segment contribute at
most `n / N`. -/
private theorem measureOrbitAverage_real_le (hT : Continuous T) {D : ℝ} {n N : ℕ} (hN : 0 < N)
    (hn : n ≤ N) (σ : ProbabilityMeasure X) {B : Set X} (hB : MeasurableSet B) (hD : 0 ≤ D)
    (h : ∀ j, j + n ≤ N → (σ : Measure X).real (T^[j] ⁻¹' B) ≤ D) :
    (measureOrbitAverage T (σ : Measure X) N).real B ≤ D + n / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [measureReal_measureOrbitAverage hT.measurable _ _ hB, inv_mul_le_iff₀ hN']
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_add]
  have h₁ : ∑ j ∈ Finset.range L, (σ : Measure X).real (T^[j] ⁻¹' B) ≤ L * D := by
    refine (Finset.sum_le_card_nsmul _ _ D fun j hj ↦
      h j (by have := Finset.mem_range.1 hj; omega)).trans_eq (by simp)
  have h₂ : ∑ i ∈ Finset.range n, (σ : Measure X).real (T^[L + i] ⁻¹' B) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ measureReal_le_one).trans_eq (by simp)
  rw [mul_add, mul_div_cancel₀ _ hN'.ne']
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hD]

/-- The lower bound for orbit averages: if every `τ + 1` consecutive times away from the ends of the
orbit segment carry a total mass at least `E`, the average mass is at least about
`E / (τ + 1)`. -/
private theorem le_measureOrbitAverage_real (hT : Continuous T) {E : ℝ} {τ l q N : ℕ}
    (σ : ProbabilityMeasure X) {B : Set X} (hB : MeasurableSet B) (hq : l + τ ≤ q) (hN : q < N)
    (h : ∀ a, l ≤ a → a + q < N + l →
      E ≤ ∑ g ∈ Finset.range (τ + 1), (σ : Measure X).real (T^[a + g] ⁻¹' B)) :
    (N - q) * E ≤ (τ + 1) * (N * (measureOrbitAverage T (σ : Measure X) N).real B) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hN).ne'
  let t (j : ℕ) : ℝ := (σ : Measure X).real (T^[j] ⁻¹' B)
  rw [measureReal_measureOrbitAverage hT.measurable _ _ hB, mul_inv_cancel_left₀ hN']
  have hcol (g : ℕ) (hg : g ∈ Finset.range (τ + 1)) :
      ∑ i ∈ Finset.range (N - q), t (l + i + g) ≤ ∑ j ∈ Finset.range N, t j := by
    have hg := Finset.mem_range.1 hg
    calc ∑ i ∈ Finset.range (N - q), t (l + i + g)
        = ∑ i ∈ Finset.range (N - q), t (l + g + i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [add_right_comm]
      _ ≤ ∑ j ∈ Finset.range (l + g + (N - q)), t j := by
          rw [Finset.sum_range_add]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      _ ≤ ∑ j ∈ Finset.range N, t j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun _ _ _ ↦ measureReal_nonneg
  calc ((N : ℝ) - q) * E = ∑ _i ∈ Finset.range (N - q), E := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hN.le]
    _ ≤ ∑ i ∈ Finset.range (N - q), ∑ g ∈ Finset.range (τ + 1), t (l + i + g) :=
        Finset.sum_le_sum fun i hi ↦
          h (l + i) (by omega) (by have := Finset.mem_range.1 hi; omega)
    _ ≤ ∑ _g ∈ Finset.range (τ + 1), ∑ j ∈ Finset.range N, t j := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum hcol
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl

/-- The lower bound over a window of `τ + 1` times: the Gibbs probability of a spanning set gives
the preimages under `T^[a + g]`, `g ≤ τ`, of a set containing a Bowen ball around `x` a total mass
at least `D⁻¹ exp (-n p + S_n φ x)`. -/
private theorem exp_le_mul_sum_gibbsFinset_real_preimage (hT : Continuous T)
    {δ ρ η K M C c p : ℝ} (hc₀ : 0 ≤ c) (hδρ : δ ≤ ρ) {τ m : ℕ}
    (hτ : ∀ (u x v : X) (a n b : ℕ), ∃ (z : X) (g g' : ℕ), g ≤ τ ∧ g' ≤ τ ∧
      (∀ i < a, dist (T^[i] z) (T^[i] u) < δ) ∧
      (∀ i < n, dist (T^[i] (T^[a + g] z)) (T^[i] x) < δ) ∧
      ∀ i < b, dist (T^[i] (T^[a + g + n + g'] z)) (T^[i] v) < δ)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hM : ∀ x, 0 ≤ φ x + M)
    (hwin : ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ ρ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    (hE : ∀ n : ℕ, ∃ E : Finset X,
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} n) (E : Set X) ∧
        Real.exp (n * p) ≤ c * ∑ y ∈ E, Real.exp (birkhoffSum T φ n y))
    {a n b N : ℕ} (hN : a + n + b + 2 * τ = N) (ha : m ≤ a) (hb : m ≤ b) {s : Finset X}
    (hne : s.Nonempty) (hs : IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} N (s : Set X))
    (hC : ∑ y ∈ s, Real.exp (birkhoffSum T φ N y) ≤ C * Real.exp (N * p)) (x : X) {B : Set X}
    (hB : MeasurableSet B) (hBx : ∀ y, (∀ i < n, dist (T^[i] y) (T^[i] x) < η + δ) → y ∈ B) :
    Real.exp (-(n * p) + birkhoffSum T φ n x) ≤
      c * c * Real.exp (3 * K + 2 * τ * M) * (τ + 1) * C * Real.exp (2 * τ * p) *
        ∑ g ∈ Finset.range (τ + 1),
          (gibbsFinsetProbability s hne (birkhoffSum T φ N) : Measure X).real
            (T^[a + g] ⁻¹' B) := by
  classical
  subst hN
  obtain ⟨E₁, hE₁, h₁⟩ := hE a
  obtain ⟨E₂, hE₂, h₂⟩ := hE b
  let W := ∑ y ∈ s, Real.exp (birkhoffSum T φ (a + n + b + 2 * τ) y)
  have hW : 0 < W := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne
  have hsum := mul_exp_le_sum_of_cover hδρ hτ hK hM hwin ha hb hs x
    (A := fun g ↦ {y ∈ s | y ∈ T^[a + g] ⁻¹' B})
    (fun g y hy h ↦ Finset.mem_filter.2 ⟨hy, hBx _ h⟩) hE₁ hE₂
  simp only [measureReal_gibbsFinsetProbability hne _ ((hT.iterate _).measurable hB),
    ← Finset.sum_div]
  set Q := ∑ g ∈ Finset.range (τ + 1), ∑ y ∈ s with y ∈ T^[a + g] ⁻¹' B,
    Real.exp (birkhoffSum T φ (a + n + b + 2 * τ) y)
  set Z := Real.exp ((a + n + b + 2 * τ : ℕ) * p)
  have hexp : Real.exp (-(n * p) + birkhoffSum T φ n x) * Z =
      Real.exp (2 * τ * p) *
        (Real.exp (a * p) * Real.exp (b * p) * Real.exp (birkhoffSum T φ n x)) := by
    simp only [Z, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hprod : Real.exp (a * p) * Real.exp (b * p) * Real.exp (birkhoffSum T φ n x) ≤
      c * c * (Real.exp (3 * K + 2 * τ * M) * ((τ + 1) * Q)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (mul_nonneg hc₀ hc₀))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans h₁)) (Real.exp_pos _).le).trans_eq (by ring)
  have hZ : 0 < Z := Real.exp_pos _
  rw [mul_div_assoc', le_div_iff₀ hW]
  calc Real.exp (-(n * p) + birkhoffSum T φ n x) * W
      ≤ Real.exp (-(n * p) + birkhoffSum T φ n x) * (C * Z) := by gcongr
    _ = C * (Real.exp (2 * τ * p) *
          (Real.exp (a * p) * Real.exp (b * p) * Real.exp (birkhoffSum T φ n x))) := by
        rw [← hexp]; ring
    _ ≤ C * (Real.exp (2 * τ * p) *
          (c * c * (Real.exp (3 * K + 2 * τ * M) * ((τ + 1) * Q)))) := by
        have hC₀ : 0 ≤ C := (pos_of_mul_pos_left (hW.trans_le hC) hZ.le).le
        gcongr
    _ = _ := by ring

end Averages

section ClusterPoints

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {φ : X → ℝ}

/-- A set spanning at the scale `ρ` carries at least a constant multiple of the sum over every set
separated at the scale `4 ρ`. -/
private theorem sum_exp_le_mul_sum_of_cover {ρ K : ℝ} (hρ : 0 ≤ ρ) {n : ℕ}
    (hK : ∀ x y : X, (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    {E s : Finset X}
    (hE : SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} n) (E : Set X))
    (hs : IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} n (s : Set X)) :
    ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) ≤
      Real.exp K * ∑ y ∈ s, Real.exp (birkhoffSum T φ n y) := by
  classical
  choose e he hd using fun y ↦ hs (mem_univ y)
  simp only [mem_dynEntourage, mem_ofPred_eq] at hd
  have hd' (y : X) (i : ℕ) (hi : i < n) : dist (T^[i] y) (T^[i] (e y)) ≤ 2 * ρ := by
    linarith [hd y i hi]
  have hinj : (E : Set X).InjOn e := fun y hy y' hy' h ↦ by_contra fun hne ↦
    hE hy hy' hne (mem_dynEntourage.2 fun i hi ↦
      dist_le_two_mul (hd' y i hi) (h ▸ hd' y' i hi))
  calc ∑ y ∈ E, Real.exp (birkhoffSum T φ n y)
      ≤ ∑ y ∈ E, Real.exp K * Real.exp (birkhoffSum T φ n (e y)) :=
        Finset.sum_le_sum fun y _ ↦ by
          rw [← Real.exp_add, add_comm]
          exact Real.exp_le_exp.2 (hK _ _ (hd' y))
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.sum_image
          (f := fun y ↦ Real.exp (birkhoffSum T φ n y)) hinj]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.2 fun y _ ↦ he y) fun _ _ _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {ρ K M : ℝ} {s : ℕ → Finset X}
  {F : Filter ℕ} {ν : ProbabilityMeasure X}

/-- The Gibbs upper bound for a weak limit of the orbit averages. -/
private theorem exists_real_le_of_mapClusterPt (hT : Continuous T) {r c p : ℝ} (hr : 0 < r)
    (hc₀ : 0 < c)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ r) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hC : ∃ C > 0, ∀ (n : ℕ) (E : Finset X),
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E : Set X) →
        ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) ≤ C * Real.exp (n * p))
    (hne : ∀ n, (s n).Nonempty)
    (hs : ∀ n, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * r} (n + 1))
      (s n : Set X))
    (hc : ∀ n : ℕ, Real.exp ((n + 1 : ℕ) * p) ≤
      c * ∑ y ∈ s n, Real.exp (birkhoffSum T φ (n + 1) y))
    (hF : F ≤ atTop)
    (hν : MapClusterPt ν F fun n ↦
      ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
        (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩) :
    ∃ D > 0, ∀ ε ≤ r, ∀ (x : X) (n : ℕ),
      (ν : Measure X).real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ≤
        D * Real.exp (-(n * p) + birkhoffSum T φ n x) := by
  obtain ⟨C, hC₀, hC⟩ := hC
  let D := Real.exp (3 * K) * C * C * c
  have : 0 < D := by positivity
  refine ⟨2 * D, by positivity, fun ε hε x n ↦ ?_⟩
  let E := Real.exp (-(n * p) + birkhoffSum T φ n x)
  have hB : IsOpen ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) :=
    (isOpen.dynEntourage hT (isOpen_lt continuous_dist continuous_const) n).preimage
      (Continuous.prodMk_left x)
  have hlim : ∀ᶠ N : ℕ in atTop, (n : ℝ) / (N + 1 : ℕ) < D * E :=
    ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).comp
      (tendsto_add_atTop_nat 1)).eventually_lt_const (by positivity)
  refine ProbabilityMeasure.measureReal_le_of_mapClusterPt_of_isOpen hν hB (hF ?_)
  filter_upwards [hlim, eventually_ge_atTop n] with N hN hnN
  refine (measureOrbitAverage_real_le hT N.succ_pos (hnN.trans N.le_succ) _ hB.measurableSet
    (D := D * E) (by positivity) fun j hj ↦ ?_).trans (by linarith)
  refine gibbsFinset_real_preimage_le hT hr hC₀.le hK hC hj (hne N) (hs N) (hc N) x
    hB.measurableSet fun y hy i hi ↦ ?_
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq] at hy
  exact (hy i hi).le.trans hε

omit [CompactSpace X] in
/-- The Gibbs lower bound for a weak limit of the orbit averages, at every scale. -/
private theorem exists_le_real_of_mapClusterPt (hT : Continuous T) (hspec : HasWeakSpecification T)
    {C c p : ℝ} (hρ : 0 < ρ) (hC₀ : 0 < C) (hc₀ : 0 < c)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hM : ∀ x, 0 ≤ φ x + M)
    (hwin : ∀ η > 0, ∃ m : ℕ, ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ ρ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    (hE : ∀ n : ℕ, ∃ E : Finset X,
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} n) (E : Set X) ∧
        Real.exp (n * p) ≤ c * ∑ y ∈ E, Real.exp (birkhoffSum T φ n y))
    (hne : ∀ n, (s n).Nonempty)
    (hs : ∀ n, IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (n + 1) (s n : Set X))
    (hC : ∀ n : ℕ, ∑ y ∈ s n, Real.exp (birkhoffSum T φ (n + 1) y) ≤
      C * Real.exp ((n + 1 : ℕ) * p))
    (hF : F ≤ atTop)
    (hν : MapClusterPt ν F fun n ↦
      ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
        (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D > 0, ∀ (x : X) (n : ℕ), Real.exp (-(n * p) + birkhoffSum T φ n x) ≤
      D * (ν : Measure X).real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) := by
  let δ := min ρ (ε / 4)
  obtain ⟨τ, hτ⟩ := exists_shadow_three hspec (show 0 < δ by positivity)
  obtain ⟨m, hm⟩ := hwin (ε / 4) (by positivity)
  let D := c * c * Real.exp (3 * K + 2 * τ * M) * (τ + 1) * C * Real.exp (2 * τ * p)
  have hD : 0 < D := by positivity
  refine ⟨2 * (τ + 1) * D, by positivity, fun x n ↦ ?_⟩
  let E := Real.exp (-(n * p) + birkhoffSum T φ n x)
  have hE₀ : 0 < E := Real.exp_pos _
  let B : Set X := (dynEntourage T {p | dist p.1 p.2 ≤ ε / 2} n).ball x
  have hB : IsClosed B := by
    have h : B = ⋂ i ∈ Finset.range n, {y | dist (T^[i] y) (T^[i] x) ≤ ε / 2} := by
      ext y
      simp [B, SetRel.mem_ball, mem_dynEntourage]
    rw [h]
    exact isClosed_biInter fun i _ ↦
      isClosed_le ((hT.iterate i).dist continuous_const) continuous_const
  let q := n + 2 * τ + 2 * m
  have hle : E / (2 * (τ + 1) * D) ≤ (ν : Measure X).real B := by
    refine ProbabilityMeasure.le_measureReal_of_mapClusterPt_of_isClosed hν hB (hF ?_)
    filter_upwards [eventually_ge_atTop (2 * q)] with N hN
    have h := le_measureOrbitAverage_real hT (E := E / D) (τ := τ) (l := m) (q := q) (N := N + 1)
      (gibbsFinsetProbability (s N) (hne N) (birkhoffSum T φ (N + 1))) hB.measurableSet
      (by omega) (by omega) fun a ha haN ↦ by
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a + n + 2 * τ ≤ N + 1 by omega)
        rw [div_le_iff₀' hD]
        exact exp_le_mul_sum_gibbsFinset_real_preimage hT hc₀.le (min_le_left _ _) hτ hK hM hm hE
          (b := b) (by omega) ha (by omega) (hne N) (hs N) (hC N) x hB.measurableSet
          fun y hy ↦ mem_ball_dynEntourage.2 fun i hi ↦ by
            have := min_le_right ρ (ε / 4)
            exact (hy i hi).le.trans (by linarith)
    have hN' : (2 * q : ℝ) ≤ N := by exact_mod_cast hN
    have hN₁ : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have h' : (N + 1 : ℕ) * (E / D / 2) ≤ (N + 1 : ℕ) * ((τ + 1) *
        (measureOrbitAverage T (gibbsFinsetProbability (s N) (hne N)
          (birkhoffSum T φ (N + 1)) : Measure X) (N + 1)).real B) := by
      refine le_trans ?_ (h.trans_eq (by ring))
      rw [mul_div_assoc', mul_div_right_comm]
      gcongr
      push_cast
      linarith
    have h'' := le_of_mul_le_mul_left h' hN₁
    rw [show E / (2 * (τ + 1) * D) = E / D / 2 / (τ + 1) by field_simp]
    exact (div_le_iff₀' (by positivity)).2 h''
  rw [div_le_iff₀' (by positivity)] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))
  refine SetRel.ball_mono (dynEntourage_monotone T n fun q hq ↦ ?_) x
  rw [mem_ofPred_eq] at hq ⊢
  linarith

/-- **Weak limits of orbit averages on maximal separated sets are Gibbs measures**, for a map with
weak specification in which points close along an orbit segment are very close away from its
ends. -/
private theorem isGibbsMeasure_of_mapClusterPt (hT : Continuous T) (hspec : HasWeakSpecification T)
    (hM : ∀ x, 0 ≤ φ x + M) (hφ : HasBowenProperty T φ) (hP : topologicalPressure T φ ≠ ⊤)
    (hρ : 0 < ρ)
    (hK : ∀ (n : ℕ) (x y : X), (∀ j < n, dist (T^[j] x) (T^[j] y) ≤ 2 * ρ) →
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K)
    (hwin : ∀ η > 0, ∃ m : ℕ, ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ ρ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    (hlow : ∃ c > 0, ∀ n : ℕ, ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
      ENNReal.ofReal c * pressureNetSum T φ {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} n)
    (hne : ∀ n, (s n).Nonempty)
    (hs : ∀ n, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ ρ} (n + 1)) (s n : Set X))
    (hcov : ∀ n, IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (n + 1) (s n : Set X))
    (hF : F ≤ atTop)
    (hν : MapClusterPt ν F fun n ↦
      ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
        (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩) :
    IsGibbsMeasure T φ ν := by
  let P := (topologicalPressure T φ).toReal
  have hC (r : ℝ) (hr : 0 < r) : ∃ C > 0, ∀ (n : ℕ) (E : Finset X),
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ r} n) (E : Set X) →
        ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) ≤ C * Real.exp (n * P) := by
    obtain ⟨C, hC₀, hC⟩ := hspec.exists_pressureNetSum_le hφ hM hP (half_pos hr)
    exact ⟨C, hC₀, fun n E hE ↦ sum_exp_birkhoffSum_le_of_isSeparated (by positivity) (hC n)
      (by rwa [mul_div_cancel₀ r two_ne_zero])⟩
  obtain ⟨c, hc₀, hc⟩ := hlow
  have hE (n : ℕ) : ∃ E : Finset X,
      SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ 2 * (2 * ρ)} n) (E : Set X) ∧
        Real.exp (n * P) ≤ 2 * c * ∑ y ∈ E, Real.exp (birkhoffSum T φ n y) := by
    obtain ⟨E, hE, hlt⟩ := exists_isSeparated_of_lt_pressureNetSum (T := T) (φ := φ) (n := n)
      (ε := 2 * (2 * ρ)) (a := Real.exp (n * P) / (2 * c)) <| by
        refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (show _ < Real.exp (n * P) / c by gcongr; linarith)) ?_
        rw [ENNReal.ofReal_div_of_pos hc₀]
        exact ENNReal.div_le_of_le_mul' (hc n)
    exact ⟨E, hE, ((div_lt_iff₀' (by positivity)).1 hlt).le⟩
  obtain ⟨C, hC₀, hCρ⟩ := hC ρ hρ
  obtain ⟨D₁, _, hup⟩ := exists_real_le_of_mapClusterPt (K := K) (c := 2 * c * Real.exp K)
    (p := P) hT (half_pos hρ) (by positivity)
    (fun n x y h ↦ hK n x y fun j hj ↦ (h j hj).trans (by linarith)) (hC _ (half_pos hρ)) hne
    (by rwa [mul_div_cancel₀ ρ two_ne_zero])
    (fun n ↦ by
      obtain ⟨E, hE, hle⟩ := hE (n + 1)
      refine hle.trans ?_
      rw [mul_assoc (2 * c)]
      exact mul_le_mul_of_nonneg_left
        (sum_exp_le_mul_sum_of_cover hρ.le (hK (n + 1)) hE (hcov n)) (by positivity)) hF hν
  refine isGibbsMeasure_iff_le.2 ⟨ρ / 2, half_pos hρ, fun ε hε hle ↦ ?_⟩
  obtain ⟨D₂, _, hlo⟩ := exists_le_real_of_mapClusterPt hT hspec hρ hC₀
    (show 0 < 2 * c by positivity) hK hM hwin hE hne hcov (fun n ↦ hCρ _ _ (hs n)) hF hν hε
  refine ⟨max 1 (max D₁ D₂), le_max_left _ _, fun x n _ ↦ ⟨?_, (hup ε hle x n).trans ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    refine (hlo x n).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    exact (le_max_right _ _).trans (le_max_right _ _)
  · gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)

end ClusterPoints

section Expansive

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {δ : ℝ}

/-- The common form of the results for expansive homeomorphisms and positively expansive maps: at
every small scale, weak limits of orbit averages on maximal separated sets are Gibbs measures. -/
private theorem exists_forall_isGibbsMeasure_of_mapClusterPt {T : X → X} (hT : Continuous T)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ)
    (hP : topologicalPressure T φ ≠ ⊤) (hδ : 0 < δ)
    (hwin : ∀ η > 0, ∃ m : ℕ, ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ δ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    (hlow : ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ (s : ℕ → Finset X) (hne : ∀ n, (s n).Nonempty),
      (∀ n, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ ρ} (n + 1)) (s n : Set X)) →
      (∀ n, IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (n + 1) (s n : Set X)) →
      ∀ F ≤ atTop, ∀ ν : ProbabilityMeasure X,
        MapClusterPt ν F (fun n ↦
          ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
            (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩) →
        ν ∈ invariantProbabilities T ∧ IsGibbsMeasure T φ ν := by
  obtain ⟨ε₁, hε₁, K, -, hK⟩ := hasBowenProperty_iff.1 hφ
  obtain ⟨ε₀, hε₀, C, hC, hlow⟩ := hlow
  refine ⟨min δ (min (ε₁ / 2) (ε₀ / 4)), by positivity,
    fun ρ hρ hle s hne hs hcov F hF ν hν ↦
      ⟨mem_invariantProbabilities_of_mapClusterPt_measureOrbitAverage hT hF hν, ?_⟩⟩
  have hρδ : ρ ≤ δ := hle.trans (min_le_left _ _)
  have hρ₁ : ρ ≤ ε₁ / 2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₀ : ρ ≤ ε₀ / 4 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine isGibbsMeasure_of_mapClusterPt (K := K) hT hspec
    (fun x ↦ neg_le_iff_add_nonneg.1 (φ.neg_norm_le_apply x)) hφ hP hρ (fun n x y h ↦ ?_)
    (fun η hη ↦ (hwin η hη).imp fun m hm N x y h ↦ hm N x y fun i hi ↦ (h i hi).trans hρδ)
    ⟨C, hC, hlow _ (by positivity) (by linarith)⟩ hne hs hcov hF hν
  linarith [le_of_abs_le (hK n fun j hj ↦ (h j hj).trans (by linarith : 2 * ρ ≤ ε₁))]

/-- An invariant Gibbs measure exists as soon as the weak limits above are Gibbs measures at some
scale. -/
private theorem exists_isGibbsMeasure_of_forall [T0Space X] [Nonempty X] {T : X → X}
    (hT : Continuous T) (φ : C(X, ℝ))
    (h : ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ (s : ℕ → Finset X) (hne : ∀ n, (s n).Nonempty),
      (∀ n, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ ρ} (n + 1)) (s n : Set X)) →
      (∀ n, IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (n + 1) (s n : Set X)) →
      ∀ F ≤ atTop, ∀ ν : ProbabilityMeasure X,
        MapClusterPt ν F (fun n ↦
          ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
            (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩) →
        ν ∈ invariantProbabilities T ∧ IsGibbsMeasure T φ ν) :
    ∃ ν : ProbabilityMeasure X, IsGibbsMeasure T φ ν ∧ IsEquilibriumState T φ ν := by
  obtain ⟨ρ, hρ, h⟩ := h
  have : SetRel.IsSymm {p : X × X | dist p.1 p.2 ≤ ρ} :=
    ⟨fun x y h ↦ by simpa [dist_comm] using h⟩
  choose s _ hs hcov using fun n : ℕ ↦ exists_isSeparated_isDynCoverOf (T := T) isCompact_univ
    (mapsTo_univ T univ) (Metric.uniformity_basis_dist_le.mem_of_mem hρ) (n + 1)
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨y, hy, -⟩ := hcov n (mem_univ (Classical.arbitrary X))
    exact ⟨y, hy⟩
  obtain ⟨ν, -, hν⟩ := (isCompact_univ (X := ProbabilityMeasure X)).exists_mapClusterPt
    (f := atTop) (u := fun n ↦
    (⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
      (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩ :
        ProbabilityMeasure X)) (by simp)
  obtain ⟨hinv, hG⟩ := h ρ hρ le_rfl s hne hs hcov atTop le_rfl ν hν
  exact ⟨ν, hG, hG.isEquilibriumState hinv hT φ.continuous⟩

/-- **Bowen's construction of a Gibbs measure.** Let `T` be an expansive homeomorphism of a compact
metric space with weak specification and `φ` a continuous potential with the Bowen property. For
every small scale `ρ`, let `s n` be maximal `(n + 1, ρ)`-separated sets, that is, sets that are
separated and span. Weight each point `x` of `s n` by `exp (S_(n+1) φ x)`, normalize, and average
along the orbits for `n + 1` steps. Every weak cluster point of these measures as `n → ∞` is
invariant and is a Gibbs measure for `φ`. -/
theorem IsExpansive.exists_forall_isGibbsMeasure_of_mapClusterPt {T : Equiv.Perm X}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ (s : ℕ → Finset X) (hne : ∀ n, (s n).Nonempty),
      (∀ n, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ ρ} (n + 1)) (s n : Set X)) →
      (∀ n, IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (n + 1) (s n : Set X)) →
      ∀ F ≤ atTop, ∀ ν : ProbabilityMeasure X,
        MapClusterPt ν F (fun n ↦
          ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
            (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩) →
        ν ∈ invariantProbabilities T ∧ IsGibbsMeasure T φ ν :=
  have : Nonempty X := hspec.nonempty
  TauCeti.exists_forall_isGibbsMeasure_of_mapClusterPt hT hspec φ hφ
    (fun hP ↦ (h.coverEntropy_lt_top hT hT' hδ).ne
      ((topologicalPressure_continuousMap_eq_top_iff T φ).1 hP)) hδ
    (fun _ hη ↦ h.exists_forall_dist_iterate_lt hT hT' hη)
    (h.exists_le_pressureNetSum hδ hT hT' φ hφ)

/-- **Bowen's construction of a Gibbs measure, one-sided form.** The weak cluster points of
`TauCeti.IsExpansive.exists_forall_isGibbsMeasure_of_mapClusterPt` are invariant Gibbs measures also
for a positively expansive continuous map. -/
theorem IsPositivelyExpansive.exists_forall_isGibbsMeasure_of_mapClusterPt {T : X → X}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ (s : ℕ → Finset X) (hne : ∀ n, (s n).Nonempty),
      (∀ n, SetRel.IsSeparated (dynEntourage T {p | dist p.1 p.2 ≤ ρ} (n + 1)) (s n : Set X)) →
      (∀ n, IsDynCoverOf T univ {p | dist p.1 p.2 ≤ ρ} (n + 1) (s n : Set X)) →
      ∀ F ≤ atTop, ∀ ν : ProbabilityMeasure X,
        MapClusterPt ν F (fun n ↦
          ⟨measureOrbitAverage T (gibbsFinsetProbability (s n) (hne n) (birkhoffSum T φ (n + 1)))
            (n + 1), isProbabilityMeasure_measureOrbitAverage hT.measurable _ n.succ_ne_zero⟩) →
        ν ∈ invariantProbabilities T ∧ IsGibbsMeasure T φ ν :=
  have : Nonempty X := hspec.nonempty
  TauCeti.exists_forall_isGibbsMeasure_of_mapClusterPt hT hspec φ hφ
    (fun hP ↦ (h.coverEntropy_lt_top hT hδ).ne
      ((topologicalPressure_continuousMap_eq_top_iff T φ).1 hP)) hδ
    (fun _ hη ↦ (h.exists_forall_dist_iterate_lt hT hη).imp fun _ hm N x y hxy i _ ↦ hm N x y hxy i)
    (h.exists_le_pressureNetSum hδ hT φ hφ)

/-- **Existence in Bowen's theorem.** For an expansive homeomorphism of a compact metric space with
weak specification, every continuous potential with the Bowen property has an equilibrium state that
is a Gibbs measure. -/
theorem IsExpansive.exists_isGibbsMeasure_isEquilibriumState {T : Equiv.Perm X}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ν : ProbabilityMeasure X, IsGibbsMeasure T φ ν ∧ IsEquilibriumState T φ ν :=
  have : Nonempty X := hspec.nonempty
  have : T0Space X := ⟨fun x y hxy ↦ h.eq_of_forall_dist_le fun n ↦ by
    have hc : Continuous (T ^ n) := by
      cases n with
      | ofNat n => simpa [← Equiv.Perm.iterate_eq_pow] using hT.iterate n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, ← Equiv.Perm.iterate_eq_pow]
        exact Continuous.iterate hT' (n + 1)
    exact (Metric.inseparable_iff.1 (hxy.map hc)).trans_le hδ.le⟩
  exists_isGibbsMeasure_of_forall hT φ
    (h.exists_forall_isGibbsMeasure_of_mapClusterPt hδ hT hT' hspec φ hφ)

/-- **Existence in Bowen's theorem, one-sided form.** For a positively expansive continuous map of
a compact metric space with weak specification, every continuous potential with the Bowen property
has an equilibrium state that is a Gibbs measure. -/
theorem IsPositivelyExpansive.exists_isGibbsMeasure_isEquilibriumState {T : X → X}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ν : ProbabilityMeasure X, IsGibbsMeasure T φ ν ∧ IsEquilibriumState T φ ν :=
  have : Nonempty X := hspec.nonempty
  have : T0Space X := ⟨fun _ _ hxy ↦ h.eq_of_forall_dist_le fun n ↦
    (Metric.inseparable_iff.1 (hxy.map (hT.iterate n))).trans_le hδ.le⟩
  exists_isGibbsMeasure_of_forall hT φ
    (h.exists_forall_isGibbsMeasure_of_mapClusterPt hδ hT hspec φ hφ)

/-- For an expansive homeomorphism with weak specification, the continuous potentials that have an
invariant Gibbs probability are exactly those with the Bowen property. -/
theorem IsExpansive.exists_isGibbsMeasure_iff_hasBowenProperty {T : Equiv.Perm X}
    (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) :
    (∃ ν ∈ invariantProbabilities T, IsGibbsMeasure T φ (ν : Measure X)) ↔ HasBowenProperty T φ :=
  ⟨fun ⟨_, _, hν⟩ ↦ hν.hasBowenProperty, fun hφ ↦
    let ⟨ν, hν, he⟩ := h.exists_isGibbsMeasure_isEquilibriumState hδ hT hT' hspec φ hφ
    ⟨ν, he.mem_invariantProbabilities, hν⟩⟩

/-- For a positively expansive continuous map with weak specification, the continuous potentials
that have an invariant Gibbs probability are exactly those with the Bowen property. -/
theorem IsPositivelyExpansive.exists_isGibbsMeasure_iff_hasBowenProperty {T : X → X}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T)
    (hspec : HasWeakSpecification T) (φ : C(X, ℝ)) :
    (∃ ν ∈ invariantProbabilities T, IsGibbsMeasure T φ (ν : Measure X)) ↔ HasBowenProperty T φ :=
  ⟨fun ⟨_, _, hν⟩ ↦ hν.hasBowenProperty, fun hφ ↦
    let ⟨ν, hν, he⟩ := h.exists_isGibbsMeasure_isEquilibriumState hδ hT hspec φ hφ
    ⟨ν, he.mem_invariantProbabilities, hν⟩⟩

end Expansive

end TauCeti
