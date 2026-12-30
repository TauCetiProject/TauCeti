/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
import Mathlib.Algebra.Order.GroupWithZero.Finset

/-!
# Spatially weighted interaction norms for quantum spin systems

For an interaction `Φ : Interaction ℂ L S` on a pseudometric site set `L`, a finite region `Λ`,
and a decay rate `μ : ℝ`, the **per-site spatially weighted interaction norm** at `u : L` is

`Φ.siteWeightedNorm Λ μ u = ∑_{Z ⊆ Λ, u ∈ Z} ‖Φ Z‖ |Z| exp(μ diam Z)`,

and the **spatially weighted interaction norm** on `Λ` is

`N_μ(Φ) = Φ.weightedNorm Λ μ = max_{u ∈ Λ} Φ.siteWeightedNorm Λ μ u`

(with `0` on the empty region). Here local matrix algebras carry the Euclidean (`ℓ²`) operator
norm. This file establishes monotonicity in the region and decay rate, subadditivity, subtraction
bounds, absolute homogeneity under real scaling, and non-increase under restriction.

For time-dependent Heisenberg evolution and Duhamel comparison see
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.TimeEvolution`; for conditional-expectation
localization see `TauCeti.Analysis.CStarAlgebra.QuantumSpin.Expectation`; for the finite-volume
Lieb–Robinson bounds see `TauCeti.Analysis.CStarAlgebra.QuantumSpin.LiebRobinson.Bound`.

## Main definitions

* `QuantumSpin.Interaction.siteWeightedNorm`: per-site weighted interaction norm at `u`.
* `QuantumSpin.Interaction.weightedNorm`: maximum over `u ∈ Λ` of `siteWeightedNorm`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, (7.12)–(7.13), p. 37.
* B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Comm.
  Math. Phys. **265** (2006), 119–130.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.QuantumSpin.Interaction

variable {L S : Type*} [PseudoMetricSpace L] [DecidableEq L] [Fintype S] [DecidableEq S]

/-- The **per-site spatially weighted interaction norm** at site `u` in region `Λ` with decay rate
`μ`: `∑_{Z ⊆ Λ, u ∈ Z} ‖Φ Z‖ |Z| exp(μ diam Z)`. -/
def siteWeightedNorm (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) : ℝ :=
  ∑ Z ∈ Λ.powerset.filter (u ∈ ·), ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))

/-- Definitional formula for `siteWeightedNorm`. -/
theorem siteWeightedNorm_def (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    Φ.siteWeightedNorm Λ μ u =
      ∑ Z ∈ Λ.powerset.filter (u ∈ ·), ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L)) :=
  (rfl)

/-- The **spatially weighted interaction norm** on a finite region `Λ` with decay rate `μ`:
`N_μ(Φ) = max_{u ∈ Λ} ∑_{Z ⊆ Λ, u ∈ Z} ‖Φ Z‖ |Z| exp(μ diam Z)` (and `0` when `Λ` is empty). -/
def weightedNorm (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) : ℝ :=
  if h : Λ.Nonempty then Λ.sup' h (Φ.siteWeightedNorm Λ μ) else 0

/-- Definitional formula for `weightedNorm`. -/
theorem weightedNorm_def (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    Φ.weightedNorm Λ μ = if h : Λ.Nonempty then Λ.sup' h (Φ.siteWeightedNorm Λ μ) else 0 :=
  (rfl)

/-- The per-site weighted norm is nonnegative. -/
theorem siteWeightedNorm_nonneg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    0 ≤ Φ.siteWeightedNorm Λ μ u :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The per-site weighted norm on the empty region vanishes. -/
@[simp]
theorem siteWeightedNorm_empty (Φ : Interaction ℂ L S) (μ : ℝ) (u : L) :
    Φ.siteWeightedNorm ∅ μ u = 0 := by
  simp [siteWeightedNorm_def, Finset.filter_singleton]

/-- The per-site weighted norm of the zero interaction vanishes. -/
@[simp]
theorem siteWeightedNorm_zero (Λ : Finset L) (μ : ℝ) (u : L) :
    (0 : Interaction ℂ L S).siteWeightedNorm Λ μ u = 0 := by
  simp [siteWeightedNorm_def]

/-- The per-site weighted norm is invariant under negation. -/
@[simp]
theorem siteWeightedNorm_neg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    (-Φ).siteWeightedNorm Λ μ u = Φ.siteWeightedNorm Λ μ u := by
  simp [siteWeightedNorm_def]

/-- The per-site weighted norm is absolutely homogeneous under real scaling:
`N(c • Φ) = |c| N(Φ)`. -/
@[simp]
theorem siteWeightedNorm_smul (c : ℝ) (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    (c • Φ).siteWeightedNorm Λ μ u = |c| * Φ.siteWeightedNorm Λ μ u := by
  simp only [siteWeightedNorm_def, smul_apply, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Z _ => by ring

/-- The per-site weighted norm is subadditive. -/
theorem siteWeightedNorm_add_le (Φ Ψ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    (Φ + Ψ).siteWeightedNorm Λ μ u ≤ Φ.siteWeightedNorm Λ μ u + Ψ.siteWeightedNorm Λ μ u := by
  rw [siteWeightedNorm_def, siteWeightedNorm_def, siteWeightedNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Z _ => ?_
  have htri := norm_add_le (Φ Z) (Ψ Z)
  have hfac : 0 ≤ (Z.card : ℝ) * Real.exp (μ * Metric.diam (Z : Set L)) := by positivity
  rw [add_apply, mul_assoc, mul_assoc, mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right htri hfac

/-- Triangle inequality for the per-site weighted norm of a difference. -/
theorem siteWeightedNorm_sub_le (Φ Ψ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    (Φ - Ψ).siteWeightedNorm Λ μ u ≤ Φ.siteWeightedNorm Λ μ u + Ψ.siteWeightedNorm Λ μ u := by
  rw [sub_eq_add_neg, ← Ψ.siteWeightedNorm_neg Λ μ u]
  exact siteWeightedNorm_add_le Φ (-Ψ) Λ μ u

/-- The per-site weighted norm is monotone in the region. -/
theorem siteWeightedNorm_mono_region (Φ : Interaction ℂ L S) {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂)
    (μ : ℝ) (u : L) : Φ.siteWeightedNorm Λ₁ μ u ≤ Φ.siteWeightedNorm Λ₂ μ u :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.powerset_mono.2 h)) fun _ _ _ => by positivity

/-- The per-site weighted norm is monotone in the decay rate `μ`. -/
theorem siteWeightedNorm_mono_rate (Φ : Interaction ℂ L S) (Λ : Finset L) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (u : L) : Φ.siteWeightedNorm Λ μ₁ u ≤ Φ.siteWeightedNorm Λ μ₂ u := by
  refine Finset.sum_le_sum fun Z _ => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right hμ Metric.diam_nonneg

/-- Restricting an interaction to a subregion does not increase its per-site weighted norm. -/
theorem siteWeightedNorm_restrict_le (Φ : Interaction ℂ L S) (Λ₀ Λ : Finset L) (μ : ℝ) (u : L) :
    (Φ.restrict Λ₀).siteWeightedNorm Λ μ u ≤ Φ.siteWeightedNorm Λ μ u := by
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [restrict_apply]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_mul]; positivity

/-- The weighted interaction norm is nonnegative. -/
theorem weightedNorm_nonneg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    0 ≤ Φ.weightedNorm Λ μ := by
  rw [weightedNorm_def]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact (Φ.siteWeightedNorm_nonneg Λ μ u).trans (Finset.le_sup' _ hu)
  · exact le_rfl

/-- The weighted interaction norm on the empty region vanishes. -/
@[simp]
theorem weightedNorm_empty (Φ : Interaction ℂ L S) (μ : ℝ) : Φ.weightedNorm ∅ μ = 0 := by
  simp [weightedNorm_def]

/-- For `u ∈ Λ`, the per-site norm at `u` is bounded by the weighted norm on `Λ`. -/
theorem siteWeightedNorm_le_weightedNorm (Φ : Interaction ℂ L S) {Λ : Finset L} (μ : ℝ) {u : L}
    (hu : u ∈ Λ) : Φ.siteWeightedNorm Λ μ u ≤ Φ.weightedNorm Λ μ := by
  have hne : Λ.Nonempty := ⟨u, hu⟩
  rw [weightedNorm_def, dite_eq_left hne]
  exact Finset.le_sup' (Φ.siteWeightedNorm Λ μ) hu

/-- Characterization of upper bounds `a ≥ 0` on the weighted interaction norm. -/
theorem weightedNorm_le_iff (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Φ.weightedNorm Λ μ ≤ a ↔ ∀ u ∈ Λ, Φ.siteWeightedNorm Λ μ u ≤ a := by
  rw [weightedNorm_def]
  split_ifs with h
  · exact Finset.sup'_le_iff h _
  · simp [Finset.not_nonempty_iff_eq_empty.1 h, ha]

/-- The weighted interaction norm is monotone in the region. -/
theorem weightedNorm_mono_region (Φ : Interaction ℂ L S) {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂)
    (μ : ℝ) : Φ.weightedNorm Λ₁ μ ≤ Φ.weightedNorm Λ₂ μ :=
  (Φ.weightedNorm_le_iff Λ₁ μ (Φ.weightedNorm_nonneg Λ₂ μ)).2 fun u hu =>
    (Φ.siteWeightedNorm_mono_region h μ u).trans (Φ.siteWeightedNorm_le_weightedNorm μ (h hu))

/-- The weighted interaction norm is monotone in the decay rate `μ`. -/
theorem weightedNorm_mono_rate (Φ : Interaction ℂ L S) (Λ : Finset L) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) : Φ.weightedNorm Λ μ₁ ≤ Φ.weightedNorm Λ μ₂ :=
  (Φ.weightedNorm_le_iff Λ μ₁ (Φ.weightedNorm_nonneg Λ μ₂)).2 fun u hu =>
    (Φ.siteWeightedNorm_mono_rate Λ hμ u).trans (Φ.siteWeightedNorm_le_weightedNorm μ₂ hu)

/-- The weighted interaction norm of the zero interaction vanishes. -/
@[simp]
theorem weightedNorm_zero (Λ : Finset L) (μ : ℝ) : (0 : Interaction ℂ L S).weightedNorm Λ μ = 0 :=
  le_antisymm ((weightedNorm_le_iff _ _ _ le_rfl).2 fun _ _ => by simp)
    (weightedNorm_nonneg _ _ _)

/-- The weighted interaction norm is invariant under negation. -/
@[simp]
theorem weightedNorm_neg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (-Φ).weightedNorm Λ μ = Φ.weightedNorm Λ μ := by
  simp only [weightedNorm_def, siteWeightedNorm_neg]

/-- The weighted interaction norm is subadditive. -/
theorem weightedNorm_add_le (Φ Ψ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (Φ + Ψ).weightedNorm Λ μ ≤ Φ.weightedNorm Λ μ + Ψ.weightedNorm Λ μ :=
  ((Φ + Ψ).weightedNorm_le_iff Λ μ
    (add_nonneg (Φ.weightedNorm_nonneg Λ μ) (Ψ.weightedNorm_nonneg Λ μ))).2 fun u hu =>
    (siteWeightedNorm_add_le Φ Ψ Λ μ u).trans
      (add_le_add (Φ.siteWeightedNorm_le_weightedNorm μ hu)
        (Ψ.siteWeightedNorm_le_weightedNorm μ hu))

/-- Triangle inequality for the weighted interaction norm of a difference. -/
theorem weightedNorm_sub_le (Φ Ψ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (Φ - Ψ).weightedNorm Λ μ ≤ Φ.weightedNorm Λ μ + Ψ.weightedNorm Λ μ := by
  rw [sub_eq_add_neg, ← Ψ.weightedNorm_neg Λ μ]
  exact weightedNorm_add_le Φ (-Ψ) Λ μ

/-- The weighted interaction norm is absolutely homogeneous under real scaling:
`N(c • Φ) = |c| N(Φ)`. -/
@[simp]
theorem weightedNorm_smul (c : ℝ) (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (c • Φ).weightedNorm Λ μ = |c| * Φ.weightedNorm Λ μ := by
  rw [weightedNorm_def, weightedNorm_def]
  split_ifs with h
  · rw [Finset.mul₀_sup' (abs_nonneg c)]
    exact Finset.sup'_congr h rfl fun u _ => siteWeightedNorm_smul c Φ Λ μ u
  · simp

/-- Restricting an interaction to a subregion does not increase its weighted norm. -/
theorem weightedNorm_restrict_le (Φ : Interaction ℂ L S) (Λ₀ Λ : Finset L) (μ : ℝ) :
    (Φ.restrict Λ₀).weightedNorm Λ μ ≤ Φ.weightedNorm Λ μ :=
  ((Φ.restrict Λ₀).weightedNorm_le_iff Λ μ (Φ.weightedNorm_nonneg Λ μ)).2 fun u hu =>
    (Φ.siteWeightedNorm_restrict_le Λ₀ Λ μ u).trans (Φ.siteWeightedNorm_le_weightedNorm μ hu)

end TauCeti.QuantumSpin.Interaction
