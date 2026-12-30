/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Expansive.EntropyExpansive
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Data.EReal.Operations
import TauCeti.Dynamics.Entropy.Pressure.LowerBound
import TauCeti.Dynamics.TopologicalEntropy.NetCover
import TauCeti.Dynamics.TopologicalEntropy.OrbitTracking

/-!
# Pressure of entropy-expansive maps at a single scale

Let `T` be a continuous map of a compact pseudometric space which is entropy-expansive at scale
`ε`. At every positive scale `δ` with `2 * δ ≤ ε`, the topological pressure of any potential
`φ : X → ℝ` equals the exponential growth rate of the pressure sums at the closed entourage
`{p | dist p.1 p.2 ≤ δ}` (`TauCeti.IsEntropyExpansive.topologicalPressure_eq_netPressureEntourage`).

From any finite `(n, η)`-net `E`, a greedy selection ordered by decreasing Birkhoff sum
(`Dynamics.exists_subset_isDynNetIn_of_finset`) extracts an `(n, δ)`-net `M ⊆ E` such that every
`y ∈ E` stays within `2 * δ ≤ ε` of some `z ∈ M` of at least as large weight. By
`TauCeti.exists_forall_coverMincard_le_mul_exp_pow`, for every `b > 0` each fiber about `z ∈ M` has
cardinality at most `C * exp b ^ n`, independent of `n` and `z`. Thus the pressure sum at scale `η`
is at most `C * exp b ^ n` times that at scale `δ`
(`TauCeti.IsEntropyExpansive.exists_pressureNetSum_le_mul_exp_pow_mul`), and letting `b → 0`
identifies the growth rates.

Together with `TauCeti.exists_le_pressureNetSum_of_forall_eq_netPressureEntourage`, this yields
uniform exponential lower bounds for pressure sums and net cardinalities of continuous potentials
with the Bowen property on nonempty compact pseudometric spaces when `ε > 0`.

## Main results

* `TauCeti.IsEntropyExpansive.exists_pressureNetSum_le_mul_exp_pow_mul`: finite-horizon comparison
  between pressure sums at any scale `η > 0` and any scale `δ ≥ 0` with `2 * δ ≤ ε`.
* `TauCeti.IsEntropyExpansive.topologicalPressure_eq_netPressureEntourage`: the pressure of an
  entropy-expansive map at scale `ε` is computed at every closed scale `0 < δ` with `2 * δ ≤ ε`.
* `TauCeti.IsEntropyExpansive.exists_le_pressureNetSum`: on a nonempty compact pseudometric space
  with `ε > 0`, uniform exponential lower bound
  `exp (n P) ≤ C * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n` for small `δ`.
* `TauCeti.IsEntropyExpansive.exists_le_netMaxcard`: the case `φ = 0` on a nonempty compact
  pseudometric space with `ε > 0`, bounding `netMaxcard` below by `C⁻¹ * exp (n h)`.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
-/

public section

open Dynamics ExpGrowth Filter Set
open scoped ENNReal SetRel

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X}

omit [CompactSpace X] in
/-- Bound the total weight of a fiber of an `(n, η)`-net lying inside the `(n, ε)`-Bowen ball
about `z` using the uniform covering bound `hC`. -/
private theorem sum_fiber_le_of_coverMincard_le [DecidableEq X] {ε η b : ℝ} {C n : ℕ}
    {E : Finset X} (hE : IsDynNetIn T univ {p | dist p.1 p.2 ≤ η} n E)
    (hC : ∀ z : X, (coverMincard T {w | ∀ k < n, dist (T^[k] z) (T^[k] w) ≤ ε}
      {p | dist p.1 p.2 < η} n : ℝ≥0∞) ≤ (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n)
    (w : X → ℝ≥0∞) (g : X → X) (z : X)
    (hdist : ∀ y ∈ E, ∀ k < n, dist (T^[k] (g y)) (T^[k] y) ≤ ε)
    (hw : ∀ y ∈ E, w y ≤ w (g y)) :
    ∑ y ∈ E with g y = z, w y ≤ (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z := by
  classical
  let F : Finset X := E.filter fun y ↦ g y = z
  have hFsub : (F : Set X) ⊆ {y | ∀ k < n, dist (T^[k] z) (T^[k] y) ≤ ε} := by
    intro y hy k hk
    obtain ⟨hyE, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    exact hdist y hyE k hk
  have hsub : {p : X × X | dist p.1 p.2 < η} ⊆ {p | dist p.1 p.2 ≤ η} :=
    fun _ (hp : _ < _) ↦ hp.le
  have hFnet : IsDynNetIn T {y | ∀ k < n, dist (T^[k] z) (T^[k] y) ≤ ε}
      {p | dist p.1 p.2 < η} n F :=
    ⟨hFsub, (hE.of_entourage_subset hsub).2.subset
      (Finset.coe_subset.2 (Finset.filter_subset _ _))⟩
  have hFcard : (F.card : ℝ≥0∞) ≤ (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n := by
    simpa only [ENat.toENNReal_coe] using
      (ENat.toENNReal_mono
        (hFnet.card_le_netMaxcard.trans (netMaxcard_le_coverMincard _ _ n))).trans (hC z)
  calc ∑ y ∈ F, w y
      ≤ ∑ _y ∈ F, w z := Finset.sum_le_sum fun y hy ↦ by
        obtain ⟨hyE, rfl⟩ := Finset.mem_filter.1 hy
        exact hw y hyE
    _ = (F.card : ℝ≥0∞) * w z := by simp
    _ ≤ (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z := by gcongr

/-- **Finite-horizon scale comparison for entropy-expansive maps.** If `T` is a continuous map of a
compact pseudometric space which is entropy-expansive at scale `ε`, then for every `δ ≥ 0` with
`2 * δ ≤ ε`, every `η > 0`, and every `b > 0`, the pressure sum at scale `η` is bounded by
`C * exp b ^ n` times the pressure sum at scale `δ`, with `C > 0` independent of `n`. -/
theorem IsEntropyExpansive.exists_pressureNetSum_le_mul_exp_pow_mul {ε δ η b : ℝ}
    (h : IsEntropyExpansive T ε) (hT : Continuous T) (φ : X → ℝ) (hδ : 0 ≤ δ) (hδε : 2 * δ ≤ ε)
    (hη : 0 < η) (hb : 0 < b) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ η} n ≤
        (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n) := by
  classical
  have hε : 0 ≤ ε := by linarith
  let U : SetRel X X := {p | dist p.1 p.2 ≤ δ}
  have : U.IsRefl := ⟨fun x ↦ by simp [U, hδ]⟩
  have : U.IsSymm := ⟨fun x y hxy ↦ by simpa [U, dist_comm] using hxy⟩
  obtain ⟨C, hC₀, hC⟩ := exists_forall_coverMincard_le_mul_exp_pow hT hε (b := (b : EReal))
    (fun y ↦ by rw [isEntropyExpansive_def.1 h y]; exact EReal.coe_pos.2 hb) hη
  refine ⟨C, hC₀, fun n ↦ pressureNetSum_le_iff.2 fun E hE ↦ ?_⟩
  obtain ⟨M, -, hMnet, hMcov⟩ := exists_subset_isDynNetIn_of_finset (T := T) (U := U) (n := n)
    (subset_univ (E : Set X)) (birkhoffSum T φ n)
  choose f hfM hfball hfw using fun y : {y // y ∈ E} ↦ hMcov y y.property
  let g (y : X) : X := if hy : y ∈ E then f ⟨y, hy⟩ else y
  have hgM : ∀ y ∈ E, g y ∈ M := fun y hy ↦ by simp [g, hy, hfM ⟨y, hy⟩]
  let w (y : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (birkhoffSum T φ n y))
  have hfiber (z : X) : ∑ y ∈ E with g y = z, w y ≤
      (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z :=
    sum_fiber_le_of_coverMincard_le hE (hC n) w g z
      (fun y hy k hk ↦ by
        simp only [g, hy, ↓reduceDIte]
        obtain ⟨u, hyu, huz⟩ := mem_dynEntourage.1 (SetRel.mem_ball.1 (hfball ⟨y, hy⟩)) k hk
        simp only [U, mem_ofPred_eq] at hyu huz
        linarith [dist_triangle (T^[k] (f ⟨y, hy⟩)) u (T^[k] y),
          dist_comm (T^[k] (f ⟨y, hy⟩)) u, dist_comm u (T^[k] y), hyu, huz])
      fun y hy ↦ by
        simp only [w, g, hy, ↓reduceDIte]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hfw ⟨y, hy⟩))
  calc ∑ y ∈ E, w y
      = ∑ z ∈ M, ∑ y ∈ E with g y = z, w y := (Finset.sum_fiberwise_of_maps_to hgM w).symm
    _ ≤ ∑ z ∈ M, (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z :=
        Finset.sum_le_sum fun z _ ↦ hfiber z
    _ = (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * ∑ z ∈ M, w z) := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * pressureNetSum T φ U n) := by
        gcongr
        exact hMnet.sum_le_pressureNetSum

/-- **Pressure of an entropy-expansive map at a single scale.** If `T` is a continuous map of a
compact pseudometric space which is entropy-expansive at scale `ε`, then for every `0 < δ` with
`2 * δ ≤ ε` the topological pressure of any potential `φ` is the growth rate of its pressure sums at
the closed entourage `{p | dist p.1 p.2 ≤ δ}`. -/
theorem IsEntropyExpansive.topologicalPressure_eq_netPressureEntourage {ε δ : ℝ}
    (h : IsEntropyExpansive T ε) (hT : Continuous T) (φ : X → ℝ) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) :
    topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
  refine le_antisymm ?_
    (netPressureEntourage_le_topologicalPressure (Metric.uniformity_basis_dist_le.mem_of_mem hδ))
  have hadd (b : ℝ) (hb : 0 < b) :
      topologicalPressure T φ ≤ (b : EReal) + netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
    rw [topologicalPressure_eq_iSup_basis Metric.uniformity_basis_dist_le]
    refine iSup₂_le fun η hη ↦ ?_
    obtain ⟨C, _, hC⟩ := h.exists_pressureNetSum_le_mul_exp_pow_mul hT φ hδ.le hδε hη hb
    calc netPressureEntourage T φ {p | dist p.1 p.2 ≤ η}
        ≤ expGrowthSup ((fun n ↦ EReal.exp (b : EReal) ^ n) *
            pressureNetSum T φ {p | dist p.1 p.2 ≤ δ}) := by
          rw [netPressureEntourage_def]
          exact expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C) (.of_forall hC)
      _ = (b : EReal) + netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
          rw [netPressureEntourage_def]
          exact expGrowthSup_mul_of_expGrowthInf_eq
            (by rw [expGrowthInf_pow, EReal.log_exp])
            (by rw [expGrowthSup_pow, EReal.log_exp])
  exact EReal.le_of_forall_pos_le_add fun b hb ↦ by simpa only [add_comm] using hadd b hb

/-- **Lower bound for pressure sums of entropy-expansive maps.** Let `T` be a continuous map of a
nonempty compact pseudometric space which is entropy-expansive at scale `ε > 0`, and `φ` a
continuous potential with the Bowen property and pressure `P`. At every small scale `δ`, the
pressure sums over the `(n, δ)`-nets are at least `C⁻¹ * exp (n * P)`, with `C` independent of `n`
and `δ`. -/
theorem IsEntropyExpansive.exists_le_pressureNetSum [Nonempty X] {ε : ℝ}
    (h : IsEntropyExpansive T ε) (hε : 0 < ε) (hT : Continuous T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n :=
  exists_le_pressureNetSum_of_forall_eq_netPressureEntourage hT φ hφ (h.coverEntropy_lt_top hT hε)
    (half_pos hε) fun _ hδ hδε ↦
      h.topologicalPressure_eq_netPressureEntourage hT φ hδ (by linarith)

/-- **Lower bound for the cardinality of nets of entropy-expansive maps.** For a continuous map of a
nonempty compact pseudometric space which is entropy-expansive at a positive scale and has
topological entropy `h`, at every small scale `δ` the largest cardinality of an `(n, δ)`-net is at
least `C⁻¹ * exp (n * h)`, with `C` independent of `n` and `δ`. -/
theorem IsEntropyExpansive.exists_le_netMaxcard [Nonempty X] {ε : ℝ}
    (h : IsEntropyExpansive T ε) (hε : 0 < ε) (hT : Continuous T) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (coverEntropy T univ).toReal)) ≤
        ENNReal.ofReal C * (netMaxcard T univ {p | dist p.1 p.2 ≤ δ} n : ℝ≥0∞) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_le_pressureNetSum hε hT 0 (hasBowenProperty_const T 0)

end TauCeti
