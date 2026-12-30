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
`TauCeti.exists_forall_coverMincard_le_mul_exp_pow`, if every `localStableSet T y ε` has entropy
less than `b`, each fiber about `z ∈ M` has cardinality at most `C * exp b ^ n`, independent of `n`
and `z`. Combining this with `Dynamics.IsDynNetIn.sum_le_coverMincard_mul` bounds the pressure sum
at scale `η` by `C * exp b ^ n` times that at scale `δ`
(`TauCeti.exists_pressureNetSum_le_mul_exp_pow_mul`). When `T` is entropy-expansive at scale `ε`,
this holds for every `b > 0`
(`TauCeti.IsEntropyExpansive.exists_pressureNetSum_le_mul_exp_pow_mul`); letting `b → 0` bounds
the `η`-scale growth rate by the `δ`-scale rate, and taking the supremum over `η > 0` identifies
the latter with topological pressure.

Together with `TauCeti.exists_le_pressureNetSum_of_forall_eq_netPressureEntourage`, this yields
uniform exponential lower bounds for pressure sums and net cardinalities of continuous potentials
with the Bowen property on nonempty compact pseudometric spaces when `ε > 0`.

## Main results

* `TauCeti.exists_pressureNetSum_le_mul_exp_pow_mul`: finite-horizon comparison between pressure
  sums at any scale `η > 0` and any scale `δ ≥ 0` with `2 * δ ≤ ε` when every local stable set at
  scale `ε` has entropy less than `b`, with constant independent of `φ`, `δ`, and `n`.
* `TauCeti.IsEntropyExpansive.exists_pressureNetSum_le_mul_exp_pow_mul`: the entropy-expansive
  specialization for every `b > 0`, with constant independent of `φ`, `δ`, and `n`.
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

/-- **Finite-horizon scale comparison under a local entropy bound.** If `T` is a continuous map of
a compact pseudometric space whose local stable sets at scale `ε` all have entropy less than `b`,
then for every `η > 0` there exists `C > 0` (independent of `φ`, `δ`, and `n`) such that for every
potential `φ : X → ℝ`, every `δ ≥ 0` with `2 * δ ≤ ε`, and every `n`, the pressure sum at scale `η`
is bounded by `C * exp b ^ n` times the pressure sum at scale `δ`. -/
theorem exists_pressureNetSum_le_mul_exp_pow_mul (hT : Continuous T) {ε η : ℝ} (hη : 0 < η)
    {b : EReal} (hb : ∀ y, coverEntropy T (localStableSet T y ε) < b) :
    ∃ C : ℕ, 0 < C ∧ ∀ (φ : X → ℝ) (δ : ℝ), 0 ≤ δ → 2 * δ ≤ ε → ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ η} n ≤
        (C : ℝ≥0∞) * (EReal.exp b ^ n * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n) := by
  classical
  rcases lt_or_ge ε 0 with hε | hε
  · exact ⟨1, one_pos, fun _ δ hδ hδε ↦ absurd (by linarith : 0 ≤ ε) hε.not_ge⟩
  obtain ⟨C, hC₀, hC⟩ := exists_forall_coverMincard_le_mul_exp_pow hT hε hb hη
  refine ⟨C, hC₀, fun φ δ hδ hδε n ↦ pressureNetSum_le_iff.2 fun E hE ↦ ?_⟩
  let U : SetRel X X := {p | dist p.1 p.2 ≤ δ}
  have : U.IsRefl := ⟨fun x ↦ by simp [U, hδ]⟩
  have : U.IsSymm := ⟨fun x y hxy ↦ by simpa [U, dist_comm] using hxy⟩
  obtain ⟨M, -, hMnet, hMcov⟩ := exists_subset_isDynNetIn_of_finset (T := T) (U := U) (n := n)
    (subset_univ (E : Set X)) (birkhoffSum T φ n)
  choose f hfM hfball hfw using fun y : {y // y ∈ E} ↦ hMcov y y.property
  let g (y : X) : X := if hy : y ∈ E then f ⟨y, hy⟩ else y
  have hgM : ∀ y ∈ E, g y ∈ M := fun y hy ↦ by simp [g, hy, hfM ⟨y, hy⟩]
  let w (y : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (birkhoffSum T φ n y))
  have hfiber (z : X) : ∑ y ∈ E with g y = z, w y ≤ (C : ℝ≥0∞) * EReal.exp b ^ n * w z := by
    have hFsub : ((E.filter fun y ↦ g y = z : Finset X) : Set X) ⊆
        {y | ∀ k < n, dist (T^[k] z) (T^[k] y) ≤ ε} := fun y hy k hk ↦ by
      obtain ⟨hyE, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      simp only [g, hyE, ↓reduceDIte]
      obtain ⟨u, hyu, huz⟩ := mem_dynEntourage.1 (SetRel.mem_ball.1 (hfball ⟨y, hyE⟩)) k hk
      simp only [U, mem_ofPred_eq] at hyu huz
      linarith [dist_triangle (T^[k] (f ⟨y, hyE⟩)) u (T^[k] y),
        dist_comm (T^[k] (f ⟨y, hyE⟩)) u, dist_comm u (T^[k] y), hyu, huz]
    have hFnet : IsDynNetIn T {y | ∀ k < n, dist (T^[k] z) (T^[k] y) ≤ ε}
        {p | dist p.1 p.2 < η} n (E.filter fun y ↦ g y = z) :=
      ⟨hFsub, (hE.of_entourage_subset (U := {p | dist p.1 p.2 < η})
        fun _ (hp : _ < _) ↦ hp.le).2.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))⟩
    refine (hFnet.sum_le_coverMincard_mul (c := w z) fun y hy ↦ ?_).trans
      (mul_le_mul_left (hC n z) _)
    obtain ⟨hyE, rfl⟩ := Finset.mem_filter.1 hy
    simp only [w, g, hyE, ↓reduceDIte]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hfw ⟨y, hyE⟩))
  calc ∑ y ∈ E, w y
      = ∑ z ∈ M, ∑ y ∈ E with g y = z, w y := (Finset.sum_fiberwise_of_maps_to hgM w).symm
    _ ≤ ∑ z ∈ M, (C : ℝ≥0∞) * EReal.exp b ^ n * w z := Finset.sum_le_sum fun z _ ↦ hfiber z
    _ = (C : ℝ≥0∞) * (EReal.exp b ^ n * ∑ z ∈ M, w z) := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ (C : ℝ≥0∞) * (EReal.exp b ^ n * pressureNetSum T φ U n) := by
        gcongr; exact hMnet.sum_le_pressureNetSum

/-- **Finite-horizon scale comparison for entropy-expansive maps.** If `T` is a continuous map of a
compact pseudometric space which is entropy-expansive at scale `ε`, then for every `η > 0` and
every `b > 0` there exists `C > 0` (independent of `φ`, `δ`, and `n`) such that for every potential
`φ : X → ℝ`, every `δ ≥ 0` with `2 * δ ≤ ε`, and every `n`, the pressure sum at scale `η` is
bounded by `C * exp b ^ n` times the pressure sum at scale `δ`. -/
theorem IsEntropyExpansive.exists_pressureNetSum_le_mul_exp_pow_mul {ε η b : ℝ}
    (h : IsEntropyExpansive T ε) (hT : Continuous T) (hη : 0 < η) (hb : 0 < b) :
    ∃ C : ℕ, 0 < C ∧ ∀ (φ : X → ℝ) (δ : ℝ), 0 ≤ δ → 2 * δ ≤ ε → ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ η} n ≤
        (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n) :=
  TauCeti.exists_pressureNetSum_le_mul_exp_pow_mul hT hη fun y ↦ by
    rw [isEntropyExpansive_def.1 h y]
    exact EReal.coe_pos.2 hb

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
    obtain ⟨C, _, hC⟩ := h.exists_pressureNetSum_le_mul_exp_pow_mul hT hη hb
    calc netPressureEntourage T φ {p | dist p.1 p.2 ≤ η}
        ≤ expGrowthSup ((fun n ↦ EReal.exp (b : EReal) ^ n) *
            pressureNetSum T φ {p | dist p.1 p.2 ≤ δ}) := by
          rw [netPressureEntourage_def]
          exact expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C)
            (.of_forall (hC φ δ hδ.le hδε))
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
