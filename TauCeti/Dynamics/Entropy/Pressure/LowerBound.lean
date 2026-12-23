/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
import TauCeti.Dynamics.Entropy.Pressure.Cover
import TauCeti.Dynamics.Entropy.Pressure.LowerGrowth
import TauCeti.Dynamics.Entropy.Pressure.Perturbation

/-!
# Exponential lower bounds for pressure sums at small scales

Let `T` be a continuous map of a nonempty compact metric space with finite entropy, and `φ` a
continuous potential with the Bowen property and pressure `P`. Suppose that `P` is the growth rate
of the pressure sums at every small scale. Then at every small scale `ε` the pressure sum `Z_n(ε)`
over the `(n, ε)`-nets (`TauCeti.pressureNetSum`) satisfies `exp (n P) ≤ C Z_n(ε)` for every `n`,
with `C` independent of `n` and `ε`.

By submultiplicativity, the mesh sum at the scale `4 ε` and time `n` is at least `exp (n P)`
(`TauCeti.exp_mul_netPressureEntourage_le_pressureMeshSum`), since the pressure is attained at the
scale `4 ε`. The Bowen balls of radius `2 ε` around a spanning set form a mesh cover, and by the
Bowen property its weights are at most a constant times those of the spanning set
(`TauCeti.pressureMeshSum_le_mul_pressureCoverSum`). A maximal net at the scale `ε` spans at the
scale `2 ε`.

Expansive maps satisfy both hypotheses; their case is in
`TauCeti.Dynamics.Expansive.Pressure.LowerBound`.

## Main results

* `TauCeti.exists_le_pressureNetSum_of_forall_eq_netPressureEntourage`: the lower bound for pressure
  sums of a map whose pressure is the growth rate of its pressure sums at every small scale.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics Set
open scoped ENNReal SetRel Uniformity

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- **Lower bound for pressure sums at small scales.** Let `T` be a continuous map of a nonempty
compact space with finite entropy, and `φ` a continuous potential with the Bowen property and
pressure `P`. If `P` is the growth rate of the pressure sums at every scale `ε ≤ δ`, then at every
small scale `ε` the pressure sums over the `(n, ε)`-nets are at least `C⁻¹ exp (n P)`, with `C`
independent of `n` and `ε`. Expansiveness is not assumed; it is one way to obtain `hsingle`, by
`TauCeti.IsExpansive.topologicalPressure_eq_netPressureEntourage` and
`TauCeti.IsPositivelyExpansive.topologicalPressure_eq_netPressureEntourage`. -/
theorem exists_le_pressureNetSum_of_forall_eq_netPressureEntourage [CompactSpace X] [Nonempty X]
    (hT : Continuous T) (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ)
    (hfin : coverEntropy T univ < ⊤) {δ : ℝ} (hδ : 0 < δ)
    (hsingle : ∀ ε, 0 < ε → ε ≤ δ →
      topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε}) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n := by
  have hP : topologicalPressure T φ ≠ ⊤ := fun h ↦
    hfin.ne ((topologicalPressure_continuousMap_eq_top_iff T φ).1 h)
  obtain ⟨ε₁, hε₁, K, -, hK⟩ := hasBowenProperty_iff.1 hφ
  refine ⟨min (δ / 4) (ε₁ / 2), by positivity, Real.exp K, Real.exp_pos K, fun ε hε hle n ↦ ?_⟩
  have h₁ := hle.trans (min_le_left _ _)
  have h₂ := hle.trans (min_le_right _ _)
  let U (r : ℝ) : SetRel X X := {p | dist p.1 p.2 ≤ r}
  have hU {r : ℝ} (hr : 0 < r) : U r ∈ 𝓤 X := Metric.uniformity_basis_dist_le.mem_of_mem hr
  have hsymm (r : ℝ) : (U r).IsSymm := ⟨fun x y h ↦ by simpa [U, dist_comm] using h⟩
  have hrefl : (U ε).IsRefl := ⟨fun x ↦ by simp [U, hε.le]⟩
  have hcomp (r : ℝ) : U r ○ U r ⊆ U (2 * r) := by
    rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    simp only [U, mem_ofPred_eq] at hxy hyz ⊢
    linarith [dist_triangle x y z]
  have hTu := CompactSpace.uniformContinuous_of_continuous hT
  have hnet : netMaxcard T univ (U ε) n < ⊤ := (netMaxcard_le_coverMincard T univ n).trans_lt
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ hTu (hU hε) n)
  have hdist (x y : X) (hxy : (x, y) ∈ dynEntourage T (U (2 * ε)) n) :
      birkhoffSum T φ n x ≤ birkhoffSum T φ n y + K := by
    have := hK n fun j hj ↦ (mem_dynEntourage.1 hxy j hj).trans (by linarith : 2 * ε ≤ ε₁)
    linarith [le_of_abs_le this]
  calc ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal))
      = EReal.exp (n * netPressureEntourage T φ (U (2 * (2 * ε)))) := by
        rw [← hsingle _ (by positivity) (by linarith), ← EReal.exp_coe, EReal.coe_mul,
          EReal.coe_toReal hP (topologicalPressure_ne_bot_of_nonempty T φ), EReal.coe_natCast]
    _ ≤ pressureMeshSum T φ (U (2 * (2 * ε))) n :=
        exp_mul_netPressureEntourage_le_pressureMeshSum φ.neg_norm_le_apply φ.apply_le_norm
          (exists_isPressureMeshCover hTu (hU (by positivity))) n
    _ ≤ ENNReal.ofReal (Real.exp K) * pressureCoverSum T φ (U (2 * ε)) n :=
        pressureMeshSum_le_mul_pressureCoverSum (hcomp _) hdist
    _ ≤ ENNReal.ofReal (Real.exp K) * pressureNetSum T φ (U ε) n :=
        mul_le_mul_right ((pressureCoverSum_antitone T φ n (hcomp ε)).trans
          (pressureCoverSum_comp_le_pressureNetSum hnet)) _

end TauCeti
