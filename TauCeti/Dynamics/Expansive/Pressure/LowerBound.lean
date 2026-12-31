/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Expansive
import TauCeti.Dynamics.Entropy.Pressure.LowerBound
import TauCeti.Dynamics.Expansive.Entropy
import TauCeti.Dynamics.Expansive.Pressure.Basic

/-!
# Exponential lower bounds for pressure sums of expansive maps

Let `T` be an expansive homeomorphism of a compact metric space, or a positively expansive map, and
`φ` a continuous potential with the Bowen property and pressure `P`. At every small scale `ε` the
pressure sum `Z_n(ε)` over the `(n, ε)`-nets (`TauCeti.pressureNetSum`) satisfies
`exp (n P) ≤ C Z_n(ε)` for every `n`, with `C` independent of `n` and `ε`.

Expansiveness gives the finiteness of the entropy and the pressure at every small scale
(`TauCeti.IsExpansive.topologicalPressure_eq_netPressureEntourage`), which are the hypotheses of the
general lower bound `TauCeti.exists_le_pressureNetSum_of_forall_eq_netPressureEntourage` of
`TauCeti.Dynamics.Entropy.Pressure.LowerBound`.

## Main results

* `TauCeti.IsExpansive.exists_le_pressureNetSum`,
  `TauCeti.IsPositivelyExpansive.exists_le_pressureNetSum`: the case of expansive maps.
* `TauCeti.IsExpansive.exists_le_netMaxcard`, `TauCeti.IsPositivelyExpansive.exists_le_netMaxcard`:
  the case `φ = 0`, a lower bound for the largest cardinality of a net by `exp (n h)`, where `h` is
  the topological entropy.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- **Lower bound for pressure sums of expansive homeomorphisms.** Let `T` be an expansive
homeomorphism of a nonempty compact metric space, and `φ` a continuous potential with the Bowen
property and pressure `P`. At every small scale `ε`, the pressure sums over the `(n, ε)`-nets are at
least `C⁻¹ exp (n P)`, with `C` independent of `n` and `ε`. -/
theorem IsExpansive.exists_le_pressureNetSum [CompactSpace X] [Nonempty X] {T : Equiv.Perm X}
    {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm)
    (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n :=
  exists_le_pressureNetSum_of_forall_eq_netPressureEntourage hT φ hφ
    (h.coverEntropy_lt_top hT hT' hδ) hδ
    fun _ hε hle ↦ h.topologicalPressure_eq_netPressureEntourage hT hT' φ hε hle

/-- **Lower bound for pressure sums of positively expansive maps.** Let `T` be a positively
expansive continuous map of a nonempty compact metric space, and `φ` a continuous potential with the
Bowen property and pressure `P`. At every small scale `ε`, the pressure sums over the
`(n, ε)`-nets are at least `C⁻¹ exp (n P)`, with `C` independent of `n` and `ε`. -/
theorem IsPositivelyExpansive.exists_le_pressureNetSum [CompactSpace X] [Nonempty X] {δ : ℝ}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n :=
  exists_le_pressureNetSum_of_forall_eq_netPressureEntourage hT φ hφ
    (h.coverEntropy_lt_top hT hδ) hδ
    fun _ hε hle ↦ h.topologicalPressure_eq_netPressureEntourage hT φ hε hle

/-- **Lower bound for the cardinality of nets.** For an expansive homeomorphism of a nonempty
compact metric space with topological entropy `h`, at every small scale `ε` the largest cardinality
of an `(n, ε)`-net is at least `C⁻¹ exp (n h)`, with `C` independent of `n` and `ε`. -/
theorem IsExpansive.exists_le_netMaxcard [CompactSpace X] [Nonempty X] {T : Equiv.Perm X}
    {δ : ℝ} (h : IsExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (hT' : Continuous T.symm) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (coverEntropy T univ).toReal)) ≤
        ENNReal.ofReal C * (netMaxcard T univ {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_le_pressureNetSum hδ hT hT' 0 (hasBowenProperty_const T 0)

/-- **Lower bound for the cardinality of nets, one-sided form.** The bound of
`TauCeti.IsExpansive.exists_le_netMaxcard` holds for positively expansive maps. -/
theorem IsPositivelyExpansive.exists_le_netMaxcard [CompactSpace X] [Nonempty X] {δ : ℝ}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (coverEntropy T univ).toReal)) ≤
        ENNReal.ofReal C * (netMaxcard T univ {p | dist p.1 p.2 ≤ ε} n : ℝ≥0∞) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_le_pressureNetSum hδ hT 0 (hasBowenProperty_const T 0)

end TauCeti
