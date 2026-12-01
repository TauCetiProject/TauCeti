/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
import Mathlib.Tactic.NormNum

/-!
# Checks: Boltzmann measures on torus tilings

* On the `1 × 1` torus with type weights `(t₁, t₂, t₃)` (the Lean `t 0`, `t 1`, `t 2`), the
  Boltzmann measure gives the tiling by lozenges of type `k + 1` the mass `t_k / (t₁ + t₂ + t₃)`
  (`torusBoltzmannMeasure_one_one_singleton`), and for positive weights it is a
  translation-invariant probability measure; at unit weights each of the three tilings has mass
  `1/3`, and on every torus the unit-weight measure is translation-invariant.
-/

public section

open MeasureTheory

namespace TauCeti.Examples.TorusBoltzmannChecks

open TauCeti TauCeti.Examples.LozengeTorusChecks TauCeti.Examples.TorusKasteleynChecks

/-- The configuration of the tiling by lozenges of type `k + 1`: all edges of direction `k`. -/
def frozen (k : Fin 3) (e : TriEdge) : Bool :=
  decide (e.k = k)

theorem setOf_frozen (k : Fin 3) : {e | frozen k e = true} = edgesOfDir k := by
  ext e
  simp [frozen]

/-- On the `1 × 1` torus the weight of the tiling by lozenges of type `k + 1` is `w ⟨0, k⟩`. -/
theorem torusTilingWeight_one_one_frozen (w : TriEdge → ℝ) (k : Fin 3) :
    torusTilingWeight 1 1 w (frozen k) = w ⟨0, k⟩ := by
  have hdom : {e | frozen k e = true} ∩ {e : TriEdge | e.v ∈ torusDomain 1 1} = {⟨0, k⟩} := by
    ext ⟨⟨x, y⟩, j⟩
    simp only [setOf_frozen, Set.mem_inter_iff, mem_edgesOfDir, Set.mem_ofPred_eq,
      mem_torusDomain, Set.mem_singleton_iff, TriEdge.mk.injEq, Prod.mk_eq_zero]
    omega
  rw [torusTilingWeight_def, hdom, finprod_mem_singleton]

/-- **The `1 × 1` torus Boltzmann measure**: for type weights `t`, the tiling by lozenges of
type `k + 1` has mass `t_k / (t₁ + t₂ + t₃)`. -/
theorem torusBoltzmannMeasure_one_one_singleton (t : Fin 3 → ℝ) (k : Fin 3) :
    torusBoltzmannMeasure 1 1 (fun e => t e.k) {frozen k} =
      ENNReal.ofReal (t k / (t 0 + t 1 + t 2)) := by
  rw [torusBoltzmannMeasure_singleton _ (by
      rw [mem_torusTilingConfigurations, setOf_frozen]
      exact isTorusTiling_edgesOfDir 1 1 k),
    torusTilingWeight_one_one_frozen, torusPartitionFunction_one_one]

/-- For positive type weights the `1 × 1` torus Boltzmann measure is a translation-invariant
probability measure. -/
example (t : Fin 3 → ℝ) (ht : ∀ k, 0 < t k) :
    IsProbabilityMeasure (torusBoltzmannMeasure 1 1 fun e => t e.k) ∧
      VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusBoltzmannMeasure 1 1 fun e => t e.k) :=
  ⟨isProbabilityMeasure_torusBoltzmannMeasure (fun e => (ht e.k).le)
    (torusPartitionFunction_pos one_pos one_pos fun e => ht e.k), inferInstance⟩

/-- At unit weights each of the three `1 × 1` torus tilings has mass `1/3`. -/
example (k : Fin 3) :
    torusBoltzmannMeasure 1 1 (fun _ => 1) {frozen k} = ENNReal.ofReal (1 / 3) := by
  rw [torusBoltzmannMeasure_one_one_singleton (fun _ => 1)]
  norm_num

/-- At unit weights the torus Boltzmann measure is translation-invariant. -/
example (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusBoltzmannMeasure n₁ n₂ fun _ => 1) :=
  vaddInvariantMeasure_torusBoltzmannMeasure (fun _ => 1) fun _ => rfl

end TauCeti.Examples.TorusBoltzmannChecks
