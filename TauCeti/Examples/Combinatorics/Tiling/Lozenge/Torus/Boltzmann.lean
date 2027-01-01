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

* On the `1 × 1` torus with type weights `t 0`, `t 1`, `t 2` for the lozenges of types `1`, `2`,
  `3`, the Boltzmann measure gives the tiling by lozenges of type `k + 1`, for `k = 0, 1, 2`, the
  mass `t k / (t 0 + t 1 + t 2)`, read as `0` if this quotient is negative
  (`torusBoltzmannMeasure_one_one_singleton`), and for positive weights it is a
  translation-invariant probability measure; at unit weights each of the three tilings has mass
  `1/3`, and on every torus the unit-weight measure is translation-invariant.
* The `2 × 2` torus has nine torus tilings (`ncard_setOf_isTorusTiling_two_two`), counted by the
  direction choices `f` at its four white faces for which `u ↦ torusColumn u (f u)` is a
  permutation; at unit weights the partition function is `9` and the Boltzmann measure gives each
  tiling the mass `1/9`.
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

/-- **The `1 × 1` torus Boltzmann measure**: for real type weights `t 0`, `t 1`, `t 2`, the tiling
by lozenges of type `k + 1` has mass `t k / (t 0 + t 1 + t 2)`, read as `0` if this quotient is
negative. -/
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

/-! ### The `2 × 2` torus at unit weights -/

/-- The column of the black face across `W(u)` along direction `k` on the `2 × 2` torus, written
out: `u − e₂`, `u + e₁` and `u`. -/
def columnTwoTwo (u : Fin 2 × Fin 2) (k : Fin 3) : Fin 2 × Fin 2 :=
  ![(u.1, u.2 - 1), (u.1 + 1, u.2), u] k

theorem torusColumn_eq_columnTwoTwo (u : Fin 2 × Fin 2) (k : Fin 3) :
    torusColumn u k = columnTwoTwo u k := by
  fin_cases k <;> simp [columnTwoTwo]

/-- The choices `f` making `u ↦ torusColumn u (f u)` bijective, with a property `P`, counted with
the written-out columns. -/
theorem card_bijective_torusColumn_two_two_eq_card_bijective_columnTwoTwo
    (P : (Fin 2 × Fin 2 → Fin 3) → Prop) :
    Nat.card {f : Fin 2 × Fin 2 → Fin 3 //
        Function.Bijective (fun u => torusColumn u (f u)) ∧ P f} =
      Nat.card {f : Fin 2 × Fin 2 → Fin 3 //
        Function.Bijective (fun u => columnTwoTwo u (f u)) ∧ P f} := by
  simp only [torusColumn_eq_columnTwoTwo]

/-- **The `2 × 2` torus has nine torus tilings**, counted by their direction choices. -/
theorem ncard_setOf_isTorusTiling_two_two :
    {M : Set TriEdge | IsTorusTiling 2 2 M}.ncard = 9 := by
  have h := card_bijective_torusColumn_two_two_eq_card_bijective_columnTwoTwo fun _ => True
  simp only [and_true] at h
  rw [ncard_setOf_isTorusTiling, h, Nat.card_eq_fintype_card]
  decide

/-- The nine `2 × 2` torus tilings as direction choices. -/
theorem card_bijective_torusColumn_two_two_eq_nine :
    Nat.card {f : Fin 2 × Fin 2 → Fin 3 //
      Function.Bijective fun u => torusColumn u (f u)} = 9 := by
  rw [← ncard_setOf_isTorusTiling, ncard_setOf_isTorusTiling_two_two]

/-- Three of the nine `2 × 2` direction choices pick direction `0` at `(0, 0)`. -/
theorem card_bijective_columnTwoTwo_and_apply_zero_zero_eq_three :
    Nat.card {f : Fin 2 × Fin 2 → Fin 3 //
      Function.Bijective (fun u => columnTwoTwo u (f u)) ∧ (0 : Fin 3) = f (0, 0)} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- Three of the nine `2 × 2` direction choices pick direction `1` at `(1, 0)`. -/
theorem card_bijective_columnTwoTwo_and_apply_one_zero_eq_three :
    Nat.card {f : Fin 2 × Fin 2 → Fin 3 //
      Function.Bijective (fun u => columnTwoTwo u (f u)) ∧ (1 : Fin 3) = f (1, 0)} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- At unit weights the `2 × 2` torus partition function counts the nine torus tilings. -/
theorem torusPartitionFunction_two_two_one : torusPartitionFunction 2 2 (fun _ => 1) = 9 := by
  rw [torusPartitionFunction_one two_pos two_pos, ncard_setOf_isTorusTiling_two_two]
  norm_num

/-- At unit weights the `2 × 2` torus Boltzmann measure is uniform on the nine torus tilings: each
has mass `1/9`. -/
example {ω : TriEdge → Bool} (hω : ω ∈ torusTilingConfigurations 2 2) :
    torusBoltzmannMeasure 2 2 (fun _ => 1) {ω} = ENNReal.ofReal (1 / 9) := by
  rw [torusBoltzmannMeasure_singleton _ hω, torusPartitionFunction_two_two_one]
  simp [torusTilingWeight_def]

end TauCeti.Examples.TorusBoltzmannChecks
