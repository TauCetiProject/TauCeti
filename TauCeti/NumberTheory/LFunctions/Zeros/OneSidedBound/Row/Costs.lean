/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.ThetaLift.LiftDiagram
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Sizes

/-!
# Archimedean row costs on admissible theta-lift data

The derivative orders in a lift kernel are the row lengths of the lift diagrams. Summed over
all places and steps at scale `log(M/Ω)`, where `M` is the auxiliary prime product and `Ω`
is the host jet scale, their logarithmic cost is bounded by the cost of the long rows at the
class-one places and the cutoff weights, plus half the error unit of the chain. This controls
the row contribution to the size estimate of the restricted theta-lift chain.

The budgets follow `New.Data.sum_rowSizeSum_le` in `New/UpperBound/Size/ArchimedeanSize.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src/New).
-/

public noncomputable section

open Finset Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The total logarithmic jet size of the rows of step `j`, across the cyclotomic places,
at logarithmic scale `c`. -/
def liftRowCost (D : AdmissibleData P vacuumBound x) (c : ℝ) (j : ℕ) : ℝ :=
  let r := (3 : ℕ) ^ D.e'
  let k := r + 1 - 2 ^ D.e
  let step := 5 * r + 1
  ∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ,
    let aτ := if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0
    let κτ := if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
    ∑ i ∈ range (k + j * step), jetSize c ((ThetaLift.liftDiagram k step j aτ κτ (r ^ 8)).rowLen i)

/-- The row cost is the sum of the jet sizes at the derivative orders of the diagram. -/
theorem liftRowCost_def (D : AdmissibleData P vacuumBound x) (c : ℝ) (j : ℕ) :
    let r := (3 : ℕ) ^ D.e'
    let k := r + 1 - 2 ^ D.e
    let step := 5 * r + 1
    D.liftRowCost c j = ∑ τ : (ZMod (P.q₁ (22 * D.e)))ˣ,
      let aτ := if ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 then x * D.b else 0
      let κτ := if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
      ∑ i ∈ range (k + j * step),
        jetSize c ((ThetaLift.liftDiagram k step j aτ κτ (r ^ 8)).rowLen i) := (rfl)

/-- At logarithmic scale `log(M/Ω)`, with `M` the auxiliary prime product and `Ω` the host
jet scale, the total row cost is at most the reference cost plus half the error unit
`f * (x * b) * (log b)³`. The reference cost per step pays for one long row at each
class-one place and `k` cutoff-weight rows at each place. -/
theorem sum_liftRowCost_le (D : AdmissibleData P vacuumBound x) :
    let s := 22 * D.e
    let m := (2 : ℕ) ^ D.e
    let k := (3 : ℕ) ^ D.e' + 1 - m
    let A : Finset (ZMod (P.q₁ s))ˣ := univ.filter (fun τ ↦ ZMod.unitsMap (P.q₀_dvd_q₁ s) τ = 1)
    let κ : (ZMod (P.q₁ s))ˣ → ℕ := fun τ ↦ if τ ∈ D.bPlaces then D.b else x * D.b / D.x₁
    let c := log ((D.p₀ * D.p₁ : ℕ) / P.jetScale (P.hostField s))
    (∑ j ∈ range m, D.liftRowCost c j) ≤
      m * (A.card * jetSize c (x * D.b) + k * ∑ τ, jetSize c (κ τ)) +
        Fintype.card (ZMod (P.q₁ s))ˣ * (x * D.b : ℕ) * log (D.b : ℝ) ^ 3 / 2 := by
  intro s m k A κ c
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hlog := D.sixty_four_le_log_b
  -- The dyadic tower bounds the host scale, and the two prime windows bound its numerator.
  have hc : c ∈ Set.Icc (20 * log (D.b : ℝ)) (23 * log (D.b : ℝ)) := by
    have hm : x ≤ m ^ 2 := by
      have h := pow_le_pow_left₀ (sqrt_nonneg (x : ℝ)) D.length_mem.1 2
      rw [sq_sqrt (Nat.cast_nonneg x)] at h
      exact_mod_cast h
    have hs : m ^ 22 = 2 ^ s := by dsimp only [s, m]; rw [← pow_mul, Nat.mul_comm D.e]
    have hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11 := calc
      _ = ((2 : ℝ) ^ D.e) ^ 22 := by exact_mod_cast hs.symm
      _ ≤ (2 * √(x : ℝ)) ^ 22 := pow_le_pow_left₀ (by positivity) D.length_mem.2 _
      _ = _ := by
        rw [mul_pow, pow_mul (√(x : ℝ)) 2 11, sq_sqrt (Nat.cast_nonneg x)]
    have hxb : x ^ 13 ≤ D.b := D.pow_x_le_b (by decide)
    have hlo := Nat.mul_le_mul D.p₀_mem.1 D.p₁_mem.1
    have hhi := Nat.mul_le_mul D.p₀_mem.2 D.p₁_mem.2
    rw [← pow_add] at hlo hhi
    exact P.log_M_div_jetScale_hostField_mem_Icc D.constant_le D.log_b_pow_le hm hs.le hdyadic hxb
      ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let r := (3 : ℕ) ^ D.e'
  let n := fun j ↦ k + j * (5 * r + 1)
  let row := fun j τ i ↦
    (ThetaLift.liftDiagram k (5 * r + 1) j (if τ ∈ A then x * D.b else 0) (κ τ) (r ^ 8)).rowLen i
  have hrow (j : ℕ) (hj : j < m) (τ : (ZMod (P.q₁ s))ˣ) (i : ℕ) :
      let budget := (if i = 0 then if τ ∈ A then x * D.b else 0 else if i < k then κ τ else 0) +
        ((if i = 0 then D.b + x * D.b / D.x₁ else 0) + (r ^ 8) ^ 2)
      row j τ i ≤ budget ∧ budget ≤ 2 * (x * D.b) := by
    simpa only [row, A, mem_filter, mem_univ, true_and] using
      D.rowLen_liftDiagram_le_row_budget τ hj.le i
  have hxb : x ≤ D.b := by simpa only [pow_one] using D.pow_x_le_b (n := 1) (by decide)
  have h := A.sum_row_size_sum_le κ n row D.chainLength_le_cutoff hx₁ hxb
    (by linarith) (by linarith [hc.1] : 0 ≤ c) hc.2
    (fun j hj ↦ D.definiteRank_mul_halfGap_sq_le hj.le)
    (fun j hj τ i _ ↦ (hrow j hj τ i).1.trans (hrow j hj τ i).2)
    (fun j hj τ i _ ↦ (hrow j hj τ i).1)
  simpa only [liftRowCost_def, jetSize_def, row, n, A, mem_filter, mem_univ, true_and] using h

end TauCeti.OneSidedBound.AdmissibleData
