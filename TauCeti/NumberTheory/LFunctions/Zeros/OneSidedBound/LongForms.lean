/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.AuxiliarySpan
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The lower covolume bound from auxiliary forms and determinant heights

If an independent family misses at most `4 / b²` of the target dimension, the total cost of
its auxiliary vectors is at most the target dimension times `b`. Combine this with the
height of the inverse determinant ratio to bound the covolume plus twice the index.

The scales and the comparison are those of `New.Data.mul_completion_cost_le` and
`New.Data.integral_forms_long` in [lsernau/grh-lean at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module NumberField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The allowed missing fraction `4 / b²` times the sum of the archimedean and denominator
budgets for an auxiliary vector is at most `b`. -/
theorem mul_completionCost_le (D : AdmissibleData P vacuumBound x) :
    4 / (D.b : ℝ) ^ 2 * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ D.b := by
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hb₆₄ : (64 : ℝ) ≤ D.b := D.sixty_four_le_log_b.trans (log_le_self hb.le)
  have hx₁sq : 16 * (D.x₁ : ℝ) ^ 2 ≤ D.b := by
    by_cases h : D.x₁ = 1
    · have hb₁₆ : (16 : ℝ) ≤ D.b := by linarith
      simpa [h] using hb₁₆
    · have hx₁ : 2 ≤ D.x₁ := by have := D.x₁_pos; omega
      have h₂ : (2 : ℝ) ≤ D.x₁ := Nat.cast_le.mpr hx₁
      have h₆ : (D.x₁ : ℝ) ^ 6 ≤ D.b := by
        exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 6 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
      calc
        16 * (D.x₁ : ℝ) ^ 2 = (2 : ℝ) ^ 4 * (D.x₁ : ℝ) ^ 2 := by norm_num
        _ ≤ (D.x₁ : ℝ) ^ 4 * (D.x₁ : ℝ) ^ 2 := by gcongr
        _ ≤ D.b := by simpa only [← pow_add] using h₆
  have hdiv : 4 / (D.b : ℝ) ≤ D.b / 2 := by
    rw [div_le_iff₀ hb]
    have hsq : (64 : ℝ) ^ 2 ≤ (D.b : ℝ) ^ 2 := by gcongr
    linarith only [hsq, (by ring : (D.b : ℝ) / 2 * D.b = (D.b : ℝ) ^ 2 / 2)]
  calc
    _ = 8 * (D.x₁ : ℝ) ^ 2 + 4 / (D.b : ℝ) := by field_simp; ring
    _ ≤ D.b := by linarith

/-- The lower covolume-plus-index bound on admissible scales. Here `H` is the common main
amount, and `A` is the number of infinite places times `xb`. The auxiliary span supplies
vectors of squared length at most `exp (2 x₁² b²)`, with common clearing scalars of inverse
squared height at most `b`. If the determinant ratio for the same selected twists has height
at most `dim V * (b + A (log b)^4 - H)`, the independent family has covolume plus twice its
index at least `dim V * (H - 3 A (log b)^4)`. -/
theorem le_covolume_add_two_mul_index_of_auxiliary_span
    (D : AdmissibleData P vacuumBound x) {T C V n : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] (L : TwistedLattice S C V) {y : n → V} {c δ H : ℝ}
    (hy : LinearIndependent ℂ y)
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    (hc : L.CovolumeLE y c) (hindex : PrimePadicIso.IndexLe L.integralVectors y δ)
    {aux : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ aux) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hint : ∀ ι v, v ∈ aux →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι) ∧
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hshort : ∀ v ∈ aux, ∀ σ : ℂ ≃+* ℂ,
      L.normSqAt σ v ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : PrimePadicIso.HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    (hvolume : let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
      PrimePadicIso.HeightLe
        (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
        (finrank ℂ V * (D.b + (f : ℝ) * (x * D.b) * log (D.b : ℝ) ^ 4 - H))) :
    let f := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    finrank ℂ V * (H - 3 * ((f : ℝ) * (x * D.b) * log (D.b : ℝ) ^ 4)) ≤ c + 2 * δ := by
  intro f
  let E := (f : ℝ) * (x * D.b) * log (D.b : ℝ) ^ 4
  let B := 2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b
  have hmissing : (↑(finrank ℂ V - Fintype.card n) : ℝ) ≤
      (finrank ℂ V : ℝ) * (4 / (D.b : ℝ) ^ 2) := by
    rw [Nat.cast_sub hy.fintype_card_le_finrank]
    linear_combination hrank
  have hbudget : (↑(finrank ℂ V - Fintype.card n) : ℝ) * B ≤ (finrank ℂ V : ℝ) * D.b := by
    calc
      _ ≤ ((finrank ℂ V : ℝ) * (4 / (D.b : ℝ) ^ 2)) * B :=
        mul_le_mul_of_nonneg_right hmissing (by dsimp only [B]; positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left D.mul_completionCost_le (Nat.cast_nonneg _)
  have hbE : (D.b : ℝ) ≤ E := by
    have hf : (1 : ℝ) ≤ f := Nat.one_le_cast.mpr Fintype.card_pos
    have hx : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr D.x_pos
    have hlog : (1 : ℝ) ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
    calc
      _ = 1 * (1 * (D.b : ℝ)) * 1 ^ 4 := by ring
      _ ≤ E := by dsimp only [E]; gcongr
  have h : -(↑(finrank ℂ V - Fintype.card n) * B + finrank ℂ V * (D.b + E - H)) ≤ c + 2 * δ :=
    hc.neg_completionCost_le_add_two_mul_index hindex hy hspan t ht γ href hinj
      hint hshort hdenom hvolume
  have hbEc := mul_le_mul_of_nonneg_left hbE (Nat.cast_nonneg (α := ℝ) (finrank ℂ V))
  have hfinal : (finrank ℂ V : ℝ) * (H - 3 * E) ≤ c + 2 * δ := by
    linear_combination h + hbudget + 2 * hbEc
  exact hfinal

end TauCeti.OneSidedBound.AdmissibleData
