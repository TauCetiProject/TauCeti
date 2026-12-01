/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The cost of completing a nearly spanning family of theta lifts

The separation of the cutoffs implies that completing a family missing at most `4 / b²`
of the target dimension costs at most `b` times that dimension. The product formula then
converts short spanning vectors and a height bound for the determinant ratio into the lower
covolume-plus-index bound.

The completion budget is that of `New.Data.mul_completion_cost_le` in
[grh-lean, `New/Determinant/Twist/LongForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- Completing at most `4 * d / b²` vectors at per-vector cost `2 * x₁² * b² + b` costs
at most `d * b`. The small missing fraction absorbs the squared cutoff in the cost. -/
theorem mul_completion_cost_le (D : AdmissibleData P vacuumBound x) {n d : ℕ}
    (hn : (n : ℝ) ≤ 4 / (D.b : ℝ) ^ 2 * d) :
    (n : ℝ) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ (d : ℝ) * D.b := by
  have hb : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hb₁₆ : (16 : ℝ) ≤ D.b :=
    (by norm_num : (16 : ℝ) ≤ 64).trans (D.sixty_four_le_log_b.trans (log_le_self hb.le))
  have hsep : (16 : ℝ) * (D.x₁ : ℝ) ^ 2 ≤ D.b := by
    by_cases h : 2 ≤ D.x₁
    · have hpow : (16 : ℝ) ≤ (D.x₁ : ℝ) ^ 4 := by
        calc
          (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (D.x₁ : ℝ) ^ 4 := by gcongr; exact_mod_cast h
      calc
        _ ≤ (D.x₁ : ℝ) ^ 4 * (D.x₁ : ℝ) ^ 2 := by gcongr
        _ = (D.x₁ : ℝ) ^ 6 := by ring
        _ ≤ D.b := by
          exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 6 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
    · have hpos := D.x₁_pos
      have hx₁ : D.x₁ = 1 := by omega
      simpa [hx₁] using hb₁₆
  have hrecip : 4 / (D.b : ℝ) ≤ D.b / 2 := by
    apply (div_le_iff₀ hb).2
    nlinarith only [hb₁₆, sq_nonneg ((D.b : ℝ) - 16)]
  have hcoef : 4 / (D.b : ℝ) ^ 2 * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ D.b := by
    calc
      _ = 8 * (D.x₁ : ℝ) ^ 2 + 4 / D.b := by field_simp; ring
      _ ≤ D.b := by linarith only [hsep, hrecip]
  calc
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * _ := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = d * (4 / (D.b : ℝ) ^ 2 * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg d)

open PrimePadicIso

/-- For an independent family missing at most `4 / b²` of the dimension of a twisted
lattice, short vectors spanning with the family and the two height bounds give the lower
bound on covolume plus twice index. Here `H` is the main amount; the determinant-ratio height is
bounded by the dimension times `b + f * (xb) * (log b)⁴ - H`. -/
theorem le_covolume_add_two_mul_index_of_short_span (D : AdmissibleData P vacuumBound x)
    {T C V n : Type*} [One T] [Fintype C] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    {L : TwistedLattice S C V} {y : n → V} {c δ H : ℝ}
    (hy : LinearIndependent ℂ y)
    (hnear : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    {s : Set V} (hs : Submodule.span ℂ (Set.range y ∪ s) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι z, z ∈ s →
      L.lift (t ι) ((γ ι : ℂ) • z) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι z, z ∈ s → L.lift (t ι) ((γ ι : ℂ) • z) ∈ L.integral (t ι) ι (ht ι))
    (hshort : ∀ (σ : ℂ ≃+* ℂ) z, z ∈ s →
      L.normSqAt σ z ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b) :
    let A : ℝ := Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * ((x : ℝ) * D.b)
    HeightLe (fun ι ↦
      (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (D.b + A * log D.b ^ 4 - H)) →
    finrank ℂ V * (H - 3 * A * log D.b ^ 4) ≤ c + 2 * δ := by
  intro A hvol
  have h := hc.neg_completion_cost_le_add_two_mul_index hindex hy hs t ht γ href hinj
    hconj hint hshort hdenom hvol
  have hcodim : (↑(finrank ℂ V - Fintype.card n) : ℝ) ≤ 4 / (D.b : ℝ) ^ 2 * finrank ℂ V := by
    rw [Nat.cast_sub hy.fintype_card_le_finrank]
    linarith only [hnear]
  have hcost := D.mul_completion_cost_le hcodim
  have hA : (D.b : ℝ) ≤ A * log D.b ^ 4 := by
    have hf : 1 ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ := Fintype.card_pos
    have hx : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
    have hlog : 1 ≤ log (D.b : ℝ) := le_trans (by norm_num) D.sixty_four_le_log_b
    calc
      (D.b : ℝ) = 1 * (1 * (D.b : ℝ)) * 1 ^ 4 := by ring
      _ ≤ A * log D.b ^ 4 := by
        dsimp only [A]
        gcongr
        exact_mod_cast hf
  have hscale := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (finrank ℂ V))
  linear_combination h + hcost + 2 * hscale

end TauCeti.OneSidedBound.AdmissibleData
