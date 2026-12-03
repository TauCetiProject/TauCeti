/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CompletionCost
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
  have hx₂ : (2 : ℝ) ≤ x := calc
    _ ≤ log (D.b : ℝ) := (by norm_num : (2 : ℝ) ≤ 64).trans D.sixty_four_le_log_b
    _ = log (D.b : ℝ) ^ 1 := by rw [pow_one]
    _ ≤ log (D.b : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hx₁ : (2 : ℝ) ≤ D.x₁ := hx₂.trans (by
    exact_mod_cast (Nat.le_self_pow (by decide : 10 ^ 6 ≠ 0) x).trans D.pow_x_le_x₁)
  have hb : (D.x₁ : ℝ) ^ 6 ≤ D.b := by
    exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 6 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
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
  have hcost := completion_cost_add_ratio_error_le hx₁ hb hcodim hA
  linear_combination h + hcost

end TauCeti.OneSidedBound.AdmissibleData
