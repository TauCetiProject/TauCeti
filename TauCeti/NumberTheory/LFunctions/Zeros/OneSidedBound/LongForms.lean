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
# The completion cost for integral forms

The missing dimension of a nearly spanning family pays for the denominator and squared norm
of each auxiliary vector. On admissible data, the resulting cost is at most the target dimension
times the large cutoff `b`. Combine this with the determinant height budget to obtain the
lower bound for covolume plus twice the index.

The budgets are those of `New.Data.mul_completion_cost_le` and `New.Data.integral_forms_long`
in [lsernau/grh-lean, `New/Determinant/Twist/LongForms.lean`][long-forms].

[long-forms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

open PrimePadicIso

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The completion budget for codimension at most `4d / b²`: even if each added vector costs
`2x₁²b²` in logarithmic squared size and `b` in denominator height, the total cost is at most
`d * b`. -/
theorem completion_cost_le (D : AdmissibleData P vacuumBound x) {d n : ℕ}
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * d ≤ (n : ℝ)) :
    ((d - n : ℕ) : ℝ) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ (d : ℝ) * D.b := by
  have hb : 1 ≤ (D.b : ℝ) := Nat.one_le_cast.mpr D.b_pos
  have hx : (12 : ℝ) ≤ x := calc
    _ ≤ (64 : ℝ) ^ 100 := by norm_num
    _ ≤ log (D.b : ℝ) ^ 100 := by gcongr; exact D.sixty_four_le_log_b
    _ ≤ _ := D.log_b_pow_le
  have hx₁ : (12 : ℝ) ≤ D.x₁ := by
    have h : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
    exact hx.trans (Nat.cast_le.mpr h)
  have hcube : (D.x₁ : ℝ) ^ 3 ≤ D.b := by
    have h : D.x₁ ^ 3 ≤ D.b :=
      (pow_le_pow_right₀ D.x₁_pos (by decide : 3 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
    exact_mod_cast h
  have hsep : 12 * (D.x₁ : ℝ) ^ 2 ≤ D.b := by
    calc
      _ ≤ (D.x₁ : ℝ) * (D.x₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hx₁ (sq_nonneg _)
      _ = (D.x₁ : ℝ) ^ 3 := by ring
      _ ≤ D.b := hcube
  have hcodim : ((d - n : ℕ) : ℝ) ≤ 4 / (D.b : ℝ) ^ 2 * d := by
    by_cases h : n ≤ d
    · rw [Nat.cast_sub h]
      linarith only [hrank]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
      positivity
  calc
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) := by
      gcongr
    _ = d * (8 * (D.x₁ : ℝ) ^ 2 + 4 / (D.b : ℝ)) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      have hfrac : 4 / (D.b : ℝ) ≤ 4 := div_le_self (by norm_num) hb
      have hsq : 1 ≤ (D.x₁ : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hx₁])
      linarith only [hfrac, hsq, hsep]

/-- The lower covolume-plus-index bound on admissible data, given a spanning supply of short
auxiliary vectors and the heights for a chosen family of twists. The volume scale `a` is
`x * b`, and `f` counts the units of the host cyclotomic modulus. The ambient space may have
rank zero. -/
theorem lower_covolume_add_two_mul_index (D : AdmissibleData P vacuumBound x)
    {T C V n : Type*} [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    [Fintype n] [DecidableEq n] {L : TwistedLattice S C V} {y : n → V} {c δ H : ℝ}
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ) (hy : LinearIndependent ℂ y)
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι v, v ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι v, v ∈ A →
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ,
      L.normSqAt σ v ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b) :
    let E := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 4
    HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
        (finrank ℂ V * (D.b + E - H)) →
      finrank ℂ V * (H - 3 * E) ≤ c + 2 * δ := by
  intro E hvolume
  have h := hc.add_two_mul_index_nonneg_of_span hindex hy hspan t ht γ href hinj
    hconj hint hshort hdenom hvolume
  have hE : (D.b : ℝ) ≤ E := by
    have hcard : (1 : ℝ) ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ :=
      Nat.one_le_cast.mpr Fintype.card_pos
    have hx : 1 ≤ (x : ℝ) := Nat.one_le_cast.mpr D.x_pos
    have hlog : 1 ≤ log (D.b : ℝ) ^ 4 := one_le_pow₀ (by linarith [D.sixty_four_le_log_b])
    calc
      _ = 1 * (1 * (D.b : ℝ)) * 1 := by ring
      _ ≤ E := by dsimp only [E]; gcongr
  have herr := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (finrank ℂ V))
  linarith only [h, D.completion_cost_le hrank, herr]

end TauCeti.OneSidedBound.AdmissibleData
