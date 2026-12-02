/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.Height.LatticeOverPairs.AuxiliaryCompletion
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Lower covolume bounds for nearly complete families

If a family on the target misses at most `4 / b²` of the dimensions, completing it with
auxiliary vectors of logarithmic squared length at most `2 * x₁² * b²` costs at most
`dim * b`, including their denominator budget. The separation of the two cutoffs makes this
cost negligible compared to the error in the height bound for the determinant ratio.

The comparison is the final step of `New.Data.integral_forms_long` in
`New/Determinant/Twist/LongForms.lean` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead1/grh
-/

public section

open Module Real TauCeti.PrimePadicIso
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- At most `4d / b²` auxiliary vectors, each with a cost of `2x₁²b² + b`, have a total
cost at most `d * b` on the separated cutoffs of admissible data. -/
theorem mul_auxiliary_completion_cost_le {k d : ℕ}
    (hk : (k : ℝ) ≤ 4 / (D.b : ℝ) ^ 2 * d) :
    (k : ℝ) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ (d : ℝ) * D.b := by
  have hb : 0 < (D.b : ℝ) := Nat.cast_pos.mpr D.b_pos
  have hb₆₄ : 64 ≤ (D.b : ℝ) := D.sixty_four_le_log_b.trans (log_le_self hb.le)
  have hX₁ : 1 ≤ D.x₁ := D.x₁_pos
  have hX₆ : D.x₁ ^ 6 ≤ D.b :=
    (pow_le_pow_right₀ hX₁ (by decide : 6 ≤ (10 ^ 6 : ℕ))).trans D.pow_x₁_le_b
  have hX : 16 * (D.x₁ : ℝ) ^ 2 ≤ D.b := by
    rcases eq_or_lt_of_le hX₁ with he | hlt
    · rw [← he]
      have h16 : (16 : ℝ) ≤ D.b := (by norm_num : (16 : ℝ) ≤ 64).trans hb₆₄
      simpa only [Nat.cast_one, one_pow, mul_one] using h16
    have h₄ : (16 : ℝ) ≤ (D.x₁ : ℝ) ^ 4 := by
      calc
        16 = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hlt) _
    calc
      16 * (D.x₁ : ℝ) ^ 2 ≤ (D.x₁ : ℝ) ^ 4 * (D.x₁ : ℝ) ^ 2 := by gcongr
      _ = (D.x₁ : ℝ) ^ 6 := by ring
      _ ≤ D.b := by exact_mod_cast hX₆
  have hinv : (4 : ℝ) / D.b ≤ 1 := (div_le_iff₀ hb).mpr (by linarith)
  calc
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) := by
      gcongr
    _ = (d : ℝ) * (8 * (D.x₁ : ℝ) ^ 2 + 4 / D.b) := by field_simp; ring
    _ ≤ (d : ℝ) * D.b := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- The lower covolume-plus-index estimate from auxiliary vectors and a determinant-ratio
height bound. The `m`-fold lifts in the application are the lifts of `L`, and `H` is the
main amount. Only the distinguished lift and the lifts selected at the individual
embeddings need to be injective. -/
theorem finrank_mul_sub_le_covolume_add_two_mul_index_of_auxiliary
    {T C V n : Type*} [One T] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : T → Type*} [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] [Fintype n] [DecidableEq n]
    (L : TwistedLattice S C V) {y : n → V} (hy : LinearIndependent ℂ y)
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    {c δ : ℝ} (hc : L.CovolumeLE y c) (hindex : PrimePadicIso.IndexLe L.integralVectors y δ)
    {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex) (γ : PrimePadicIso → ℂˣ)
    (href : Function.Injective (L.lift 1)) (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hconj : ∀ ι v, v ∈ A → L.lift (t ι) ((γ ι : ℂ) • v) ∈
      L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ ι v, v ∈ A → L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ,
      L.normSqAt σ v ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    (H : ℝ) :
    let E := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log D.b ^ 4
    HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (D.b + E - H)) →
    finrank ℂ V * (H - 3 * E) ≤ c + 2 * δ := by
  intro E hvolume
  have hbound := hc.add_two_mul_index_nonneg_of_span_eq_top hindex hy hspan t ht
    γ href hinj hconj hint hshort hdenom hvolume
  have hk : (↑(finrank ℂ V - Fintype.card n) : ℝ) ≤ 4 / (D.b : ℝ) ^ 2 * finrank ℂ V := by
    rw [Nat.cast_sub hy.fintype_card_le_finrank]
    linarith
  have hcost := D.mul_auxiliary_completion_cost_le hk
  have hE : (D.b : ℝ) ≤ E := by
    have hf : 1 ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ := Fintype.card_pos
    have hx : 1 ≤ x := D.x_pos
    have hlog : 1 ≤ log (D.b : ℝ) := by linarith [D.sixty_four_le_log_b]
    calc
      (D.b : ℝ) = 1 * (1 * D.b) * 1 ^ 4 := by ring
      _ ≤ E := by
        dsimp only [E]
        gcongr <;> exact_mod_cast (by assumption : 1 ≤ _)
  -- Charge the completion and the additive determinant error to two copies of `E`.
  have hlast := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (finrank ℂ V))
  linarith

end TauCeti.OneSidedBound.AdmissibleData
