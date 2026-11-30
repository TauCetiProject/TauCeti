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
# Completion cost at the scales of the signed prime sum

Completing a family that misses at most a fraction `4 / b²` of the target dimensions
by auxiliary forms costs at most `b` times the target dimension. Together with the
height of the determinant ratio this yields the lower bound on covolume plus twice
the index, once the auxiliary-form and determinant-height estimates are supplied.

The budgets are those of `New.Data.mul_completion_cost_le` and `New.Data.integral_forms_long`
in `grh/src/New/Determinant/Twist/LongForms.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open Module Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- If the missing dimension is at most `4 / b²` of the full dimension, the cost of adding
vectors with length budget `2 x₁² b²` and denominator budget `b` is at most `dim * b`. -/
theorem mul_completion_cost_le {n d : ℝ} (hd : 0 ≤ d)
    (hn : (1 - 4 / (D.b : ℝ) ^ 2) * d ≤ n) :
    (d - n) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) ≤ d * D.b := by
  have hb : 0 < (D.b : ℝ) := Nat.cast_pos.mpr D.b_pos
  have hb₁ : 1 ≤ (D.b : ℝ) := Nat.one_le_cast.mpr D.b_pos
  have hb₂ : 72 ≤ (D.b : ℝ) := by
    by_contra! h
    have hlog : log (D.b : ℝ) ≤ log ((2 : ℝ) ^ 7) := log_le_log hb (by linarith)
    simp only [log_pow, Nat.cast_ofNat] at hlog
    linarith [D.sixty_four_le_log_b, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hX : (D.x₁ : ℝ) ^ 4 ≤ D.b := by
    exact_mod_cast (pow_le_pow_right₀ D.x₁_pos (by decide : 4 ≤ 10 ^ 6)).trans D.pow_x₁_le_b
  have hbudget : 8 * (D.x₁ : ℝ) ^ 2 + 4 / D.b ≤ D.b := by
    have hsquare := sq_nonneg ((D.x₁ : ℝ) ^ 2 - 8)
    have hinv : 4 / (D.b : ℝ) ≤ 4 := (div_le_iff₀ hb).mpr (by linarith only [hb₁])
    nlinarith only [hsquare, hX, hb₂, hinv]
  calc
    _ ≤ (4 / (D.b : ℝ) ^ 2 * d) * (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 + D.b) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = d * (8 * (D.x₁ : ℝ) ^ 2 + 4 / D.b) := by field_simp; ring
    _ ≤ d * D.b := mul_le_mul_of_nonneg_left hbudget hd

open PrimePadicIso

/-- The product-formula step of the covolume lower bound for admissible data. The auxiliary
vectors must span modulo the given family and be short at every conjugate. After scaling,
their images under the chosen twists must be integral at both conjugate embeddings. The
inverse squared scaling costs at most `b` in height. The remaining input is the upper bound
for the height of the ratio of squared norm determinants. -/
theorem le_covolume_add_two_mul_index_of_auxiliary
    {T C V n : Type*} [One T] [Fintype C] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    {L : TwistedLattice S C V} {y : n → V} {c δ H : ℝ} (hy : LinearIndependent ℂ y)
    (hrank : (1 - 4 / (D.b : ℝ) ^ 2) * finrank ℂ V ≤ (Fintype.card n : ℝ))
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    {A : Set V} (hspan : Submodule.span ℂ (Set.range y ∪ A) = ⊤)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : T → ℂˣ) (href : Function.Injective (L.lift 1))
    (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    (hint : ∀ v ∈ A, ∀ ι,
      L.lift (t ι) ((γ (t ι) : ℂ) • v) ∈ L.integral (t ι) ι (ht ι) ∧
      L.lift (t ι) ((γ (t ι) : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ,
      L.normSqAt σ v ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ (t ι) : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) D.b)
    (hvolume : let E := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
        ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 4
      HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
        (finrank ℂ V * (D.b + E - H))) :
    (finrank ℂ V : ℝ) * (H - 3 * ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) *
      ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 4)) ≤ c + 2 * δ := by
  let f := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ)
  let E := f * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 4
  have hprod := hc.add_two_mul_index_nonneg_of_span_eq_top hindex hy hspan t ht (γ ∘ t)
    href hinj (fun v hv ι ↦ (hint v hv ι).2) (fun v hv ι ↦ (hint v hv ι).1)
    hshort hdenom hvolume
  have hcost := D.mul_completion_cost_le (Nat.cast_nonneg _) hrank
  have hf : 1 ≤ f := Nat.one_le_cast.mpr Fintype.card_pos
  have hE : (D.b : ℝ) ≤ E := by
    have hx : 1 ≤ (x : ℝ) := Nat.one_le_cast.mpr D.x_pos
    have hl : 1 ≤ log (D.b : ℝ) ^ 4 := one_le_pow₀ (by linarith [D.sixty_four_le_log_b])
    dsimp only [E]
    calc
      (D.b : ℝ) ≤ x * D.b := le_mul_of_one_le_left (by positivity) hx
      _ ≤ f * (x * D.b) := le_mul_of_one_le_left (by positivity) hf
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have hE' := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (finrank ℂ V))
  have hout : (finrank ℂ V : ℝ) * (H - 3 * E) ≤ c + 2 * δ := by
    linear_combination hprod + hcost + 2 * hE'
  exact hout

end TauCeti.OneSidedBound.AdmissibleData
