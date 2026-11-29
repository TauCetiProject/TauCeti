/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Probability.RandomMatrix.ColumnDistance.Basic
import TauCeti.Probability.Independence.LeastCommonDenominator
import TauCeti.Probability.Moments.SubGaussian.AntiConcentration
import TauCeti.Probability.RandomMatrix.RandomSubspace

/-!
# Small distances from a column to the span of the others

Arithmetic anti-concentration for a unit normal to the other columns bounds the probability
that a column lies within distance `t` of their span by a linear term in `t` plus an
exponentially small error in the dimension.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Advances in Mathematics 218 (2008), §5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Metric Set Real Module
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.Probability

private theorem columnDistance_one_le {a B D : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hD : 0 ≤ D) (hd : d ≤ 1) :
    1 ≤ B + (D + exp a) * exp (-a * d) := by
  have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  calc
    1 ≤ exp (a + -a * d) := one_le_exp (by nlinarith)
    _ = exp a * exp (-a * d) := exp_add _ _
    _ ≤ B + (D + exp a) * exp (-a * d) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (exp_pos _).le).trans
        (le_add_of_nonneg_left hB)

private theorem columnDistance_add_exp_le {c b M C t : ℝ} {d : ℕ}
    (hc : 0 < c) (hM : 0 ≤ M) (hC : 0 ≤ C) (hd : 1 ≤ d) :
    let a := min c (c ^ 2 * b / 2)
    M * (2 * t + (c * √d * exp (c * d))⁻¹) +
      4 * exp (1 - (c * √d) ^ 2 * b / 2) + C * exp (-c * d) ≤
        2 * M * t + (M / c + 4 * exp 1 + C + exp a) * exp (-a * d) := by
  intro a
  have hs : 1 ≤ √(d : ℝ) := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (by exact_mod_cast hd)
  have hinv : (c * √d * exp (c * d))⁻¹ ≤ c⁻¹ * exp (-a * d) := by
    rw [mul_inv, ← exp_neg]
    gcongr
    · exact le_mul_of_one_le_right hc.le hs
    · rw [← neg_mul]; gcongr; exact min_le_left _ _
  have hexp : exp (1 - (c * √d) ^ 2 * b / 2) ≤ exp 1 * exp (-a * d) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [mul_pow, sq_sqrt (by positivity)]
    have hle := mul_le_mul_of_nonneg_right (min_le_right c (c ^ 2 * b / 2))
      (Nat.cast_nonneg d)
    linarith
  have hc_exp : exp (-c * d) ≤ exp (-a * d) := by
    gcongr
    exact min_le_left _ _
  calc
    _ ≤ M * (2 * t + c⁻¹ * exp (-a * d)) + 4 * (exp 1 * exp (-a * d)) +
        C * exp (-a * d) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) hM)
        (mul_le_mul_of_nonneg_left hexp (by norm_num)))
        (mul_le_mul_of_nonneg_left hc_exp hC)
    _ = 2 * M * t + (M / c + 4 * exp 1 + C) * exp (-a * d) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)

private theorem exists_mem_orthogonal_col_span_norm_eq_one {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (i : n) :
    ∃ x ∈ (Submodule.span ℝ (range fun j : {j // j ≠ i} ↦
      (WithLp.toLp 2 fun r ↦ A r j : EuclideanSpace ℝ n)))ᗮ, ‖x‖ = 1 := by
  classical
  let v (j : {j // j ≠ i}) : EuclideanSpace ℝ n := WithLp.toLp 2 fun r ↦ A r j
  have hn : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card n - 1 := by simp
  obtain ⟨x, hx, horth⟩ := TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank
    (𝕜 := ℝ) (Finset.univ.image v) (Finset.card_image_le.trans_lt (by
      rw [Finset.card_univ, finrank_euclideanSpace, hcard]
      omega))
  refine ⟨x, ?_, hx⟩
  rw [← orthogonalBilin_innerₗ, Submodule.mem_orthogonalBilin_span]
  rintro _ ⟨j, rfl⟩
  exact horth _ (Finset.mem_image_of_mem v (Finset.mem_univ j))

/-- For a square real matrix, the probability that a column has distance
less than `t` from the span of the others is at most `B t + D exp (-a n)`. Entries are independent,
sub-Gaussian with a common upper variance proxy, have second moments at least one and have a
common law within each column. -/
theorem exists_measureReal_infDist_col_span_lt_le (K : ℝ≥0) :
    ∃ B D a : ℝ, 0 < B ∧ 0 < D ∧ 0 < a ∧
      ∀ {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] {P : Measure Ω}
        {A : Ω → Matrix n n ℝ} {ν : n → Measure ℝ},
        iIndepFun (fun ij : n × n ↦ fun ω ↦ A ω ij.1 ij.2) P →
        (∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) K P) →
        (∀ i j, 1 ≤ ∫ ω, (A ω i j) ^ 2 ∂P) →
        (∀ i j, HasLaw (fun ω ↦ A ω i j) (ν j) P) →
        ∀ (i : n) {t : ℝ}, 0 ≤ t →
        P.real {ω | infDist (WithLp.toLp 2 fun r ↦ A ω r i)
          (Submodule.span ℝ (range fun j : {j // j ≠ i} ↦
            WithLp.toLp 2 fun r ↦ A ω r j) : Set (EuclideanSpace ℝ n)) < t} ≤
          B * t + D * exp (-a * Fintype.card n) := by
  classical
  obtain ⟨c, C, hc, hC, hstruct⟩ :=
    exists_measureReal_exists_mem_orthogonal_span_ne_leastCommonDenominator_lt_le K
  let b := 9 / (4096 * √2 * ((K : ℝ) + 1) ^ 2)
  let M := 16 * π / (c * √b)
  let a := min c (c ^ 2 * b / 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 < M := div_pos (by positivity) (mul_pos hc (sqrt_pos.2 hb))
  have ha : 0 < a := lt_min hc (by positivity)
  refine ⟨2 * M, M / c + 4 * exp 1 + C + exp a, a, by positivity, by positivity, ha, ?_⟩
  intro Ω n _ _ P A ν hind hA hvar hlaw i t ht
  have := hind.isProbabilityMeasure
  by_cases hdim : 2 ≤ Fintype.card n
  swap
  · -- In dimensions zero and one, the exponential term alone bounds the probability.
    exact measureReal_le_one.trans
      (columnDistance_one_le ha.le (by positivity) (by positivity) (by omega))
  have hmeas : AEMeasurable A P := .of_eval fun r ↦ .of_eval fun j ↦ (hA r j).aemeasurable
  have hbball : ∀ v, ((ν i).map (2 * ·)).real (ball v 1) ≤ 1 - b := by
    simpa only [b, NNReal.coe_add, NNReal.coe_one] using
      ((hA i i).mono (le_add_of_nonneg_right zero_le_one)).measureReal_map_two_mul_ball_le
        (hlaw i i) (hvar i i)
  let V (ω : Ω) := Submodule.span ℝ (range fun j : {j // j ≠ i} ↦
    (WithLp.toLp 2 fun r ↦ A ω r j : EuclideanSpace ℝ n))
  let d := Fintype.card n
  let L := c * √d * exp (c * d)
  -- Charge the outer probability that some unit normal has a small LCD.
  have hcodim : Fintype.card n - (Fintype.card n - 1) = 1 := by omega
  let bad := {ω | ∃ x ∈ (V ω)ᗮ, ‖x‖ = 1 ∧
    TauCeti.leastCommonDenominator (c * √(Fintype.card n)) c x < ENNReal.ofReal L}
  have hbad : P.real bad ≤ C * exp (-c * d) := by
    simpa only [hcodim, Nat.cast_one, div_one] using hstruct hind hA hvar hlaw (by omega) i
  have hcol : iIndepFun (fun r ω ↦ A ω r i) P :=
    hind.precomp (g := fun r ↦ (r, i)) (fun _ _ h ↦ congrArg Prod.fst h)
  refine (hind.measureReal_infDist_col_span_lt_le_add hmeas i
    (b := M * (2 * t + L⁻¹) + 4 * exp (1 - (c * √d) ^ 2 * b / 2))
    (bad := bad) (by positivity) ?_).trans ?_
  · -- Off the exceptional event, apply the bound for the fixed span at `ω`.
    intro ω hω
    obtain ⟨x, hx, hx1⟩ := exists_mem_orthogonal_col_span_norm_eq_one (A ω) i
    let α : ℝ≥0 := ⟨c * √d, by positivity⟩
    have hα : (α : ℝ) = c * √d := NNReal.coe_mk _ _
    have hLCD : ENNReal.ofReal L ≤ TauCeti.leastCommonDenominator α c x := by
      rw [hα]
      exact le_of_not_gt (fun hlt ↦ hω ⟨x, hx, hx1, hlt⟩)
    simpa only [M, div_mul_eq_mul_div, hα] using
      hcol.measureReal_infDist_lt_le_of_ofReal_le_leastCommonDenominator
        (fun r ↦ hlaw r i) hbball hx hx1 hc (by dsimp [L, d]; positivity) hLCD ht
  · have hd : 1 ≤ d := by dsimp [d]; omega
    exact (add_le_add le_rfl hbad).trans (columnDistance_add_exp_le hc hM.le hC.le hd)

end TauCeti.Probability
