/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.Combinatorics.Young.WenzlDimension
import TauCeti.Combinatorics.Young.Covers
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Schur weights for the unit-circle Hecke tower

The Schur polynomial at the centered `k`-letter alphabet
`exp (i (2j - (k - 1)) θ)`, for `0 ≤ j < k`, is the sine Vandermonde quotient.
At `θ = π / l` this gives strictly positive weights on the `(k, l)` alcove and zero on
its first affine wall by the existing Wenzl dimension theory. The normalized weights
satisfy the one-box branching identity on the alcove.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Sections 2–3.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, Section 3,
  Example 1 (principal specialization of the bialternant).
-/

public section

open Finset MvPolynomial YoungDiagram

namespace TauCeti.TypeAHeckeAlgebra

/-- The centered geometric alphabet at angle `θ` for Schur weights with `k` rows. -/
noncomputable def schurWeightAlphabet (k : ℕ) (θ : ℝ) (j : Fin k) : ℂ :=
  Complex.exp (((2 : ℂ) * (j : ℕ) - (k - 1 : ℕ)) * Complex.I * θ)

/-- The centered geometric alphabet progresses by `exp (2 i θ)`. -/
theorem schurWeightAlphabet_eq_exp_mul_pow (k : ℕ) (θ : ℝ) (j : Fin k) :
    schurWeightAlphabet k θ j =
      Complex.exp (-((k - 1 : ℕ) : ℂ) * Complex.I * θ) *
        Complex.exp (2 * Complex.I * θ) ^ (j : ℕ) := by
  rw [schurWeightAlphabet, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  ring

private theorem exp_pow_sub_exp_pow (θ : ℝ) (a b : ℕ) :
    Complex.exp (2 * Complex.I * θ) ^ b - Complex.exp (2 * Complex.I * θ) ^ a =
      (-2 * Complex.I) * Complex.exp (((a : ℂ) + b) * Complex.I * θ) *
        Complex.sin (((a : ℂ) - b) * θ) := by
  let x : ℂ := ((a : ℂ) - b) * θ
  let y : ℂ := ((a : ℂ) + b) * Complex.I * θ
  have h₁ : y + x * Complex.I = (a : ℂ) * (2 * Complex.I * θ) := by
    dsimp [x, y]
    ring
  have h₂ : y + -(x * Complex.I) = (b : ℂ) * (2 * Complex.I * θ) := by
    dsimp [x, y]
    ring
  calc
    _ = Complex.exp y * (Complex.exp (-(x * Complex.I)) - Complex.exp (x * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, h₁, h₂,
        Complex.exp_natCast_mul, Complex.exp_natCast_mul]
    _ = _ := by rw [← Complex.neg_two_mul_I_mul_sin]; dsimp [x, y]; ring

-- Each exponent occurs in exactly `k - 1` pairs, cancelling the centering phase.
private theorem schurWeightAlphabet_alternant_phase (k : ℕ) (θ : ℝ) (α : ℕ → ℕ) :
    (∑ j : Fin k, -(k - 1 : ℕ) * Complex.I * θ * (α j : ℂ)) +
      (∑ i ∈ range k, ∑ j ∈ Ico (i + 1) k, ((α i : ℂ) + α j) * Complex.I * θ) = 0 := by
  have hpair (f : ℕ → ℂ) :
      ∑ i ∈ range k, ∑ j ∈ Ico (i + 1) k, (f i + f j) =
        (k - 1 : ℕ) * ∑ i ∈ range k, f i := by
    simp only [sum_add_distrib]
    have h := sum_Ico_Ico_comm' 0 k (fun _ j => f j)
    simp only [← range_eq_Ico] at h
    rw [h]
    simp only [sum_const, Nat.card_Ico, card_range, nsmul_eq_mul]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_mul, ← Nat.cast_add]
    congr 2
    have := mem_range.mp hi
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j => -(k - 1 : ℕ) * Complex.I * θ * (α j : ℂ)),
    ← mul_sum]
  simp_rw [← sum_mul]
  rw [hpair]
  ring

private theorem eval_schurWeightAlphabet_alternant (k : ℕ) (θ : ℝ) (α : ℕ → ℕ) :
    eval (schurWeightAlphabet k θ) (alternant (Fin k) ℂ fun j => α j) =
      ∏ i ∈ range k, ∏ j ∈ Ico (i + 1) k,
        (-2 * Complex.I) * Complex.sin (((α i : ℂ) - α j) * θ) := by
  let q := Complex.exp (2 * Complex.I * θ)
  let c := Complex.exp (-((k - 1 : ℕ) : ℂ) * Complex.I * θ)
  have hdet : eval (schurWeightAlphabet k θ) (alternant (Fin k) ℂ fun j => α j) =
      (∏ j : Fin k, c ^ α j) * eval (fun j : Fin k => q ^ (j : ℕ))
        (alternant (Fin k) ℂ fun j => α j) := by
    simp only [eval_alternant, schurWeightAlphabet_eq_exp_mul_pow, mul_pow]
    exact Matrix.det_mul_row _ _
  rw [hdet, ← aeval_eq_eval, aeval_pow_alternant]
  have hfactor (i : ℕ) :
      (∏ j ∈ Ico (i + 1) k, (q ^ α j - q ^ α i)) =
        Complex.exp (∑ j ∈ Ico (i + 1) k, ((α i : ℂ) + α j) * Complex.I * θ) *
          ∏ j ∈ Ico (i + 1) k, (-2 * Complex.I) * Complex.sin (((α i : ℂ) - α j) * θ) := by
    rw [Complex.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    dsimp only [q]
    rw [exp_pow_sub_exp_pow, mul_left_comm, mul_assoc]
  simp_rw [hfactor]
  rw [prod_mul_distrib, ← Complex.exp_sum]
  have hc : (∏ j : Fin k, c ^ α j) =
      Complex.exp (∑ j : Fin k, -(k - 1 : ℕ) * Complex.I * θ * (α j : ℂ)) := by
    rw [Complex.exp_sum]
    refine prod_congr rfl fun j _ => ?_
    dsimp only [c]
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [hc, ← mul_assoc, ← Complex.exp_add, schurWeightAlphabet_alternant_phase,
    Complex.exp_zero, one_mul]

/-- Schur evaluation at the centered geometric alphabet, expressed as a real sine product.
It applies whenever the staircase alternant has no zero factor. -/
theorem eval_schurWeightAlphabet_diagramSchurPoly {k : ℕ} {θ : ℝ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ k) (hθ : ∀ d : ℕ, 0 < d → d < k → Real.sin (d * θ) ≠ 0) :
    eval (schurWeightAlphabet k θ) (diagramSchurPoly k ℂ μ) =
      ((∏ i ∈ range k, ∏ j ∈ Ico (i + 1) k,
        Real.sin (((μ.betaNumber k i : ℝ) - μ.betaNumber k j) * θ) /
          Real.sin (((j : ℝ) - i) * θ) : ℝ) : ℂ) := by
  have h := congrArg (eval (schurWeightAlphabet k θ))
    (diagramSchurPoly_mul_alternant (R := ℂ) k μ hμ)
  rw [map_mul, eval_schurWeightAlphabet_alternant k θ (fun j => k - 1 - j),
    eval_schurWeightAlphabet_alternant k θ (μ.betaNumber k)] at h
  have hstair (i j : ℕ) (hij : i ∈ range k) (hj : j ∈ Ico (i + 1) k) :
      Complex.sin ((((k - 1 - i : ℕ) : ℂ) - (k - 1 - j : ℕ)) * θ) =
        (Real.sin (((j : ℝ) - i) * θ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
    have hi := mem_range.mp hij
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    congr 2
    push_cast [Nat.cast_sub (show i ≤ k - 1 by omega),
      Nat.cast_sub (show j ≤ k - 1 by omega)]
    ring
  have hden (i j : ℕ) (hj : j ∈ Ico (i + 1) k) :
      Real.sin (((j : ℝ) - i) * θ) ≠ 0 := by
    obtain ⟨_, _⟩ := mem_Ico.mp hj
    rw [← Nat.cast_sub (show i ≤ j by omega)]
    exact hθ (j - i) (by omega) (by omega)
  refine mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i hi => prod_ne_zero_iff.mpr fun j hj =>
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (hstair i j hi hj ▸ Complex.ofReal_ne_zero.mpr (hden i j hj))) (h.trans ?_)
  push_cast
  simp_rw [← prod_mul_distrib]
  refine prod_congr rfl fun i hi => prod_congr rfl fun j hj => ?_
  rw [hstair i j hi hj]
  push_cast
  have hd : Complex.sin (((j : ℂ) - i) * θ) ≠ 0 := by
    exact_mod_cast hden i j hj
  rw [mul_left_comm (_ / _) (-2 * Complex.I), ← mul_assoc]
  rw [mul_assoc (-2 * Complex.I), div_mul_cancel₀ _ hd]

/-- The centered Schur evaluation equals the Wenzl dimension in the rank-`k` alcove
normalization. The identity holds throughout the height bound, including at the affine wall. -/
theorem eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension {k l : ℕ} (hkl : k ≤ l)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ k) :
    eval (schurWeightAlphabet k (Real.pi / l)) (diagramSchurPoly k ℂ μ) =
      μ.wenzlDimension k l := by
  rw [eval_schurWeightAlphabet_diagramSchurPoly hμ (fun d hd hdk => by
    rw [← mul_div_assoc]
    exact (sin_mul_pi_div_pos (Nat.cast_pos.mpr hd) (Nat.cast_lt.mpr (hdk.trans_le hkl))).ne'),
    Complex.ofReal_inj, wenzlDimension_def]
  -- Reverse the order of the triangular product, keeping the same pairs of rows.
  rw [prod_sigma', prod_sigma']
  refine prod_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · simp only [Sigma.forall, mem_sigma, mem_range, mem_Ico]
    omega
  · simp only [Sigma.forall, mem_sigma, mem_range, mem_Ico]
    omega
  · rintro ⟨i, j⟩ hij
    dsimp only
    simp only [mem_sigma, mem_range, mem_Ico] at hij
    have hrow := μ.rowLen_anti i j (by omega)
    have hβ : μ.betaNumber k i - μ.betaNumber k j =
        μ.rowLen i - μ.rowLen j + (j - i) := by
      simp only [betaNumber_def]
      omega
    rw [← Nat.cast_sub (μ.betaNumber_lt_betaNumber (by omega) hij.2.2).le, hβ,
      ← Nat.cast_sub (show i ≤ j by omega), ← mul_div_assoc, ← mul_div_assoc]

private theorem eval_schurWeightAlphabet_eq_zero_of_covBy {k l : ℕ} (hkl : k ≤ l)
    {μ ν : YoungDiagram} (hμ : μ.IsHeckeAdmissible k l) (hedge : μ ⋖ ν)
    (hν : ¬ ν.IsHeckeAdmissible k l) :
    eval (schurWeightAlphabet k (Real.pi / l)) (diagramSchurPoly k ℂ ν) = 0 := by
  by_cases hheight : ν.colLen 0 ≤ k
  · rw [eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl hheight,
      Complex.ofReal_eq_zero]
    obtain ⟨c, hc, rfl⟩ := YoungDiagram.covBy_iff.mp hedge
    exact not_not.mp ((hμ.wenzlDimension_addCell_ne_zero_iff hkl hc hheight).not.mpr hν)
  · rw [diagramSchurPoly_eq_zero_of_lt_colLen (Nat.lt_of_not_ge hheight), map_zero]

open scoped Classical in
/-- One-box branching for centered Schur evaluations. Only alcove successors contribute
to the Pieri sum at angle `π / l`. -/
theorem sum_eval_schurWeightAlphabet_diagramSchurPoly {k l : ℕ} (hkl : k ≤ l)
    {μ : YoungDiagram} (hμ : μ.IsHeckeAdmissible k l) :
    let x := schurWeightAlphabet k (Real.pi / l)
    (∑ j, x j) * eval x (diagramSchurPoly k ℂ μ) =
      ∑ p : (μ.card + 1).Partition with
        (ofPartition p).InterlacedBy μ ∧ (ofPartition p).IsHeckeAdmissible k l,
        eval x (diagramSchurPoly k ℂ (ofPartition p)) := by
  let x := schurWeightAlphabet k (Real.pi / l)
  have h := congrArg (eval x) (hsymm_mul_diagramSchurPoly (N := k) (R := ℂ) μ 1)
  simp only [hsymm_one, map_mul, map_sum, eval_X] at h
  refine h.trans (sum_subset ?_ ?_).symm
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
  · intro p hp hp'
    have hinter := (mem_filter.mp hp).2
    have hcard := card_ofPartition p
    have hlt : μ < ofPartition p := lt_of_le_of_ne hinter.le (by
      intro he
      rw [← he] at hcard
      omega)
    have hedge : μ ⋖ ofPartition p := by
      refine (covBy_iff_lt_covBy_grade (𝕆 := ℕ)).mpr ⟨hlt, ?_⟩
      rw [grade_eq_card, grade_eq_card, hcard]
      exact Order.covBy_add_one _
    exact eval_schurWeightAlphabet_eq_zero_of_covBy hkl hμ hedge
      (fun hν => hp' (mem_filter.mpr ⟨mem_univ _, hinter, hν⟩))

/-- The sum of the centered geometric alphabet is the symmetric quantum integer
`sin (k θ) / sin θ`. -/
theorem sum_schurWeightAlphabet (k : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (∑ i, schurWeightAlphabet k θ i) = (Real.sin (k * θ) / Real.sin θ : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp
  simp only [schurWeightAlphabet_eq_exp_mul_pow, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (2 * Complex.I * θ) ^ j)]
  push_cast
  rw [eq_div_iff (by exact_mod_cast hθ : Complex.sin (θ : ℂ) ≠ 0), mul_assoc,
    Complex.geom_sum_exp_two_mul_I_mul_mul_sin, ← mul_assoc, ← Complex.exp_add]
  have hphase : -((k - 1 : ℕ) : ℂ) * Complex.I * θ +
      Complex.I * (((k : ℂ) - 1) * θ) = 0 := by
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
    ring
  rw [hphase, Complex.exp_zero, one_mul]

/-- The sum of the centered alphabet at angle `π / l` is the Wenzl dimension of one box. -/
theorem sum_schurWeightAlphabet_eq_wenzlDimension {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l)
    (hl : 1 < l) :
    (∑ i, schurWeightAlphabet k (Real.pi / l) i) = (rect 1 1).wenzlDimension k l := by
  rw [sum_schurWeightAlphabet _ (sin_pi_div_pos (Nat.one_lt_cast.mpr hl)).ne',
    wenzlDimension_rect_one_one hk hkl hl, mul_div_assoc]

/-- The weight per path ending at `μ` for the unit-circle Hecke tower, obtained by
dividing its Wenzl dimension by the fundamental dimension to the power `μ.card`. -/
noncomputable def alcoveSchurWeight (k l : ℕ) (μ : YoungDiagram) : ℝ :=
  μ.wenzlDimension k l / (rect 1 1).wenzlDimension k l ^ μ.card

/-- The dimension quotient defining the normalized Schur weight. -/
theorem alcoveSchurWeight_def (k l : ℕ) (μ : YoungDiagram) :
    alcoveSchurWeight k l μ = μ.wenzlDimension k l / (rect 1 1).wenzlDimension k l ^ μ.card :=
  (rfl)

/-- The empty path has weight one. -/
@[simp] theorem alcoveSchurWeight_bot {k l : ℕ} (hkl : k ≤ l) :
    alcoveSchurWeight k l ⊥ = 1 := by
  simp [alcoveSchurWeight_def, wenzlDimension_bot hkl, YoungDiagram.card]

private theorem fundamentalDimension_pos {k l : ℕ} (hk : 0 < k) (hkl : k < l) :
    0 < (rect 1 1).wenzlDimension k l := by
  have hl : 1 < l := by omega
  rw [wenzlDimension_rect_one_one hk hkl.le hl]
  exact div_pos (sin_mul_pi_div_pos (Nat.cast_pos.mpr hk) (Nat.cast_lt.mpr hkl))
    (sin_pi_div_pos (Nat.one_lt_cast.mpr hl))

/-- The normalized Schur weights of admissible diagrams are strictly positive. -/
theorem alcoveSchurWeight_pos {k l : ℕ} (hk : 0 < k) (hkl : k < l) {μ : YoungDiagram}
    (hμ : μ.IsHeckeAdmissible k l) : 0 < alcoveSchurWeight k l μ := by
  rw [alcoveSchurWeight_def]
  exact div_pos (hμ.wenzlDimension_pos hkl.le) (pow_pos (fundamentalDimension_pos hk hkl) _)

open scoped Classical in
/-- The weight of an alcove path is the sum of the weights of its one-box extensions
within the alcove. -/
theorem alcoveSchurWeight_eq_sum {k l : ℕ} (hk : 0 < k) (hkl : k < l) {μ : YoungDiagram}
    (hμ : μ.IsHeckeAdmissible k l) :
    alcoveSchurWeight k l μ =
      ∑ p : (μ.card + 1).Partition with
        (ofPartition p).InterlacedBy μ ∧ (ofPartition p).IsHeckeAdmissible k l,
        alcoveSchurWeight k l (ofPartition p) := by
  have hl : 1 < l := by omega
  have h := sum_eval_schurWeightAlphabet_diagramSchurPoly hkl.le hμ
  dsimp only at h
  rw [sum_schurWeightAlphabet_eq_wenzlDimension hk hkl.le hl,
    eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl.le
      ((isHeckeAdmissible_iff μ k l).mp hμ).1] at h
  have hre : (rect 1 1).wenzlDimension k l * μ.wenzlDimension k l =
      ∑ p : (μ.card + 1).Partition with
        (ofPartition p).InterlacedBy μ ∧ (ofPartition p).IsHeckeAdmissible k l,
        (ofPartition p).wenzlDimension k l := by
    apply Complex.ofReal_injective
    push_cast
    rw [h]
    exact sum_congr rfl fun p hp =>
      eval_schurWeightAlphabet_diagramSchurPoly_eq_wenzlDimension hkl.le
        ((isHeckeAdmissible_iff (ofPartition p) k l).mp (mem_filter.mp hp).2.2).1
  simp only [alcoveSchurWeight_def, card_ofPartition, div_eq_mul_inv]
  rw [← sum_mul, ← hre, ← div_eq_mul_inv, ← div_eq_mul_inv, pow_succ',
    mul_div_mul_left _ _ (fundamentalDimension_pos hk hkl).ne']

end TauCeti.TypeAHeckeAlgebra
