/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Symmetrizer
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The characteristic speeds and sound cones of the compressible Euler system

Let `σ(U; ζ)` be the symbol of the symmetric hyperbolic compressible Euler system at an admissible
state `U = (ρ, v, s)` and a spacetime covector `ζ = (ζ₀, ζ')`, and `c` the sound speed of `U`. The
quantity `ζ (1, v) = ζ₀ + v · ζ'` is the symbol of the material derivative, and

    det (σ(U; ζ) - λ A⁰(U)) = det A⁰(U) (ζ (1, v) - λ)ⁿ ((ζ (1, v) - λ)² - c² |ζ'|²),

so the characteristic speeds are `ζ (1, v)` with multiplicity `n` and `ζ (1, v) ± c |ζ'|`. The
symbol is positive semidefinite exactly when `ζ (1, v) ≥ c |ζ'|`, and positive definite exactly
when this inequality is strict. So a round cone of speed `c'` about the velocity `w` dominates the
system at `U` when `c' ≥ c + |v - w|`, and in space dimension `n ≥ 1` only then: in that dimension
the sound cone `(c, v)` is the least dominating cone.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.det_quasilinearSystem_symbol_sub_smul`: the
  characteristic polynomial of the symbol relative to `A⁰`.
* `TauCeti.CompressibleEuler.EquationOfState.det_quasilinearSystem_symbol_eq_zero_iff`: the
  characteristic covectors.
* `TauCeti.CompressibleEuler.EquationOfState.posSemidef_quasilinearSystem_symbol_iff` and
  `TauCeti.CompressibleEuler.EquationOfState.posDef_quasilinearSystem_symbol_iff`: the covectors
  with positive semidefinite and positive definite symbol.
* `TauCeti.CompressibleEuler.EquationOfState.dominates_quasilinearSystem_of_le` and
  `TauCeti.CompressibleEuler.EquationOfState.dominates_quasilinearSystem_iff`: the dominating round
  cones.
* `TauCeti.CompressibleEuler.EquationOfState.acousticalCone`: the acoustical cone map
  `U ↦ (c(U), v(U))`, continuous and dominating.

## References

* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer (2016),
  Chapter V, §5.1.
-/

public section

open Set Matrix ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The spatial part of a spacetime covector is represented by a vector `k` with the same norm. -/
private theorem exists_spatial_representative (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ∃ k : EuclideanSpace ℝ (Fin n), ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ = ‖k‖ ∧
      (∀ i, ζ (0, EuclideanSpace.single i 1) = k i) ∧ ∀ w, ζ (1, w) = ζ (1, 0) + ⟪k, w⟫ := by
  have h (w : EuclideanSpace ℝ (Fin n)) : ζ (0, w) =
      ⟪(InnerProductSpace.toDual ℝ _).symm (ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))), w⟫ := by
    simp
  refine ⟨_, ((InnerProductSpace.toDual ℝ _).symm.norm_map _).symm, fun i ↦ ?_, fun w ↦ ?_⟩
  · rw [h, EuclideanSpace.inner_single_right]
    simp
  · rw [← h, ← map_add]
    simp

/-- The quadratic form of the symbol of the Euler system, for the spatial covector `k`. -/
private theorem dotProduct_symbol_mulVec_stateEquiv (hU : (U.1, U.2.2) ∈ e.domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {k : EuclideanSpace ℝ (Fin n)}
    (hk : ∀ i, ζ (0, EuclideanSpace.single i 1) = k i)
    (hζ : ∀ w, ζ (1, w) = ζ (1, 0) + ⟪k, w⟫) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    (stateEquiv n Y).ofLp ⬝ᵥ (e.quasilinearSystem n).symbol (stateEquiv n U) ζ *ᵥ
        (stateEquiv n Y).ofLp =
      ζ (1, U.2.1) * (e.pressureVariation U Y ^ 2 / (U.1 * e.soundSpeed (U.1, U.2.2) ^ 2) +
          U.1 * ‖Y.2.1‖ ^ 2 + Y.2.2 ^ 2) +
        2 * e.pressureVariation U Y * ⟪k, Y.2.1⟫ := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hP := (e.densityDerivative_pos hU).ne'
  rw [quasilinearSystem_symbol hU, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec]
  simp only [hk]
  rw [sum_smul_materialCoefficient_mulVec, smul_stateEquiv_ofLp_add,
    dotProduct_symmetrizer_mulVec hU, hζ U.2.1, e.soundSpeed_sq hU]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul, real_inner_comm Y.2.1 k]
  simp only [pressureVariation_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  field_simp
  ring

/-- The lower bound for the quadratic form of the symbol: by the inequality between arithmetic
and geometric means the mixed term is at most `c |k|` times the acoustic part. -/
private theorem mul_le_symbol_form {ρ c θ π σ : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (k y : EuclideanSpace ℝ (Fin n)) :
    (θ - c * ‖k‖) * (π ^ 2 / (ρ * c ^ 2) + ρ * ‖y‖ ^ 2) + θ * σ ^ 2 ≤
      θ * (π ^ 2 / (ρ * c ^ 2) + ρ * ‖y‖ ^ 2 + σ ^ 2) + 2 * π * ⟪k, y⟫ := by
  have h₁ : |π * ⟪k, y⟫| ≤ |π| * (‖k‖ * ‖y‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k y) (abs_nonneg π)
  have h₂ : 2 * (|π| * ‖y‖) ≤ c * (π ^ 2 / (ρ * c ^ 2) + ρ * ‖y‖ ^ 2) := by
    have h : c * (π ^ 2 / (ρ * c ^ 2) + ρ * ‖y‖ ^ 2) - 2 * (|π| * ‖y‖) =
        (|π| - ρ * c * ‖y‖) ^ 2 / (ρ * c) := by
      rw [sub_sq, sq_abs]
      field_simp
      ring
    have : 0 ≤ (|π| - ρ * c * ‖y‖) ^ 2 / (ρ * c) := by positivity
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg k)
  nlinarith [neg_abs_le (π * ⟪k, y⟫)]

/-- For every covector there is a nonzero variation on which the quadratic form of the symbol is a
positive multiple of `ζ (1, v) - c |ζ'|`. -/
private theorem exists_symbol_form_eq (hU : (U.1, U.2.2) ∈ e.domain) (θ : ℝ)
    (k : EuclideanSpace ℝ (Fin n)) :
    ∃ Y ≠ 0, ∃ a > 0,
      θ * (e.pressureVariation U Y ^ 2 / (U.1 * e.soundSpeed (U.1, U.2.2) ^ 2) +
          U.1 * ‖Y.2.1‖ ^ 2 + Y.2.2 ^ 2) + 2 * e.pressureVariation U Y * ⟪k, Y.2.1⟫ =
        a * (θ - e.soundSpeed (U.1, U.2.2) * ‖k‖) := by
  have hρ : 0 < U.1 := (e.domain_subset hU).1
  have hP := e.densityDerivative_pos hU
  have hc := e.soundSpeed_pos hU
  have hc₂ := e.soundSpeed_sq hU
  set c := e.soundSpeed (U.1, U.2.2)
  by_cases hk : k = 0
  · -- The entropy variation at constant pressure.
    refine ⟨(-(e.entropyDerivative (U.1, U.2.2) / e.densityDerivative (U.1, U.2.2)), 0, 1),
      fun h ↦ one_ne_zero (congr_arg (·.2.2) h), 1, one_pos, ?_⟩
    have h₀ : e.pressureVariation U
        (-(e.entropyDerivative (U.1, U.2.2) / e.densityDerivative (U.1, U.2.2)), 0, 1) = 0 := by
      rw [pressureVariation_def]
      field_simp
      ring
    simp [h₀, hk]
  · -- The sound wave travelling in the direction `-k`.
    have : 0 < ‖k‖ := norm_pos_iff.2 hk
    refine ⟨(U.1 * ‖k‖ / c, -k, 0), fun h ↦ hk (by simpa using congr_arg (·.2.1) h),
      2 * U.1 * ‖k‖ ^ 2, by positivity, ?_⟩
    have h₀ : e.pressureVariation U (U.1 * ‖k‖ / c, -k, 0) = U.1 * c * ‖k‖ := by
      rw [pressureVariation_def, ← hc₂]
      field_simp
      ring
    rw [h₀]
    simp only [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- **The covectors with positive semidefinite symbol.** At an admissible state the symbol of the
Euler system at `ζ` is positive semidefinite exactly when `c |ζ'| ≤ ζ (1, v)`. -/
theorem posSemidef_quasilinearSystem_symbol_iff (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).PosSemidef ↔
      e.soundSpeed (U.1, U.2.2) * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤
        ζ (1, U.2.1) := by
  obtain ⟨k, hnorm, hk, hζ⟩ := exists_spatial_representative ζ
  have hρ : 0 < U.1 := (e.domain_subset hU).1
  have hc := e.soundSpeed_pos hU
  rw [hnorm, posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨Y, -, a, ha, hY⟩ := exists_symbol_form_eq hU (ζ (1, U.2.1)) k
    have h₀ := h (stateEquiv n Y).ofLp
    rw [star_trivial, dotProduct_symbol_mulVec_stateEquiv hU hk hζ, hY] at h₀
    linarith [nonneg_of_mul_nonneg_right h₀ ha]
  · refine fun h ↦ ⟨QuasilinearSystem.isHermitian_symbol _ _ _, fun x ↦ ?_⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, x = (stateEquiv n Y).ofLp :=
      ⟨(stateEquiv n).symm (WithLp.toLp 2 x), by simp⟩
    rw [star_trivial, dotProduct_symbol_mulVec_stateEquiv hU hk hζ]
    refine le_trans ?_ (mul_le_symbol_form hρ hc k Y.2.1)
    have hθ : 0 ≤ ζ (1, U.2.1) := (by positivity : 0 ≤ _ * ‖k‖).trans h
    have := sub_nonneg.2 h
    positivity

/-- **The covectors with positive definite symbol.** At an admissible state the symbol of the Euler
system at `ζ` is positive definite exactly when `c |ζ'| < ζ (1, v)`. -/
theorem posDef_quasilinearSystem_symbol_iff (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).PosDef ↔
      e.soundSpeed (U.1, U.2.2) * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ <
        ζ (1, U.2.1) := by
  obtain ⟨k, hnorm, hk, hζ⟩ := exists_spatial_representative ζ
  have hρ : 0 < U.1 := (e.domain_subset hU).1
  have hc := e.soundSpeed_pos hU
  rw [hnorm, posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨Y, hY₀, a, ha, hY⟩ := exists_symbol_form_eq hU (ζ (1, U.2.1)) k
    have h₀ := h (x := (stateEquiv n Y).ofLp) (by simpa using hY₀)
    rw [star_trivial, dotProduct_symbol_mulVec_stateEquiv hU hk hζ, hY] at h₀
    linarith [pos_of_mul_pos_right h₀ ha.le]
  · refine fun h ↦ ⟨QuasilinearSystem.isHermitian_symbol _ _ _, fun x hx ↦ ?_⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, x = (stateEquiv n Y).ofLp :=
      ⟨(stateEquiv n).symm (WithLp.toLp 2 x), by simp⟩
    rw [star_trivial, dotProduct_symbol_mulVec_stateEquiv hU hk hζ]
    refine lt_of_lt_of_le ?_ (mul_le_symbol_form hρ hc k Y.2.1)
    have hθ : 0 < ζ (1, U.2.1) := (by positivity : 0 ≤ _ * ‖k‖).trans_lt h
    have hθ' := sub_pos.2 h
    -- The lower bound vanishes only when the pressure variation, the velocity and the entropy do.
    by_contra! hle
    have h₁ : 0 ≤ e.pressureVariation U Y ^ 2 / (U.1 * e.soundSpeed (U.1, U.2.2) ^ 2) := by
      positivity
    have h₂ : 0 ≤ U.1 * ‖Y.2.1‖ ^ 2 := by positivity
    have hsum : e.pressureVariation U Y ^ 2 / (U.1 * e.soundSpeed (U.1, U.2.2) ^ 2) +
        U.1 * ‖Y.2.1‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (add_nonneg h₁ h₂)
      by_contra! hpos
      nlinarith [mul_pos hθ' hpos, mul_nonneg hθ.le (sq_nonneg Y.2.2)]
    rw [hsum, mul_zero, zero_add] at hle
    have hσ : Y.2.2 ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hθ) (sq_nonneg _)
    exact hx (by simp [eq_zero_of_pressureVariation_sq_div_add_eq_zero hU
      (mul_pos hρ (pow_pos hc 2)) (by rw [hsum, hσ, add_zero])])

/-! ### Characteristic speeds -/

/-- The matrix `Σᵢ kᵢ Mⁱ(U)` is `v · k` times the identity, minus a product of two matrices of
size two whose product in the other order is `-[[0, ρ⁻¹ |k|²], [ρ ∂_ρP, 0]]`. -/
private theorem sum_smul_materialCoefficient_eq (k : EuclideanSpace ℝ (Fin n)) :
    ∃ (B : Matrix (Fin (n + 2)) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin (n + 2)) ℝ),
      ∑ i, k i • e.materialCoefficient i U = ⟪k, U.2.1⟫ • 1 - B * C ∧
        C * B = !![0, -(U.1⁻¹ * ‖k‖ ^ 2); -(U.1 * e.densityDerivative (U.1, U.2.2)), 0] := by
  let b : Fin 2 → ℝ × EuclideanSpace ℝ (Fin n) × ℝ := ![(-U.1, 0, 0), (0, -(U.1⁻¹ • k), 0)]
  let c : Fin 2 → ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
    ![(0, k, 0), (e.densityDerivative (U.1, U.2.2), 0, e.entropyDerivative (U.1, U.2.2))]
  let B : Matrix (Fin (n + 2)) (Fin 2) ℝ := .of fun i j ↦ stateEquiv n (b j) i
  let C : Matrix (Fin 2) (Fin (n + 2)) ℝ := .of fun j i ↦ stateEquiv n (c j) i
  have hB (x : Fin 2 → ℝ) : B *ᵥ x = (stateEquiv n (x 0 • b 0 + x 1 • b 1)).ofLp := by
    funext i
    simp [B, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hC (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
      C *ᵥ (stateEquiv n Y).ofLp = ![⟪k, Y.2.1⟫, e.pressureVariation U Y] := by
    funext j
    refine (stateEquiv_dotProduct (c j) Y).trans ?_
    fin_cases j <;> simp [c, pressureVariation_def]
  refine ⟨B, C, matrix_ext_stateEquiv fun Y ↦ ?_, ?_⟩
  · rw [sum_smul_materialCoefficient_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
      ← mulVec_mulVec, hC, hB]
    rw [smul_stateEquiv_ofLp_sub]
    congr 2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [b, mul_comm]
    · simp [b, smul_smul, div_eq_mul_inv]
    · simp [b]
  · ext j l
    refine (stateEquiv_dotProduct (c j) (b l)).trans ?_
    fin_cases j <;> fin_cases l <;>
      simp [b, c, real_inner_smul_right, mul_comm]

/-- **The characteristic speeds of the Euler system.** At an admissible state
`det (σ(U; ζ) - λ A⁰(U)) = det A⁰(U) (ζ (1, v) - λ)ⁿ ((ζ (1, v) - λ)² - c² |ζ'|²)`: the roots are
the material speed `ζ (1, v)`, with multiplicity `n`, and the sound speeds `ζ (1, v) ± c |ζ'|`. -/
theorem det_quasilinearSystem_symbol_sub_smul (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (r : ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ - r • e.symmetrizer U).det =
      (e.symmetrizer U).det * ((ζ (1, U.2.1) - r) ^ n * ((ζ (1, U.2.1) - r) ^ 2 -
        e.soundSpeed (U.1, U.2.2) ^ 2 *
          ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ^ 2)) := by
  obtain ⟨k, hnorm, hk, hζ⟩ := exists_spatial_representative ζ
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  obtain ⟨B, C, hBC, hCB⟩ := sum_smul_materialCoefficient_eq (e := e) (U := U) k
  have hfactor : (e.quasilinearSystem n).symbol (stateEquiv n U) ζ - r • e.symmetrizer U =
      e.symmetrizer U * (Matrix.scalar (Fin (n + 2)) (ζ (1, U.2.1) - r) - B * C) := by
    rw [quasilinearSystem_symbol hU]
    simp only [hk]
    rw [hBC, hζ U.2.1, scalar_apply, ← smul_one_eq_diagonal]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, add_smul, sub_smul]
    abel
  rw [hfactor, det_mul, ← eval_charpoly, charpoly_mul_comm_of_le B C (by simp), hCB,
    charpoly_fin_two, hnorm, e.soundSpeed_sq hU]
  congr 1
  simp only [Fintype.card_fin, add_tsub_cancel_right, trace_fin_two, Fin.isValue, of_apply,
    cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, add_zero, map_zero, zero_mul,
    sub_zero, det_fin_two, mul_zero, mul_neg, neg_mul, neg_neg, zero_sub, map_neg, map_mul, map_pow,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_neg, Polynomial.eval_C]
  field_simp
  ring

/-- **Characteristic covectors.** At an admissible state the symbol of the Euler system at `ζ` is
singular exactly when `ζ` lies on the sound sheet `|ζ (1, v)| = c |ζ'|` or on the material sheet
`ζ (1, v) = 0`. -/
theorem det_quasilinearSystem_symbol_eq_zero_iff (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).det = 0 ↔
      |ζ (1, U.2.1)| =
          e.soundSpeed (U.1, U.2.2) * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ∨
        ζ (1, U.2.1) = 0 := by
  have h := det_quasilinearSystem_symbol_sub_smul hU ζ 0
  rw [zero_smul, sub_zero, sub_zero] at h
  have hc := e.soundSpeed_pos hU
  have hsq : ζ (1, U.2.1) ^ 2 - e.soundSpeed (U.1, U.2.2) ^ 2 *
        ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 0 ↔
      |ζ (1, U.2.1)| =
        e.soundSpeed (U.1, U.2.2) * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := by
    rw [sub_eq_zero, ← mul_pow, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (a := _ * _) (by positivity)]
  rw [h, mul_eq_zero, or_iff_right (posDef_symmetrizer hU).det_pos.ne', mul_eq_zero, hsq, or_comm,
    pow_eq_zero_iff']
  refine or_congr_right' fun hne ↦ ⟨fun h ↦ h.1, fun h₀ ↦ ⟨h₀, ?_⟩⟩
  -- In dimension zero the covector `ζ` with `ζ (1, v) = 0` vanishes, and lies on the sound sheet.
  rintro rfl
  refine hne ?_
  rw [h₀, show ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 0))) = 0 from
    ContinuousLinearMap.ext fun w ↦ by rw [Subsingleton.elim w 0, map_zero, map_zero]]
  simp

/-! ### Dominating cones -/

/-- At an admissible state `U = (ρ, v, s)` of sound speed `c`, in every space dimension, the round
cone of speed `c'` about the velocity `w` dominates the Euler system when `c + |v - w| ≤ c'`. -/
theorem dominates_quasilinearSystem_of_le (hU : (U.1, U.2.2) ∈ e.domain) {c' : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (h : e.soundSpeed (U.1, U.2.2) + ‖U.2.1 - w‖ ≤ c') :
    (e.quasilinearSystem n).Dominates (stateEquiv n U) c' w := by
  have hd : (e.quasilinearSystem n).Dominates (stateEquiv n U) (e.soundSpeed (U.1, U.2.2)) U.2.1 :=
    ((e.quasilinearSystem n).dominates_iff _ _ _).2
      ⟨e.soundSpeed_pos hU, fun ζ hζ ↦ (posSemidef_quasilinearSystem_symbol_iff hU ζ).2 hζ⟩
  exact QuasilinearSystem.Dominates.mono _ hd (by rwa [norm_sub_rev])

/-- **The sound cone is the least dominating cone.** In space dimension `n ≥ 1`, at an admissible
state `U = (ρ, v, s)` of sound speed `c`, the round cone of speed `c'` about the velocity `w`
dominates the Euler system exactly when `c + |v - w| ≤ c'`. -/
theorem dominates_quasilinearSystem_iff [NeZero n] (hU : (U.1, U.2.2) ∈ e.domain) (c' : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (e.quasilinearSystem n).Dominates (stateEquiv n U) c' w ↔
      e.soundSpeed (U.1, U.2.2) + ‖U.2.1 - w‖ ≤ c' := by
  refine ⟨fun hd ↦ ?_, dominates_quasilinearSystem_of_le hU⟩
  obtain ⟨-, h⟩ := ((e.quasilinearSystem n).dominates_iff _ _ _).1 hd
  -- Test on the covector with spatial part a unit vector `k` opposite to `v - w`.
  obtain ⟨k, hk, hkv⟩ : ∃ k : EuclideanSpace ℝ (Fin n), ‖k‖ = 1 ∧
      ⟪k, U.2.1 - w⟫ = -‖U.2.1 - w‖ := by
    by_cases hv : U.2.1 - w = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hv]⟩
    · refine ⟨-(‖U.2.1 - w‖⁻¹ • (U.2.1 - w)), by simp [norm_smul, hv], ?_⟩
      rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
  let ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (c' - ⟪k, w⟫) • fst ℝ ℝ _ + (innerSL ℝ k).comp (snd ℝ ℝ _)
  have hζ : ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ = 1 := by
    rw [show ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) = innerSL ℝ k from
      ContinuousLinearMap.ext fun y ↦ by simp [ζ], innerSL_apply_norm, hk]
  have := (posSemidef_quasilinearSystem_symbol_iff hU ζ).1 (h ζ (by rw [hζ]; simp [ζ]))
  rw [hζ, show ζ (1, U.2.1) = c' + ⟪k, U.2.1 - w⟫ by simp [ζ, inner_sub_right]; ring, hkv] at this
  linarith

variable (e) in
/-- The *acoustical cone map*: the sound speed and the velocity of the state of a vector. -/
noncomputable def acousticalCone (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 2))) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (e.soundSpeed (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2),
    ((stateEquiv n).symm u).2.1)

/-- The acoustical cone of the vector of a state is its sound speed and velocity. -/
@[simp]
theorem acousticalCone_stateEquiv (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.acousticalCone n (stateEquiv n U) = (e.soundSpeed (U.1, U.2.2), U.2.1) := by
  simp [acousticalCone]

/-- The acoustical cone map is continuous on the admissible states. -/
theorem continuousOn_acousticalCone : ContinuousOn (e.acousticalCone n) (e.stateDomain n) := by
  have hc : ContinuousOn (fun u : EuclideanSpace ℝ (Fin (n + 2)) ↦
      e.soundSpeed (((stateEquiv n).symm u).1, ((stateEquiv n).symm u).2.2)) (e.stateDomain n) :=
    e.contDiffOn_soundSpeed.continuousOn.comp (by fun_prop) fun _ h ↦ mem_stateDomain.1 h
  exact hc.prodMk (by fun_prop)

/-- The acoustical cone dominates the Euler system at every admissible state. -/
theorem dominates_acousticalCone {u : EuclideanSpace ℝ (Fin (n + 2))} (hu : u ∈ e.stateDomain n) :
    (e.quasilinearSystem n).Dominates u (e.acousticalCone n u).1 (e.acousticalCone n u).2 := by
  obtain ⟨U, rfl⟩ := (stateEquiv n).surjective u
  rw [acousticalCone_stateEquiv]
  exact dominates_quasilinearSystem_of_le (by simpa using hu) (by simp)

end TauCeti.CompressibleEuler.EquationOfState
