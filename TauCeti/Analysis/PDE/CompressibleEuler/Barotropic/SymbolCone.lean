/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Symmetrizer
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.PDE.SymmetricHyperbolic.RoundCone

/-!
# The characteristic speeds and sound cones of the barotropic Euler system

Let `σ(U; ζ)` be the symbol of the symmetric hyperbolic barotropic Euler system at an admissible
state `U = (ρ, v)` and a spacetime covector `ζ = (ζ₀, ζ')`, and `c` the sound speed of `U`. In space
dimension `n ≥ 1`

    det (σ(U; ζ) - λ A⁰(U)) = (c² / ρ²) (ζ (1, v) - λ)ⁿ⁻¹ ((ζ (1, v) - λ)² - c² |ζ'|²),

so the characteristic speeds are `ζ (1, v)` with multiplicity `n - 1` and `ζ (1, v) ± c |ζ'|`. The
full system has the material root `ζ (1, v)` with multiplicity `n`. In dimension one the barotropic
system therefore has no material root, and its symbol is singular only on the sound sheet
`|ζ (1, v)| = c |ζ'|`; in dimension at least two it is also singular where `ζ (1, v) = 0`.

The symbol is positive semidefinite exactly when `ζ (1, v) ≥ c |ζ'|`, and positive definite exactly
when this inequality is strict. In dimension `n ≥ 1` a round cone of speed `c'` about the velocity
`w` dominates the system at `U` exactly when `c' ≥ c + |v - w|`, so the sound cone `(c, v)` is the
least dominating cone.

## Main declarations

* `TauCeti.CompressibleEuler.BarotropicEquationOfState.det_quasilinearSystem_symbol_sub_smul`: the
  characteristic polynomial of the symbol relative to `A⁰`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.det_quasilinearSystem_symbol_eq_zero_iff`:
  the characteristic covectors.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.posSemidef_quasilinearSystem_symbol_iff` and
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.posDef_quasilinearSystem_symbol_iff`: the
  covectors with positive semidefinite and positive definite symbol.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.dominates_quasilinearSystem_iff`: the
  dominating round cones.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.acousticalConeMap`: the acoustical cone map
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

namespace TauCeti.CompressibleEuler.BarotropicEquationOfState

variable {n : ℕ} {e : BarotropicEquationOfState} {U : ℝ × EuclideanSpace ℝ (Fin n)}

/-! ### Positivity of the symbol -/

/-- The quadratic form of the symbol of the barotropic system at the variation `(r, y)`, for the
spatial covector `k`: with `z = c r / ρ` it is `ζ (1, v) (z² + |y|²) + 2 c z ⟪k, y⟫`. -/
private theorem dotProduct_symbol_mulVec_barotropicStateEquiv (hU : U.1 ∈ e.domain)
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {k : EuclideanSpace ℝ (Fin n)}
    (hk : ∀ i, ζ (0, EuclideanSpace.single i 1) = k i)
    (hζ : ∀ w, ζ (1, w) = ζ (1, 0) + ⟪k, w⟫) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    (barotropicStateEquiv n Y).ofLp ⬝ᵥ
        (e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ *ᵥ
          (barotropicStateEquiv n Y).ofLp =
      ζ (1, U.2) * ((e.soundSpeed U.1 * Y.1 / U.1) ^ 2 + ‖Y.2‖ ^ 2) +
        2 * e.soundSpeed U.1 * (e.soundSpeed U.1 * Y.1 / U.1) * ⟪k, Y.2⟫ := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).ne'
  rw [quasilinearSystem_symbol hU, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec]
  simp only [hk]
  rw [sum_smul_materialCoefficient_mulVec]
  simp only [← WithLp.ofLp_smul, ← WithLp.ofLp_add, ← map_smul, ← map_add]
  rw [dotProduct_symmetrizer_mulVec, hζ U.2]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul, real_inner_comm Y.2 k]
  field_simp
  ring

/-- The lower bound for the quadratic form of the symbol: by the inequality between arithmetic and
geometric means the mixed term is at most `c |k| (z² + |y|²)`. -/
private theorem mul_le_symbol_form {c : ℝ} (hc : 0 ≤ c) (θ z : ℝ)
    (k y : EuclideanSpace ℝ (Fin n)) :
    (θ - c * ‖k‖) * (z ^ 2 + ‖y‖ ^ 2) ≤ θ * (z ^ 2 + ‖y‖ ^ 2) + 2 * c * z * ⟪k, y⟫ := by
  have h₁ : |z * ⟪k, y⟫| ≤ |z| * (‖k‖ * ‖y‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k y) (abs_nonneg z)
  have h₂ : 2 * (|z| * ‖y‖) ≤ z ^ 2 + ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (|z| - ‖y‖), sq_abs z]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc (norm_nonneg k))
  have h₄ := mul_le_mul_of_nonneg_left ((neg_abs_le _).trans' (neg_le_neg h₁)) hc
  linarith

/-- For every covector there is a nonzero variation on which the quadratic form of the symbol is a
positive multiple of `ζ (1, v) - c |ζ'|`. -/
private theorem exists_symbol_form_eq (hU : U.1 ∈ e.domain) (θ : ℝ)
    (k : EuclideanSpace ℝ (Fin n)) :
    ∃ Y : ℝ × EuclideanSpace ℝ (Fin n), Y ≠ 0 ∧ ∃ a > 0,
      θ * ((e.soundSpeed U.1 * Y.1 / U.1) ^ 2 + ‖Y.2‖ ^ 2) +
          2 * e.soundSpeed U.1 * (e.soundSpeed U.1 * Y.1 / U.1) * ⟪k, Y.2⟫ =
        a * (θ - e.soundSpeed U.1 * ‖k‖) := by
  have hρ : 0 < U.1 := e.domain_subset hU
  have hc := e.soundSpeed_pos hU
  by_cases hk : k = 0
  · -- A variation of the density alone.
    refine ⟨(U.1 / e.soundSpeed U.1, 0), fun h ↦ (div_pos hρ hc).ne' (congrArg Prod.fst h), 1,
      one_pos, ?_⟩
    simp only [hk, norm_zero, inner_zero_left]
    field_simp
    ring
  · -- The sound wave travelling in the direction `-k`.
    have : 0 < ‖k‖ := norm_pos_iff.2 hk
    refine ⟨(U.1 * ‖k‖ / e.soundSpeed U.1, -k), fun h ↦ hk (by simpa using congrArg Prod.snd h),
      2 * ‖k‖ ^ 2, by positivity, ?_⟩
    simp only [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- **The covectors with positive semidefinite symbol.** At an admissible state the symbol of the
barotropic Euler system at `ζ` is positive semidefinite exactly when `c |ζ'| ≤ ζ (1, v)`. -/
theorem posSemidef_quasilinearSystem_symbol_iff (hU : U.1 ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ).PosSemidef ↔
      e.soundSpeed U.1 * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ζ (1, U.2) := by
  obtain ⟨k, hnorm, hk, hζ⟩ := exists_spatial_representative ζ
  rw [hnorm, posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨Y, -, a, ha, hY⟩ := exists_symbol_form_eq hU (ζ (1, U.2)) k
    have h₀ := h (barotropicStateEquiv n Y).ofLp
    rw [star_trivial, dotProduct_symbol_mulVec_barotropicStateEquiv hU hk hζ, hY] at h₀
    linarith [nonneg_of_mul_nonneg_right h₀ ha]
  · refine fun h ↦ ⟨QuasilinearSystem.isHermitian_symbol _ _ _, fun x ↦ ?_⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, x = (barotropicStateEquiv n Y).ofLp :=
      ⟨(barotropicStateEquiv n).symm (WithLp.toLp 2 x), by simp⟩
    rw [star_trivial, dotProduct_symbol_mulVec_barotropicStateEquiv hU hk hζ]
    exact (mul_nonneg (sub_nonneg.2 h) (by positivity)).trans
      (mul_le_symbol_form (e.soundSpeed_pos hU).le _ _ k Y.2)

/-- **The covectors with positive definite symbol.** At an admissible state the symbol of the
barotropic Euler system at `ζ` is positive definite exactly when `c |ζ'| < ζ (1, v)`. -/
theorem posDef_quasilinearSystem_symbol_iff (hU : U.1 ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ).PosDef ↔
      e.soundSpeed U.1 * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ < ζ (1, U.2) := by
  obtain ⟨k, hnorm, hk, hζ⟩ := exists_spatial_representative ζ
  have hρ : 0 < U.1 := e.domain_subset hU
  have hc := e.soundSpeed_pos hU
  rw [hnorm, posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨Y, hY₀, a, ha, hY⟩ := exists_symbol_form_eq hU (ζ (1, U.2)) k
    have h₀ := h (x := (barotropicStateEquiv n Y).ofLp) (by simpa using hY₀)
    rw [star_trivial, dotProduct_symbol_mulVec_barotropicStateEquiv hU hk hζ, hY] at h₀
    linarith [pos_of_mul_pos_right h₀ ha.le]
  · refine fun h ↦ ⟨QuasilinearSystem.isHermitian_symbol _ _ _, fun x hx ↦ ?_⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, x = (barotropicStateEquiv n Y).ofLp :=
      ⟨(barotropicStateEquiv n).symm (WithLp.toLp 2 x), by simp⟩
    rw [star_trivial, dotProduct_symbol_mulVec_barotropicStateEquiv hU hk hζ]
    refine (mul_pos (sub_pos.2 h) ?_).trans_le (mul_le_symbol_form hc.le _ _ k Y.2)
    have hY : Y ≠ 0 := by
      rintro rfl
      simp at hx
    by_cases hr : Y.1 = 0
    · have hy : Y.2 ≠ 0 := fun hy ↦ hY (Prod.ext hr hy)
      positivity
    · positivity

/-! ### Characteristic speeds -/

/-- The matrix `Σᵢ kᵢ Mⁱ(U)` is `v · k` times the identity, minus a product of two matrices of
size two whose product in the other order is `-[[0, (c² / ρ) |k|²], [ρ, 0]]`. -/
private theorem sum_smul_materialCoefficient_eq (k : EuclideanSpace ℝ (Fin n)) :
    ∃ (B : Matrix (Fin (n + 1)) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin (n + 1)) ℝ),
      ∑ i, k i • e.materialCoefficient i U = ⟪k, U.2⟫ • 1 - B * C ∧
        C * B = !![0, -(e.soundSpeed U.1 ^ 2 / U.1 * ‖k‖ ^ 2); -U.1, 0] := by
  let b : Fin 2 → ℝ × EuclideanSpace ℝ (Fin n) :=
    ![(-U.1, 0), (0, -((e.soundSpeed U.1 ^ 2 / U.1) • k))]
  let c : Fin 2 → ℝ × EuclideanSpace ℝ (Fin n) := ![(0, k), (1, 0)]
  let B : Matrix (Fin (n + 1)) (Fin 2) ℝ := .of fun i j ↦ barotropicStateEquiv n (b j) i
  let C : Matrix (Fin 2) (Fin (n + 1)) ℝ := .of fun j i ↦ barotropicStateEquiv n (c j) i
  have hB (x : Fin 2 → ℝ) :
      B *ᵥ x = (barotropicStateEquiv n (x 0 • b 0 + x 1 • b 1)).ofLp := by
    funext i
    simp [B, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hC (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
      C *ᵥ (barotropicStateEquiv n Y).ofLp = ![⟪k, Y.2⟫, Y.1] := by
    funext j
    refine (barotropicStateEquiv_dotProduct (c j) Y).trans ?_
    fin_cases j <;> simp [c]
  refine ⟨B, C, matrix_ext_barotropicStateEquiv fun Y ↦ ?_, ?_⟩
  · rw [sum_smul_materialCoefficient_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
      ← mulVec_mulVec, hC, hB]
    simp only [← WithLp.ofLp_smul, ← WithLp.ofLp_sub, ← map_smul, ← map_sub]
    congr 2
    refine Prod.ext ?_ ?_
    · simp [b, mul_comm]
    · simp [b, smul_smul, mul_div_assoc, mul_comm]
  · ext j l
    refine (barotropicStateEquiv_dotProduct (c j) (b l)).trans ?_
    fin_cases j <;> fin_cases l <;> simp [b, c, real_inner_smul_right]

/-- **The characteristic speeds of the barotropic Euler system.** In space dimension `n ≥ 1`, at an
admissible state,
`det (σ(U; ζ) - λ A⁰(U)) = (c² / ρ²) (ζ (1, v) - λ)ⁿ⁻¹ ((ζ (1, v) - λ)² - c² |ζ'|²)`: the roots are
the material speed `ζ (1, v)`, with multiplicity `n - 1`, and the sound speeds
`ζ (1, v) ± c |ζ'|`. -/
theorem det_quasilinearSystem_symbol_sub_smul [NeZero n] (hU : U.1 ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (r : ℝ) :
    ((e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ - r • e.symmetrizer U).det =
      e.soundSpeed U.1 ^ 2 / U.1 ^ 2 * ((ζ (1, U.2) - r) ^ (n - 1) * ((ζ (1, U.2) - r) ^ 2 -
        e.soundSpeed U.1 ^ 2 * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ^ 2)) := by
  obtain ⟨k, hnorm, hk, hζ⟩ := exists_spatial_representative ζ
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).ne'
  have hn : 0 < n := NeZero.pos n
  obtain ⟨B, C, hBC, hCB⟩ := sum_smul_materialCoefficient_eq (e := e) (U := U) k
  have hfactor :
      (e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ - r • e.symmetrizer U =
        e.symmetrizer U * (Matrix.scalar (Fin (n + 1)) (ζ (1, U.2) - r) - B * C) := by
    rw [quasilinearSystem_symbol hU]
    simp only [hk]
    rw [hBC, hζ U.2, scalar_apply, ← smul_one_eq_diagonal]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, add_smul, sub_smul]
    abel
  rw [hfactor, det_mul, det_symmetrizer, ← eval_charpoly,
    charpoly_mul_comm_of_le B C (by simp only [Fintype.card_fin]; omega), hCB, charpoly_fin_two,
    hnorm]
  congr 1
  simp only [trace_fin_two_of, det_fin_two_of, Fintype.card_fin, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, show n + 1 - 2 = n - 1 by omega]
  field_simp
  ring

/-- **Characteristic covectors.** At an admissible state the symbol of the barotropic Euler system
at `ζ` is singular exactly when `ζ` lies on the sound sheet `|ζ (1, v)| = c |ζ'|` or, in space
dimension at least two, on the material sheet `ζ (1, v) = 0`. -/
theorem det_quasilinearSystem_symbol_eq_zero_iff (hU : U.1 ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (barotropicStateEquiv n U) ζ).det = 0 ↔
      |ζ (1, U.2)| = e.soundSpeed U.1 * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ∨
        2 ≤ n ∧ ζ (1, U.2) = 0 := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).ne'
  have hc := e.soundSpeed_pos hU
  have hA : e.soundSpeed U.1 ^ 2 / U.1 ^ 2 ≠ 0 := by positivity
  rcases eq_or_ne n 0 with rfl | hn
  · -- In dimension zero the symbol is `ζ (1, 0) A⁰`, and `ζ' = 0`.
    have hζ : ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 0))) = 0 :=
      ContinuousLinearMap.ext fun w ↦ by rw [Subsingleton.elim w 0, map_zero, map_zero]
    rw [quasilinearSystem_symbol hU, det_mul, det_symmetrizer, mul_eq_zero, or_iff_right hA, hζ,
      Subsingleton.elim U.2 0]
    simp
  have : NeZero n := ⟨hn⟩
  have h := det_quasilinearSystem_symbol_sub_smul hU ζ 0
  rw [zero_smul, sub_zero, sub_zero] at h
  have hsq : ζ (1, U.2) ^ 2 -
        e.soundSpeed U.1 ^ 2 * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ^ 2 = 0 ↔
      |ζ (1, U.2)| = e.soundSpeed U.1 * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := by
    rw [sub_eq_zero, ← mul_pow, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (a := _ * _) (by positivity)]
  rw [h, mul_eq_zero, or_iff_right hA, mul_eq_zero, hsq, or_comm, pow_eq_zero_iff']
  exact or_congr_right (by rw [and_comm]; exact and_congr_left fun _ ↦ by omega)

/-! ### Dominating cones -/

/-- At an admissible state `U = (ρ, v)` of sound speed `c`, in every space dimension, the round
cone of speed `c'` about the velocity `w` dominates the barotropic Euler system when
`c + |v - w| ≤ c'`. -/
theorem dominates_quasilinearSystem_of_le (hU : U.1 ∈ e.domain) {c' : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (h : e.soundSpeed U.1 + ‖U.2 - w‖ ≤ c') :
    (e.quasilinearSystem n).Dominates (barotropicStateEquiv n U) c' w :=
  QuasilinearSystem.Dominates.mono _ ((QuasilinearSystem.dominates_iff _ _ _ _).2
    ⟨e.soundSpeed_pos hU, fun ζ ↦ (posSemidef_quasilinearSystem_symbol_iff hU ζ).2⟩)
    (by rwa [norm_sub_rev])

/-- **The sound cone is the least dominating cone.** In space dimension `n ≥ 1`, at an admissible
state `U = (ρ, v)` of sound speed `c`, the round cone of speed `c'` about the velocity `w`
dominates the barotropic Euler system exactly when `c + |v - w| ≤ c'`. -/
theorem dominates_quasilinearSystem_iff [NeZero n] (hU : U.1 ∈ e.domain) (c' : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (e.quasilinearSystem n).Dominates (barotropicStateEquiv n U) c' w ↔
      e.soundSpeed U.1 + ‖U.2 - w‖ ≤ c' :=
  (e.quasilinearSystem n).dominates_iff_of_posSemidef_symbol_iff (e.soundSpeed_pos hU)
    (posSemidef_quasilinearSystem_symbol_iff hU) c' w

variable (e) in
/-- The *acoustical cone map*: the sound speed and the velocity of the barotropic state of a
vector. -/
noncomputable def acousticalConeMap (n : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (e.soundSpeed (u 0), ((barotropicStateEquiv n).symm u).2)

/-- The acoustical cone map sends the vector of a barotropic state to its sound speed and
velocity. -/
@[simp]
theorem acousticalConeMap_barotropicStateEquiv (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.acousticalConeMap n (barotropicStateEquiv n U) = (e.soundSpeed U.1, U.2) := by
  simp [acousticalConeMap]

/-- The acoustical cone map is continuous on the admissible states. -/
theorem continuousOn_acousticalConeMap :
    ContinuousOn (e.acousticalConeMap n) (e.stateDomain n) := by
  have hc : ContinuousOn (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ e.soundSpeed (u 0))
      (e.stateDomain n) :=
    e.contDiffOn_soundSpeed.continuousOn.comp (by fun_prop) fun _ h ↦ mem_stateDomain.1 h
  exact hc.prodMk (by fun_prop)

/-- The acoustical cone dominates the barotropic Euler system at every admissible state. -/
theorem dominates_acousticalConeMap {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ e.stateDomain n) :
    (e.quasilinearSystem n).Dominates u (e.acousticalConeMap n u).1
      (e.acousticalConeMap n u).2 := by
  obtain ⟨U, rfl⟩ := (barotropicStateEquiv n).surjective u
  rw [acousticalConeMap_barotropicStateEquiv]
  exact dominates_quasilinearSystem_of_le (by simpa using hu) (by simp)

end TauCeti.CompressibleEuler.BarotropicEquationOfState
