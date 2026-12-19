/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Hölder duality for the Schatten gauges of matrices

For conjugate exponents `1 < p, q` (`p⁻¹ + q⁻¹ = 1`) and `x, u : CStarMatrix n n ℂ`, the trace
pairing satisfies Hölder's inequality `‖tr (u x)‖ ≤ ‖u‖ₚ ‖x‖_q` for the Schatten gauges
`‖x‖ₚ = tr(|x|ᵖ) ^ (1 / p)` (`TauCeti.matrixLpGauge`, with the unnormalized trace), and it is
sharp: every `x` has a dual element `u` with `‖u‖ₚ = ‖x‖_q` and `re tr (u x) = ‖x‖_q ^ 2`. So
`‖x‖_q` is the largest value of `re tr (u x)` over the unit ball of `‖·‖ₚ`. This is the matrix
case of the duality `Lᵖ(M)* = L^q(M)` of noncommutative `Lᵖ` spaces; the endpoint `p = 1`,
`q = ∞` is `TauCeti.norm_trace_mul_le_norm_mul_matrixLpGauge_one`.

## Proof

Hölder's inequality follows from von Neumann's trace inequality
`re tr (u x) ≤ ∑ᵢ σᵢ(u) σᵢ(x)`
(`LinearMap.re_trace_comp_le_sum_singularValues_mul_singularValues`) and the scalar Hölder
inequality for the singular values. For the dual element, write `h = x⋆x` and
`g(t) = t ^ ((q - 2) / 2)` through the functional calculus of `h`, and take `u = g(h) x⋆`. Then
`u x = g(h) h = h ^ (q / 2)` and `u u⋆ = g(h) h g(h) = h ^ (q - 1)`, so
`re tr (u x) = ‖x‖_q ^ q` and `‖u‖ₚ ^ p = tr h ^ ((q - 1) p / 2) = ‖x‖_q ^ q`; a scalar multiple
normalizes it. Since `h` has finitely many eigenvalues, `g` need not be continuous at `0`, where
it may be unbounded when `q < 2`.

## Main statements

* `TauCeti.re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge`,
  `TauCeti.norm_trace_mul_le_matrixLpGauge_mul_matrixLpGauge`: Hölder's inequality.
* `TauCeti.exists_matrixLpGauge_eq_and_re_trace_mul_eq`: the dual element.
* `TauCeti.isGreatest_re_trace_mul_matrixLpGauge`: `‖x‖_q` as a maximum over the unit ball
  of `‖·‖ₚ`.

## References

* R. Bhatia, *Matrix Analysis*, GTM 169, Springer, 1997, Section IV.2 (Hölder's inequality and
  duality for the Schatten norms).
* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open scoped NNReal ComplexOrder Matrix MatrixOrder

namespace TauCeti

variable {n : Type*} [Fintype n]

/-- **Hölder's inequality for the Schatten gauges**, real-part form: for conjugate exponents `p`
and `q`, `re tr (u x) ≤ ‖u‖ₚ ‖x‖_q`. -/
theorem re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge {p q : ℝ≥0} (hpq : p.HolderConjugate q)
    (u x : CStarMatrix n n ℂ) :
    (Matrix.trace (CStarMatrix.ofMatrix.symm (u * x))).re ≤
      matrixLpGauge p u * matrixLpGauge q x := by
  classical
  set A := (CStarMatrix.toEuclideanCLM x).toLinearMap
  set B := (CStarMatrix.toEuclideanCLM u).toLinearMap
  have htr : Matrix.trace (CStarMatrix.ofMatrix.symm (u * x)) =
      LinearMap.trace ℂ _ (B ∘ₗ A) := by
    rw [← CStarMatrix.trace_toEuclideanCLM, map_mul, ContinuousLinearMap.toLinearMap_mul,
      Module.End.mul_eq_comp]
  rw [htr, matrixLpGauge_eq_singularValues_sum hpq.pos,
    matrixLpGauge_eq_singularValues_sum hpq.symm.pos,
    ← B.sum_fin_singularValues (· ^ (p : ℝ)) (Real.zero_rpow (NNReal.coe_pos.mpr hpq.pos).ne'),
    ← A.sum_fin_singularValues (· ^ (q : ℝ)) (Real.zero_rpow (NNReal.coe_pos.mpr hpq.symm.pos).ne')]
  exact (B.re_trace_comp_le_sum_singularValues_mul_singularValues A).trans
    (Real.inner_le_Lp_mul_Lq_of_nonneg _ (NNReal.holderConjugate_coe_iff.mpr hpq)
      (fun _ _ ↦ B.singularValues_nonneg _) fun _ _ ↦ A.singularValues_nonneg _)

/-- **Hölder's inequality for the Schatten gauges**: for conjugate exponents `p` and `q`,
`‖tr (u x)‖ ≤ ‖u‖ₚ ‖x‖_q`. -/
theorem norm_trace_mul_le_matrixLpGauge_mul_matrixLpGauge {p q : ℝ≥0}
    (hpq : p.HolderConjugate q) (u x : CStarMatrix n n ℂ) :
    ‖Matrix.trace (CStarMatrix.ofMatrix.symm (u * x))‖ ≤
      matrixLpGauge p u * matrixLpGauge q x := by
  set z := Matrix.trace (CStarMatrix.ofMatrix.symm (u * x))
  obtain hz | hz := eq_or_ne z 0
  · rw [hz, norm_zero]
    exact mul_nonneg (matrixLpGauge_nonneg p u) (matrixLpGauge_nonneg q x)
  -- Rotate `u` by the unimodular scalar `c = conj z / ‖z‖`, so that `c z = ‖z‖`.
  set c : ℂ := (starRingEnd ℂ) z / ‖z‖
  have hc : ‖c‖ = 1 := by
    simp [c, hz]
  have h := re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge hpq (c • u) x
  rw [smul_mul_assoc, CStarMatrix.ofMatrix_symm_smul, Matrix.trace_smul,
    matrixLpGauge_smul hpq.pos, hc, one_mul] at h
  have hcz : c • z = (‖z‖ : ℂ) := by
    rw [smul_eq_mul, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff (by simpa using hz)]
    ring
  rwa [hcz, Complex.ofReal_re] at h

/-- The unnormalized dual element `g(x⋆x) x⋆` of `x` for the exponent `q`, with
`g(t) = t ^ ((q - 2) / 2)` applied through the functional calculus of Hermitian matrices. -/
private def dualElement [DecidableEq n] (q : ℝ≥0) (x : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (cfc (fun t : ℝ ↦ t ^ (((q : ℝ) - 2) / 2))
    ((CStarMatrix.ofMatrix.symm x)ᴴ * CStarMatrix.ofMatrix.symm x) *
      (CStarMatrix.ofMatrix.symm x)ᴴ)

/-- The spectrum of a matrix is finite, so every function is continuous on it. -/
private theorem continuousOn_spectrum [DecidableEq n] (f : ℝ → ℝ) (A : Matrix n n ℂ) :
    ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- `g(A) A g(A) = (g · id · g)(A)` for a Hermitian matrix `A`. -/
private theorem cfc_mul_self_mul_cfc [DecidableEq n] (g : ℝ → ℝ) {A : Matrix n n ℂ}
    (hA : IsSelfAdjoint A) : cfc g A * A * cfc g A = cfc (fun t ↦ g t * t * g t) A := by
  rw [cfc_mul _ _ _ (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    cfc_mul_id g A (continuousOn_spectrum _ _) hA]

/-- Two functions agree at `x⋆x` when they agree at `0` and on the positive reals, since the
spectrum of `x⋆x` is nonnegative. -/
private theorem cfc_conjTranspose_mul_self_congr [DecidableEq n] (M : Matrix n n ℂ)
    {f g : ℝ → ℝ} (h0 : f 0 = g 0) (hpos : ∀ t, 0 < t → f t = g t) :
    cfc f (Mᴴ * M) = cfc g (Mᴴ * M) :=
  cfc_congr fun t ht ↦ by
    obtain rfl | ht := (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_conjTranspose_mul_self M)) ht).eq_or_lt
    exacts [h0, hpos t ht]

/-- `‖g(x⋆x) x⋆‖ₚ ^ p = ‖x‖_q ^ q`: indeed `u u⋆ = g(x⋆x) x⋆x g(x⋆x) = (x⋆x) ^ (q - 1)`, and
`(q - 1) p = q`. -/
private theorem matrixLpGauge_dualElement_rpow [DecidableEq n] {p q : ℝ≥0}
    (hpq : p.HolderConjugate q) (x : CStarMatrix n n ℂ) :
    matrixLpGauge p (dualElement q x) ^ (p : ℝ) = matrixLpGauge q x ^ (q : ℝ) := by
  have hpq' := (NNReal.holderConjugate_coe_iff.mpr hpq).symm
  set M := CStarMatrix.ofMatrix.symm x
  set g : ℝ → ℝ := fun t ↦ t ^ (((q : ℝ) - 2) / 2)
  have hH : IsSelfAdjoint (Mᴴ * M) := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
  have hG : (cfc g (Mᴴ * M))ᴴ = cfc g (Mᴴ * M) := (cfc_predicate g (Mᴴ * M) : IsSelfAdjoint _)
  have hu : CStarMatrix.ofMatrix.symm (dualElement q x) = cfc g (Mᴴ * M) * Mᴴ :=
    Equiv.symm_apply_apply _ _
  -- `u u⋆ = g(x⋆x) x⋆x g(x⋆x)`.
  have huu : CStarMatrix.ofMatrix.symm (star (star (dualElement q x)) * star (dualElement q x)) =
      cfc (fun t ↦ g t * t * g t) (Mᴴ * M) := by
    rw [star_star, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star, hu,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG,
      ← cfc_mul_self_mul_cfc g hH, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← matrixLpGauge_star, matrixLpGauge_rpow_eq_re_trace_cfc hpq.pos,
    matrixLpGauge_rpow_eq_re_trace_cfc hpq.symm.pos, huu, CStarMatrix.ofMatrix_symm_mul,
    CStarMatrix.ofMatrix_symm_star, ← cfc_comp' _ _ _
      (((Mᴴ * M).finite_real_spectrum.image _).continuousOn _) (continuousOn_spectrum _ _)]
  refine congrArg (fun A : Matrix n n ℂ ↦ A.trace.re)
    (cfc_conjTranspose_mul_self_congr M ?_ fun t ht ↦ ?_)
  · simp [g, Real.zero_rpow (div_pos (NNReal.coe_pos.mpr hpq.pos) two_pos).ne',
      Real.zero_rpow (div_pos (NNReal.coe_pos.mpr hpq.symm.pos) two_pos).ne']
  · simp only [g]
    rw [mul_right_comm, ← Real.rpow_add ht, ← Real.rpow_add_one ht.ne', ← Real.rpow_mul ht.le]
    congr 1
    linear_combination hpq'.sub_one_mul_conj / 2

/-- `re tr (g(x⋆x) x⋆ x) = ‖x‖_q ^ q`, since `g(t) t = t ^ (q / 2)` for `t ≥ 0`. -/
private theorem re_trace_dualElement_mul [DecidableEq n] {q : ℝ≥0} (hq : 0 < q)
    (x : CStarMatrix n n ℂ) :
    (Matrix.trace (CStarMatrix.ofMatrix.symm (dualElement q x * x))).re =
      matrixLpGauge q x ^ (q : ℝ) := by
  set M := CStarMatrix.ofMatrix.symm x
  have hmul : cfc (fun t : ℝ ↦ t ^ (((q : ℝ) - 2) / 2)) (Mᴴ * M) * (Mᴴ * M) =
      cfc (fun t : ℝ ↦ t ^ (((q : ℝ) - 2) / 2) * t) (Mᴴ * M) :=
    (cfc_mul_id _ _ (continuousOn_spectrum _ _)
      (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian).symm
  rw [CStarMatrix.ofMatrix_symm_mul, dualElement, Equiv.symm_apply_apply, Matrix.mul_assoc, hmul,
    matrixLpGauge_rpow_eq_re_trace_cfc hq, CStarMatrix.ofMatrix_symm_mul,
    CStarMatrix.ofMatrix_symm_star]
  refine congrArg (fun A : Matrix n n ℂ ↦ A.trace.re)
    (cfc_conjTranspose_mul_self_congr M ?_ fun t ht ↦ ?_)
  · simp [Real.zero_rpow (by positivity : (q : ℝ) / 2 ≠ 0)]
  · rw [← Real.rpow_add_one ht.ne']
    ring_nf

/-- **The dual element of the Schatten gauges.** For conjugate exponents `p` and `q`, every `x`
has some `u` with `‖u‖ₚ = ‖x‖_q` and `re tr (u x) = ‖x‖_q ^ 2`, so Hölder's inequality
`TauCeti.re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge` is an equality at `u`. -/
theorem exists_matrixLpGauge_eq_and_re_trace_mul_eq {p q : ℝ≥0} (hpq : p.HolderConjugate q)
    (x : CStarMatrix n n ℂ) :
    ∃ u : CStarMatrix n n ℂ, matrixLpGauge p u = matrixLpGauge q x ∧
      (Matrix.trace (CStarMatrix.ofMatrix.symm (u * x))).re = matrixLpGauge q x ^ 2 := by
  classical
  have hpq' := (NNReal.holderConjugate_coe_iff.mpr hpq).symm
  have hp : (0 : ℝ) < p := NNReal.coe_pos.mpr hpq.pos
  obtain hN | hN := (matrixLpGauge_nonneg q x).eq_or_lt
  · exact ⟨0, by simp [← hN, matrixLpGauge_zero hpq.pos], by simp [← hN]⟩
  have hu := matrixLpGauge_dualElement_rpow hpq x
  have hux := re_trace_dualElement_mul hpq.symm.pos x
  set u := dualElement q x
  -- Rescale by `c = ‖x‖_q ^ (2 - q)`, using `‖u‖ₚ = ‖x‖_q ^ (q / p) = ‖x‖_q ^ (q - 1)`.
  have hu' : matrixLpGauge p u = matrixLpGauge q x ^ ((q : ℝ) - 1) := by
    rw [← Real.rpow_rpow_inv (matrixLpGauge_nonneg p u) hp.ne', hu, ← Real.rpow_mul hN.le]
    congr 1
    field_simp
    linear_combination -hpq'.sub_one_mul_conj
  refine ⟨((matrixLpGauge q x ^ (2 - (q : ℝ)) : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [matrixLpGauge_smul hpq.pos, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu',
      ← Real.rpow_add hN]
    norm_num
  · rw [smul_mul_assoc, CStarMatrix.ofMatrix_symm_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, hux, ← Real.rpow_add hN, ← Real.rpow_natCast]
    norm_num

/-- **Duality of the Schatten gauges.** For conjugate exponents `p` and `q`, `‖x‖_q` is the
largest value of `re tr (u x)` over `‖u‖ₚ ≤ 1`. -/
theorem isGreatest_re_trace_mul_matrixLpGauge {p q : ℝ≥0} (hpq : p.HolderConjugate q)
    (x : CStarMatrix n n ℂ) :
    IsGreatest ((fun u ↦ (Matrix.trace (CStarMatrix.ofMatrix.symm (u * x))).re) ''
      {u | matrixLpGauge p u ≤ 1}) (matrixLpGauge q x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, hux⟩ := exists_matrixLpGauge_eq_and_re_trace_mul_eq hpq x
    obtain hN | hN := (matrixLpGauge_nonneg q x).eq_or_lt
    · exact ⟨0, by simp [matrixLpGauge_zero hpq.pos], by simp [← hN]⟩
    refine ⟨((matrixLpGauge q x)⁻¹ : ℂ) • u, ?_, ?_⟩
    · simp [matrixLpGauge_smul hpq.pos, hu, abs_of_pos hN, hN.ne']
    · simp only [smul_mul_assoc, CStarMatrix.ofMatrix_symm_smul, Matrix.trace_smul, smul_eq_mul]
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, hux]
      field_simp
  · rintro _ ⟨u, hu, rfl⟩
    exact (re_trace_mul_le_matrixLpGauge_mul_matrixLpGauge hpq u x).trans
      (mul_le_of_le_one_left (matrixLpGauge_nonneg q x) hu)

end TauCeti
