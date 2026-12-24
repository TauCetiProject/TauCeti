/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Schatten gauges in finite dimension

Between finite-dimensional inner product spaces the approximation numbers of an operator are its
singular values, so the extended Schatten gauge `TauCeti.schattenGauge` of the scale of operator
ideals is the Schatten seminorm `TauCeti.UnitarilyInvariantSeminorm.schatten` of the singular
values (`TauCeti.schattenGauge_eq_ofReal_schatten`), for every exponent `1 ≤ p ≤ ∞`.

This identification makes the gauges computable on operators given in singular coordinates. If
`(vᵢ)` is the right singular basis of `A` and `D` is the diagonal operator with entries `cᵢ` in
it, then `A D` has the singular values `‖cᵢ‖ σᵢ(A)` up to a rearrangement
(`LinearMap.exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis`), so its gauge is
the `ℓᵖ` norm of these numbers
(`TauCeti.schattenGauge_toContinuousLinearMap_comp_toLin_diagonal_rightSingularBasis`). From
von Neumann's trace inequality and Hölder's inequality for finite sums we get Hölder's inequality
`‖tr (Y X)‖ ≤ ‖X‖_p ‖Y‖_q` for Hölder conjugate exponents, including `1` and `∞`
(`TauCeti.norm_trace_comp_le_schattenGauge_mul_schattenGauge`), and it is attained: some `Y` with
`‖Y‖_q ≤ 1` has `tr (Y X) = ‖X‖_p` (`TauCeti.exists_schattenGauge_le_one_and_trace_comp_eq`).
These are the finite-dimensional trace duality of the Schatten classes.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

open Module
open scoped ENNReal InnerProductSpace

namespace TauCeti

section Gauge

variable {𝕜 E F : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **The extended Schatten gauge in finite dimension** is the Schatten seminorm, the `ℓᵖ` norm of
the singular values. -/
theorem schattenGauge_eq_ofReal_schatten [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (X : E →L[𝕜] F) :
    schattenGauge p X =
      ENNReal.ofReal (UnitarilyInvariantSeminorm.schatten 𝕜 E F p (X : E →ₗ[𝕜] F)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have := FiniteDimensional.proper_rclike 𝕜 F
    rw [schattenGauge_top_of_isCompactOperator (isCompactOperator_of_locallyCompactSpace_dom X),
      UnitarilyInvariantSeminorm.schatten_top, UnitarilyInvariantSeminorm.opNorm_apply,
      ← ofReal_norm, ← LinearMap.coe_toContinuousLinearMap_symm, LinearEquiv.apply_symm_apply]
  have hp0 : p.toReal ≠ 0 := (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp).ne'
  have hzero (n : ℕ) (hn : n ∉ (X : E →ₗ[𝕜] F).singularValues.support) :
      (X.singularValue n : ℝ) ^ p.toReal = 0 := by
    rw [X.singularValue_eq_linearMap_singularValues, Finsupp.notMem_support_iff.1 hn,
      Real.zero_rpow hp0]
  rw [schattenGauge_eq_ofReal_tsum p hp (summable_of_ne_finset_zero hzero),
    UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp, tsum_eq_sum hzero, Finsupp.sum]
  simp only [X.singularValue_eq_linearMap_singularValues]

/-- In finite dimension the extended Schatten gauge is the `ℓᵖ` norm of the singular values,
indexed by the source dimension. -/
theorem toReal_schattenGauge_eq_norm_toLp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (X : E →L[𝕜] F) :
    (schattenGauge p X).toReal =
      ‖WithLp.toLp p fun i : Fin (finrank 𝕜 E) ↦ (X : E →ₗ[𝕜] F).singularValues i‖ := by
  rw [schattenGauge_eq_ofReal_schatten, UnitarilyInvariantSeminorm.schatten_apply,
    ENNReal.toReal_ofReal (norm_nonneg _)]

end Gauge

/-! ### Diagonal operators in the right singular basis -/

section RightSingularDiagonal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The right singular vector `vᵢ` of `A` is a Gram eigenvector of `A D`, for the diagonal
operator `D` with entries `c` in the right singular basis, with eigenvalue `(‖cᵢ‖ σᵢ)²`. -/
private theorem adjoint_comp_self_comp_toLin_diagonal_rightSingularBasis (A : E →ₗ[𝕜] F)
    (c : Fin (finrank 𝕜 E) → 𝕜) (i : Fin (finrank 𝕜 E)) :
    (LinearMap.adjoint (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis
        A.rightSingularBasis.toBasis (Matrix.diagonal c)) ∘ₗ
      (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
        (Matrix.diagonal c))) (A.rightSingularBasis i) =
      (((‖c i‖ * A.singularValues i) ^ 2 : ℝ) : 𝕜) • A.rightSingularBasis i := by
  set v := A.rightSingularBasis
  have hD : LinearMap.adjoint (Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal c)) =
      Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal (star c)) := by
    rw [← Matrix.toLin_conjTranspose, Matrix.diagonal_conjTranspose]
  have hA : LinearMap.adjoint A (A (v i)) = ((A.singularValues i ^ 2 : ℝ) : 𝕜) • v i :=
    A.adjoint_comp_self_rightSingularBasis i
  simp only [LinearMap.adjoint_comp, hD, LinearMap.comp_apply, Matrix.toLin_diagonal_apply_self,
    map_smul, hA, smul_smul]
  congr 1
  simp only [Pi.star_apply, RCLike.star_def, mul_pow, RCLike.ofReal_mul, RCLike.ofReal_pow]
  rw [← RCLike.mul_conj]
  ring

/-- **Singular values of a diagonal modification.** Let `(vᵢ)` be the right singular basis of `A`
and `D` the diagonal operator with entries `cᵢ` in it. Then the singular values of `A D` are the
numbers `‖cᵢ‖ σᵢ(A)`, listed in nonincreasing order by a permutation `π`. -/
theorem _root_.LinearMap.exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis
    (A : E →ₗ[𝕜] F) (c : Fin (finrank 𝕜 E) → 𝕜) :
    ∃ π : Fin (finrank 𝕜 E) ≃ Fin (finrank 𝕜 E), ∀ k : Fin (finrank 𝕜 E),
      (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
        (Matrix.diagonal c)).singularValues k = ‖c (π k)‖ * A.singularValues (π k) := by
  set y : Fin (finrank 𝕜 E) → ℝ := fun i ↦ ‖c i‖ * A.singularValues i
  set π := Tuple.sortDesc y
  refine ⟨π, fun k ↦ ?_⟩
  have hy (i : Fin (finrank 𝕜 E)) : 0 ≤ y i :=
    mul_nonneg (norm_nonneg _) (A.singularValues_nonneg _)
  have h := (A ∘ₗ Matrix.toLin A.rightSingularBasis.toBasis A.rightSingularBasis.toBasis
    (Matrix.diagonal c)).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (A.rightSingularBasis.reindex π.symm) (μ := fun k ↦ y (π k) ^ 2)
    (fun i j hij ↦ pow_le_pow_left₀ (hy _) (Tuple.antitone_sortDesc y hij) 2)
    (fun k ↦ by
      simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm] using
        adjoint_comp_self_comp_toLin_diagonal_rightSingularBasis A c (π k)) k
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (hy _)).mp h

variable [CompleteSpace E] [CompleteSpace F] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The Schatten gauge of a diagonal modification.** Let `(vᵢ)` be the right singular basis of
`X` and `D` the diagonal operator with entries `cᵢ` in it. Then `‖X D‖_p` is the `ℓᵖ` norm of the
numbers `‖cᵢ‖ σᵢ(X)`. -/
theorem schattenGauge_toContinuousLinearMap_comp_toLin_diagonal_rightSingularBasis
    (X : E →L[𝕜] F) (c : Fin (finrank 𝕜 E) → 𝕜) :
    schattenGauge p (LinearMap.toContinuousLinearMap ((X : E →ₗ[𝕜] F) ∘ₗ
      Matrix.toLin (X : E →ₗ[𝕜] F).rightSingularBasis.toBasis
        (X : E →ₗ[𝕜] F).rightSingularBasis.toBasis (Matrix.diagonal c))) =
      ENNReal.ofReal ‖WithLp.toLp p fun i ↦ ‖c i‖ * (X : E →ₗ[𝕜] F).singularValues i‖ := by
  obtain ⟨π, hπ⟩ :=
    (X : E →ₗ[𝕜] F).exists_equiv_singularValues_comp_toLin_diagonal_rightSingularBasis c
  rw [schattenGauge_eq_ofReal_schatten, UnitarilyInvariantSeminorm.schatten_apply,
    LinearMap.coe_toContinuousLinearMap]
  congr 1
  simp_rw [hπ]
  exact PiLp.norm_toLp_comp_equiv π (fun i ↦ ‖c i‖ * (X : E →ₗ[𝕜] F).singularValues i)

end RightSingularDiagonal

/-! ### Trace duality -/

section TraceDuality

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Hölder's inequality for the trace** in finite dimension: for Hölder conjugate exponents
`p` and `q`, including `1` and `∞`, `‖tr (Y X)‖ ≤ ‖X‖_p ‖Y‖_q`. -/
theorem norm_trace_comp_le_schattenGauge_mul_schattenGauge (hpq : p.HolderConjugate q)
    (X : E →L[𝕜] F) (Y : F →L[𝕜] E) :
    ‖LinearMap.trace 𝕜 E ((Y : F →ₗ[𝕜] E) ∘ₗ (X : E →ₗ[𝕜] F))‖ ≤
      (schattenGauge p X).toReal * (schattenGauge q Y).toReal := by
  set t := LinearMap.trace 𝕜 E ((Y : F →ₗ[𝕜] E) ∘ₗ (X : E →ₗ[𝕜] F))
  -- Rotate `Y` by a unimodular scalar `ζ` with `ζ t = ‖t‖`.
  obtain ⟨ζ, hζ, hζt⟩ : ∃ ζ : 𝕜, ‖ζ‖ = 1 ∧ ζ * t = ‖t‖ := by
    rcases eq_or_ne t 0 with ht | ht
    · exact ⟨1, norm_one, by simp [ht]⟩
    · refine ⟨(starRingEnd 𝕜 t) / ‖t‖, by simp [ht], ?_⟩
      rw [div_mul_eq_mul_div, RCLike.conj_mul, ← RCLike.ofReal_pow, sq, RCLike.ofReal_mul,
        mul_div_assoc, div_self (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ht)), mul_one]
  have hvN := (ζ • (Y : F →ₗ[𝕜] E)).re_trace_comp_le_sum_singularValues_mul_singularValues
    (X : E →ₗ[𝕜] F)
  rw [LinearMap.smul_comp, map_smul, smul_eq_mul, hζt, RCLike.ofReal_re,
    LinearMap.singularValues_smul, hζ, one_smul,
    ← LinearMap.singularValues_adjoint (Y : F →ₗ[𝕜] E)] at hvN
  have : p.HolderConjugate q := hpq
  have hH := PiLp.norm_sum_mul_le (p := p) (q := q) (𝕜 := ℝ)
    (WithLp.toLp p fun i : Fin (finrank 𝕜 E) ↦ (X : E →ₗ[𝕜] F).singularValues i)
    (WithLp.toLp q fun i : Fin (finrank 𝕜 E) ↦
      (LinearMap.adjoint (Y : F →ₗ[𝕜] E)).singularValues i)
  rw [toReal_schattenGauge_eq_norm_toLp, ← schattenGauge_adjoint, toReal_schattenGauge_eq_norm_toLp,
    ← ContinuousLinearMap.adjoint_toLinearMap]
  refine hvN.trans ((le_abs_self _).trans ?_)
  simp only [Real.norm_eq_abs] at hH
  simpa only [mul_comm ((LinearMap.adjoint (Y : F →ₗ[𝕜] E)).singularValues _)] using hH

/-- **The Schatten gauge of a diagonal modification of the adjoint.** Let `(vᵢ)` be the right
singular basis of `X` and `D` the diagonal operator with entries `dᵢ` in it. Then `‖D X†‖_p` is the
`ℓᵖ` norm of the numbers `‖dᵢ‖ σᵢ(X)`. -/
theorem schattenGauge_toContinuousLinearMap_toLin_diagonal_comp_adjoint (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : E →L[𝕜] F) (d : Fin (finrank 𝕜 E) → 𝕜) :
    schattenGauge p (LinearMap.toContinuousLinearMap
      (Matrix.toLin (X : E →ₗ[𝕜] F).rightSingularBasis.toBasis
        (X : E →ₗ[𝕜] F).rightSingularBasis.toBasis (Matrix.diagonal d)) ∘L
          ContinuousLinearMap.adjoint X) =
      ENNReal.ofReal ‖WithLp.toLp p fun i ↦ ‖d i‖ * (X : E →ₗ[𝕜] F).singularValues i‖ := by
  set v := (X : E →ₗ[𝕜] F).rightSingularBasis
  -- `(D X†)† = X D†`, and `D†` is diagonal with entries `conj dᵢ`
  have hadj : ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap
      (Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal d)) ∘L ContinuousLinearMap.adjoint X) =
      LinearMap.toContinuousLinearMap ((X : E →ₗ[𝕜] F) ∘ₗ
        Matrix.toLin v.toBasis v.toBasis (Matrix.diagonal (star d))) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toLin_conjTranspose,
      Matrix.diagonal_conjTranspose]
    rfl
  rw [← schattenGauge_adjoint, hadj,
    schattenGauge_toContinuousLinearMap_comp_toLin_diagonal_rightSingularBasis]
  simp only [Pi.star_apply, norm_star]

/-- The trace of `D X† X`, for the diagonal operator `D` with entries `dᵢ` in the right singular
basis of `X`, is `∑ᵢ dᵢ σᵢ(X)²`. -/
private theorem trace_toLin_diagonal_comp_adjoint_comp (X : E →L[𝕜] F)
    (d : Fin (finrank 𝕜 E) → 𝕜) :
    LinearMap.trace 𝕜 E (((LinearMap.toContinuousLinearMap
      (Matrix.toLin (X : E →ₗ[𝕜] F).rightSingularBasis.toBasis
        (X : E →ₗ[𝕜] F).rightSingularBasis.toBasis (Matrix.diagonal d)) ∘L
          ContinuousLinearMap.adjoint X : F →L[𝕜] E) : F →ₗ[𝕜] E) ∘ₗ (X : E →ₗ[𝕜] F)) =
      ∑ i, d i * (((X : E →ₗ[𝕜] F).singularValues i ^ 2 : ℝ) : 𝕜) := by
  set v := (X : E →ₗ[𝕜] F).rightSingularBasis
  rw [LinearMap.trace_eq_sum_inner _ v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- `X† X vᵢ = σᵢ² vᵢ`, read through the coercion of `X†` to a linear map
  have hA : ContinuousLinearMap.adjoint X (X (v i)) =
      (((X : E →ₗ[𝕜] F).singularValues i ^ 2 : ℝ) : 𝕜) • v i := by
    rw [← ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_toLinearMap]
    exact (X : E →ₗ[𝕜] F).adjoint_comp_self_rightSingularBasis i
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, hA, map_smul, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin_diagonal_apply_self, smul_smul, inner_smul_right, v.inner_eq_one, mul_one,
    mul_comm]

/-- **Hölder's inequality for the trace is attained**: for Hölder conjugate exponents `p` and
`q`, including `1` and `∞`, every `X` has some `Y` with `‖Y‖_q ≤ 1` and `tr (Y X) = ‖X‖_p`. -/
theorem exists_schattenGauge_le_one_and_trace_comp_eq (hpq : p.HolderConjugate q)
    (X : E →L[𝕜] F) :
    ∃ Y : F →L[𝕜] E, schattenGauge q Y ≤ 1 ∧
      LinearMap.trace 𝕜 E ((Y : F →ₗ[𝕜] E) ∘ₗ (X : E →ₗ[𝕜] F)) = (schattenGauge p X).toReal := by
  have : p.HolderConjugate q := hpq
  set σ : Fin (finrank 𝕜 E) → ℝ := fun i ↦ (X : E →ₗ[𝕜] F).singularValues i
  -- a norming vector `y` for the singular values in `ℓ^q`; take `D` diagonal with entries `yᵢ / σᵢ`
  obtain ⟨y, hy, hxy⟩ := PiLp.exists_sum_mul_eq_norm (q := q)
    (WithLp.toLp p fun i ↦ (σ i : 𝕜))
  set d : Fin (finrank 𝕜 E) → 𝕜 := fun i ↦ y i * ((σ i : ℝ) : 𝕜)⁻¹
  refine ⟨_, ?_, trace_toLin_diagonal_comp_adjoint_comp X d |>.trans ?_⟩
  · rw [schattenGauge_toContinuousLinearMap_toLin_diagonal_comp_adjoint, ENNReal.ofReal_le_one]
    refine (PiLp.norm_mono fun i ↦ ?_).trans hy
    rcases eq_or_ne (σ i) 0 with hσ | hσ
    · simp [σ] at hσ ⊢
      simp [hσ]
    · simp only [d, norm_mul, norm_inv, RCLike.norm_ofReal, norm_norm]
      rw [abs_of_nonneg (LinearMap.singularValues_nonneg _ _), mul_assoc,
        inv_mul_cancel₀ (by simpa [σ] using hσ), mul_one]
  · have hn : ‖WithLp.toLp p fun i ↦ (σ i : 𝕜)‖ = ‖WithLp.toLp p σ‖ :=
      PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
    rw [toReal_schattenGauge_eq_norm_toLp, ← hn, ← hxy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d]
    rcases eq_or_ne (σ i) 0 with hσ | hσ
    · simp [hσ]
    · have : ((σ i : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hσ
      field_simp
      push_cast
      ring

end TraceDuality

end TauCeti
