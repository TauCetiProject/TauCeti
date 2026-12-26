/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Multiplication by the modular invariant on weak forms

Multiplication by `j` preserves vector-valued weak forms. On an analytic gauged component,
multiplication by `jᴺ` shifts the Laurent expansion of the product with `(qj)ᴺ` by `-N`.
In particular, the coefficient at `-N` is the constant coefficient of the analytic gauge.
-/

public noncomputable section

open scoped UpperHalfPlane MatrixGroups Manifold
open ModularForm Polynomial

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*}

/-- Gauging a product with a scalar function preserves the scalar factor. -/
theorem gaugeComponent_fun_smul (exponents : ι → ℂ) (f : ℍ → ℂ) (F : ℍ → ι → ℂ)
    (i : ι) :
    gaugeComponent exponents (fun τ ↦ f τ • F τ) i = f * gaugeComponent exponents F i := by
  have hi : (fun τ ↦ (f τ • F τ) i) = f * (fun τ ↦ F τ i) := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  simp only [gaugeComponent_def, hi, UpperHalfPlane.exponentGauge_mul_left]

/-- The Laurent series of an analytic gauge multiplied by `jᴺ` is the power series product
of the expansion of `q·j` to power `N` and the gauge expansion, shifted by `-N`. -/
theorem laurentQExpansion_gaugeComponent_j_pow (exponents : ι → ℂ) (F : ℍ → ι → ℂ) (i : ι)
    (hF : AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugeComponent exponents F i)) 0) (N : ℕ) :
    UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N • F τ) i) =
      HahnSeries.single (-(N : ℤ)) 1 *
        (((_root_.UpperHalfPlane.qExpansion 1
          (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) :
            LaurentSeries ℂ) ^ N) *
          (_root_.UpperHalfPlane.qExpansion 1
            (gaugeComponent exponents F i) : LaurentSeries ℂ)) := by
  rw [gaugeComponent_fun_smul]
  -- Display the product Laurent expansion before using its coefficient formula.
  change UpperHalfPlane.laurentQExpansion 1
      (TauCeti.ModularForm.j ^ N *
        gaugeComponent exponents F i) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j N)
      hF.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hF,
    TauCeti.ModularForm.laurentQExpansion_j]
  simp [mul_pow, HahnSeries.single_pow, mul_assoc]

/-- Every coefficient of the actual gauged `jᴺ` function is a finite power-series
convolution after the explicit pole shift. -/
theorem laurentQExpansion_gaugeComponent_j_pow_coeff (exponents : ι → ℂ) (F : ℍ → ι → ℂ) (i : ι)
    (hF : AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugeComponent exponents F i)) 0) (N : ℕ) (m : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N •
          F τ) i)).coeff m =
      if m + N < 0 then 0 else
        ((_root_.UpperHalfPlane.qExpansion 1
          (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ) ^ N) *
            _root_.UpperHalfPlane.qExpansion 1
              (gaugeComponent exponents F i)).coeff (m + N).natAbs := by
  rw [laurentQExpansion_gaugeComponent_j_pow exponents F i hF N]
  simp [HahnSeries.coeff_single_mul, ← map_pow, ← map_mul,
    PowerSeries.coeff_coe, sub_eq_add_neg]

/-- The shifted analytic gauge has no coefficient below its explicit pole bound. -/
theorem laurentQExpansion_gaugeComponent_j_pow_coeff_of_lt
    (exponents : ι → ℂ) (F : ℍ → ι → ℂ) (i : ι)
    (hF : AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugeComponent exponents F i)) 0) (N : ℕ) (m : ℤ) (hm : m < -(N : ℤ)) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents
        (fun τ ↦ TauCeti.ModularForm.j τ ^ N •
          F τ) i)).coeff m = 0 := by
  rw [laurentQExpansion_gaugeComponent_j_pow_coeff exponents F i hF N m]
  simp [show m + N < 0 by omega]

/-- The leading Laurent coefficient of `jᴺ` times an analytic gauged function is its
constant gauge coefficient, because `qj` has constant coefficient one. -/
theorem laurentQExpansion_gaugeComponent_j_pow_leading (exponents : ι → ℂ) (F : ℍ → ι → ℂ) (i : ι)
    (hF : AnalyticAt ℂ (_root_.UpperHalfPlane.cuspFunction 1
      (gaugeComponent exponents F i)) 0) (N : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent exponents (fun τ ↦ TauCeti.ModularForm.j τ ^ N • F τ) i)).coeff
        (-(N : ℤ)) = (_root_.UpperHalfPlane.qExpansion 1
          (gaugeComponent exponents F i)).coeff 0 := by
  rw [laurentQExpansion_gaugeComponent_j_pow_coeff exponents F i hF N]
  simp only [neg_add_cancel, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
  have hj : PowerSeries.constantCoeff (_root_.UpperHalfPlane.qExpansion 1
      (fun τ ↦ Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  rw [hj, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

/-- On each vertical half-strip above a positive height, `j) is exponentially bounded. -/
private theorem exists_bound_j (a b C : ℝ) (hC : 0 < C) :
    ∃ A B : ℝ, ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → C ≤ τ.im →
      ‖TauCeti.ModularForm.j τ‖ ≤ A * Real.exp (B * τ.im) := by
  obtain ⟨B, hB⟩ := UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction one_pos
    TauCeti.ModularForm.periodic_j_comp_ofComplex TauCeti.ModularForm.meromorphicAt_cuspFunction_j
  obtain ⟨A, hA⟩ := hB.exists_pos
  obtain ⟨D, hD⟩ := (_root_.UpperHalfPlane.atImInfty_mem _).1 hA.2.bound
  let K := Set.Icc a b ×ℂ Set.Icc C D
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hpos : K ⊆ _root_.UpperHalfPlane.ofComplex.source := by
    intro z hz
    rw [_root_.UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨z, hC.trans_le hz.2.1⟩, rfl⟩
  have hc : ContinuousOn (TauCeti.ModularForm.j ∘ _root_.UpperHalfPlane.ofComplex) K :=
    TauCeti.ModularForm.j_mdifferentiable.continuous.comp_continuousOn
      (_root_.UpperHalfPlane.ofComplex.continuousOn.mono hpos)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max A M, max B 0, fun τ ha hb hτ ↦ ?_⟩
  by_cases h : D ≤ τ.im
  · have hnorm := hD τ h
    -- Read the eventual bound as an inequality at this point.
    change ‖TauCeti.ModularForm.j τ‖ ≤ A * ‖Real.exp (B * τ.im)‖ at hnorm
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hnorm
    exact hnorm.trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) τ.im_pos.le))
      (Real.exp_pos _).le (hA.1.le.trans (le_max_left _ _)))
  · have hmem : (τ : ℂ) ∈ K := ⟨⟨ha, hb⟩, ⟨hτ, le_of_not_ge h⟩⟩
    have hnorm : ‖TauCeti.ModularForm.j τ‖ ≤ M := by
      simpa only [Function.comp_apply, _root_.UpperHalfPlane.ofComplex_apply] using hM _ hmem
    calc
      ‖TauCeti.ModularForm.j τ‖ ≤ max A M := hnorm.trans (le_max_right _ _)
      _ ≤ max A M * Real.exp (max B 0 * τ.im) :=
        le_mul_of_one_le_right (hA.1.le.trans (le_max_left _ _))
          (Real.one_le_exp (mul_nonneg (le_max_right _ _) τ.im_pos.le))

/-- Multiplication by the modular invariant preserves vector-valued weak forms. -/
theorem j_smul_mem_vectorWeakForms [Fintype ι] [DecidableEq ι]
    {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} (F : vectorWeakForms k ρ) :
    (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ vectorWeakForms k ρ := by
  rw [mem_vectorWeakForms_iff]
  have hF := mem_vectorWeakForms_iff.mp F.property
  refine ⟨fun i ↦ TauCeti.ModularForm.j_mdifferentiable.mul (hF.mdifferentiable i), ?_, ?_⟩
  · intro γ i
    have hj : TauCeti.ModularForm.j ∣[(0 : ℤ)] γ = TauCeti.ModularForm.j := by
      ext τ
      simp [SL_slash_apply]
    -- Express the scalar component as a product to apply the slash-product law.
    change (TauCeti.ModularForm.j * fun τ ↦ (F : ℍ → ι → ℂ) τ i) ∣[k] γ = _
    have hmul := mul_slash_SL2 0 k γ TauCeti.ModularForm.j (fun τ ↦ (F : ℍ → ι → ℂ) τ i)
    rw [zero_add, hj, hF.slash_eq γ i] at hmul
    rw [hmul]
    ext τ
    rw [Matrix.mulVec_smul]
    rfl
  · intro i a b C hC
    obtain ⟨A, B, hA⟩ := exists_bound_j a b C hC
    obtain ⟨D, E, hD⟩ := hF.exists_bound i a b C hC
    refine ⟨A * D, B + E, fun τ ha hb hτ ↦ ?_⟩
    -- The norm in the strip bound is the norm of the scalar component.
    change ‖TauCeti.ModularForm.j τ * (F : ℍ → ι → ℂ) τ i‖ ≤ _
    rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (hA τ ha hb hτ) (hD τ ha hb hτ) (norm_nonneg _)
      ((norm_nonneg _).trans (hA τ ha hb hτ))


/-- Multiplication by the modular invariant `j` as a complex-linear map on `W`.
The hypothesis `hJ` says that `W` is closed under this multiplication;
`j_smul_mem_vectorWeakForms` supplies it for `vectorWeakForms`. -/
def jLinearMap (W : Submodule ℂ (ℍ → ι → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W) :
    W →ₗ[ℂ] W where
  toFun F := ⟨fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ, hJ F⟩
  map_add' F G := by
    apply Subtype.ext
    ext τ i
    simp [mul_add]
  map_smul' c F := by
    apply Subtype.ext
    ext τ i
    simp [mul_left_comm]

/-- Multiplication by `j` evaluated as an actual vector-valued function. -/
@[simp]
theorem jLinearMap_apply (W : Submodule ℂ (ℍ → ι → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (F : W) (τ : ℍ) :
    (jLinearMap W hJ F : ℍ → ι → ℂ) τ =
      TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ := by
  simp only [jLinearMap, LinearMap.coe_mk, AddHom.coe_mk]

/-- A power of multiplication by `j` acts pointwise by the corresponding power of `j`.
Only closure of the subspace under `j` is required. -/
theorem jLinearMap_pow_apply (W : Submodule ℂ (ℍ → ι → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (N : ℕ) (F : W) (τ : ℍ) :
    ((jLinearMap W hJ ^ N) F : ℍ → ι → ℂ) τ =
      TauCeti.ModularForm.j τ ^ N • (F : ℍ → ι → ℂ) τ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, jLinearMap_apply, ih]
    simp only [pow_succ', mul_smul]

/-- Evaluating a scalar polynomial at the multiplication operator acts pointwise by
that polynomial evaluated at the actual modular invariant. -/
theorem aeval_jLinearMap_apply (W : Submodule ℂ (ℍ → ι → ℂ))
    (hJ : ∀ F : W, (fun τ ↦ TauCeti.ModularForm.j τ • (F : ℍ → ι → ℂ) τ) ∈ W)
    (p : ℂ[X]) (F : W) (τ : ℍ) :
    ((Polynomial.aeval (jLinearMap W hJ) p) F : ℍ → ι → ℂ) τ =
      p.eval (TauCeti.ModularForm.j τ) • (F : ℍ → ι → ℂ) τ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      Polynomial.eval_add, add_smul] using congrArg₂ (· + ·) hp hq
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.smul_def, mul_apply_eq_comp, Module.algebraMap_end_apply,
      Submodule.coe_smul, Pi.smul_apply, jLinearMap_pow_apply]
    rw [map_mul, mul_assoc]

end TauCeti.PrincipalPartsOfVectorValuedModularForms
