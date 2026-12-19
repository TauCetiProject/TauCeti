/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
/-!
# Foundations for the terminating chosen-exponent construction
Accepted-files SHA-256: `714ca8c59e1851949541de02fdac1d71c186603ea164789b1d74531c40051bf6`.
-/
noncomputable section
public section
open Function Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Topology
namespace TauCeti.ModularForm.VectorValued
/-- A full-group representation in a fixed finite complex coordinate system. -/
abbrev Representation (d : ℕ) := SL(2, ℤ) →* GL (Fin d) ℂ
/-- Actual vector-valued functions on the upper half-plane. -/
abbrev Values (d : ℕ) := ℍ → Fin d → ℂ
/-- Pointwise multiplication by a power of the native level-one modular invariant. -/
def jPowMulValues {d : ℕ} (n : ℕ) (F : Values d) : Values d :=
  fun τ i ↦ TauCeti.ModularForm.j τ ^ n * F τ i
@[simp]
theorem jPowMulValues_add {d : ℕ} (n : ℕ) (F G : Values d) :
    jPowMulValues n (F + G) = jPowMulValues n F + jPowMulValues n G := by
  funext τ i
  simp [jPowMulValues, mul_add]
@[simp]
theorem jPowMulValues_smul {d : ℕ} (n : ℕ) (c : ℂ) (F : Values d) :
    jPowMulValues n (c • F) = c • jPowMulValues n F := by
  funext τ i
  simp only [jPowMulValues, Pi.smul_apply, smul_eq_mul]
  ring
private theorem isCompact_upperHalfPlane_rectangle (a b C Y : ℝ) (hC : 0 < C) :
    IsCompact { τ : ℍ | a ≤ τ.re ∧ τ.re ≤ b ∧ C ≤ τ.im ∧ τ.im ≤ Y } := by
  let K : Set ℍ := { τ | a ≤ τ.re ∧ τ.re ≤ b ∧ C ≤ τ.im ∧ τ.im ≤ Y }
  have himage : ((↑) : ℍ → ℂ) '' K =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * Complex.I) ''
        (Set.Icc a b ×ˢ Set.Icc C Y) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      change a ≤ τ.re ∧ τ.re ≤ b ∧ C ≤ τ.im ∧ τ.im ≤ Y at hτ
      refine ⟨(τ.re, τ.im), ⟨⟨hτ.1, hτ.2.1⟩, ⟨hτ.2.2.1, hτ.2.2.2⟩⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨p, hp, rfl⟩
      have hp_im : 0 < p.2 := hC.trans_le hp.2.1
      let τ : ℍ := ⟨(p.1 : ℂ) + p.2 * Complex.I, by simpa using hp_im⟩
      refine ⟨τ, ?_, rfl⟩
      change a ≤ τ.re ∧ τ.re ≤ b ∧ C ≤ τ.im ∧ τ.im ≤ Y
      simpa [τ] using (show a ≤ p.1 ∧ p.1 ≤ b ∧ C ≤ p.2 ∧ p.2 ≤ Y from
        ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)
  change IsCompact K
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  rw [himage]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
private theorem exists_j_strip_exp_bound (a b C : ℝ) (hC : 0 < C) :
    ∃ A B : ℝ, ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → C ≤ τ.im →
      ‖TauCeti.ModularForm.j τ‖ ≤ A * Real.exp (B * τ.im) := by
  obtain ⟨D, hD⟩ := UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction
    Real.zero_lt_one TauCeti.ModularForm.periodic_j_comp_ofComplex
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j
  let B := max D 0
  have hDB : D ≤ B := le_max_left _ _
  have hO : TauCeti.ModularForm.j =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (B * τ.im) :=
    UpperHalfPlane.isBigO_exp_mul_im_of_le hDB hD
  obtain ⟨M, hMpos, hM⟩ := hO.exists_pos
  rw [Asymptotics.isBigOWith_iff, UpperHalfPlane.atImInfty,
    Filter.eventually_comap, Filter.eventually_atTop] at hM
  obtain ⟨Y, hY⟩ := hM
  let K : Set ℍ :=
    { τ | a ≤ τ.re ∧ τ.re ≤ b ∧ C ≤ τ.im ∧ τ.im ≤ max C Y }
  have hK : IsCompact K := isCompact_upperHalfPlane_rectangle a b C (max C Y) hC
  obtain ⟨E, hE⟩ := hK.exists_bound_of_continuousOn
    TauCeti.ModularForm.j_mdifferentiable.continuous.continuousOn
  refine ⟨max M E, B, fun τ ha hb hheight ↦ ?_⟩
  by_cases hhigh : Y ≤ τ.im
  · have hj := hY τ.im hhigh τ rfl
    simp only [Real.norm_eq_abs, Real.abs_exp] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right (le_max_left M E) (Real.exp_pos _).le)
  · have hτK : τ ∈ K := ⟨ha, hb, hheight, le_max_of_le_right (le_of_not_ge hhigh)⟩
    calc
      ‖TauCeti.ModularForm.j τ‖ ≤ E := hE τ hτK
      _ ≤ max M E := le_max_right _ _
      _ ≤ max M E * Real.exp (B * τ.im) := by
        nth_rewrite 1 [← mul_one (max M E)]
        gcongr
        exact Real.one_le_exp (mul_nonneg (le_max_right D 0) τ.im_pos.le)
/-- The actual weak-function predicate used by the chosen-exponent construction. -/
def NativeWeak {d : ℕ} (k : ℤ) (ρ : Representation d) (F : Values d) : Prop :=
  (∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ ↦ F τ j) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
        ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ)) ∧
    ∀ j, ∀ a b C : ℝ, 0 < C → ∃ A B : ℝ, ∀ τ : ℍ,
      a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im)
/-- Native weak functions are closed under multiplication by powers of the actual `j`. -/
theorem NativeWeak.jPowMul {d : ℕ} {k : ℤ} {ρ : Representation d} {F : Values d}
    (hF : NativeWeak k ρ F) (n : ℕ) : NativeWeak k ρ (jPowMulValues n F) := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · exact (TauCeti.ModularForm.j_mdifferentiable.pow n).mul (hF.1 i)
  · intro γ τ
    change TauCeti.ModularForm.j (γ • τ) ^ n • F (γ • τ) =
      ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
        ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (TauCeti.ModularForm.j τ ^ n • F τ))
    rw [TauCeti.ModularForm.j_smul_SL2Z, hF.2.1 γ τ, Matrix.mulVec_smul,
      smul_smul, smul_smul]
    congr 1
    ring
  · intro i a b C hC
    obtain ⟨AF, BF, hFbound⟩ := hF.2.2 i a b C hC
    obtain ⟨AJ, BJ, hJbound⟩ := exists_j_strip_exp_bound a b C hC
    refine ⟨|AJ| ^ n * |AF|, (n : ℝ) * BJ + BF, fun τ ha hb hheight ↦ ?_⟩
    have hj : ‖TauCeti.ModularForm.j τ‖ ≤ |AJ| * Real.exp (BJ * τ.im) :=
      (hJbound τ ha hb hheight).trans
        (mul_le_mul_of_nonneg_right (le_abs_self AJ) (Real.exp_pos _).le)
    have hf : ‖F τ i‖ ≤ |AF| * Real.exp (BF * τ.im) :=
      (hFbound τ ha hb hheight).trans
        (mul_le_mul_of_nonneg_right (le_abs_self AF) (Real.exp_pos _).le)
    rw [jPowMulValues, norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hj n) hf (norm_nonneg _)
      (by positivity)).trans_eq ?_
    calc
      (|AJ| * Real.exp (BJ * τ.im)) ^ n * (|AF| * Real.exp (BF * τ.im)) =
          |AJ| ^ n * |AF| *
            (Real.exp (BJ * τ.im) ^ n * Real.exp (BF * τ.im)) := by ring
      _ = |AJ| ^ n * |AF| * Real.exp (((n : ℝ) * BJ + BF) * τ.im) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 2
        ring
/-- A submodule is exactly the actual weak-function carrier, rather than merely mapping into it. -/
def ExactWeakCarrier {d : ℕ} (k : ℤ) (ρ : Representation d)
    (W : Submodule ℂ (Values d)) : Prop :=
  ∀ F, F ∈ W ↔ NativeWeak k ρ F
/-- A retained diagonal translation basis together with compatible complex logarithms. -/
structure Exponent {d : ℕ} (ρ : Representation d) where
  /-- The chosen complex logarithm in every retained coordinate. -/
  value : Fin d → ℂ
  /-- The translation matrix is diagonal with the exponentials of those logarithms. -/
  translation_eq :
    ((ρ ModularGroup.T : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal fun j ↦ Complex.exp (2 * Real.pi * Complex.I * value j)
/-- Add an arbitrary integral logarithm lift without changing the translation matrix. -/
@[expose] def Exponent.addInt {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (m : Fin d → ℤ) : Exponent ρ where
  value j := e.value j + m j
  translation_eq := by
    rw [e.translation_eq]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      have hm : Complex.exp ((m i : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨m i, rfl⟩
      rw [show 2 * Real.pi * Complex.I * (e.value i + m i) =
        2 * Real.pi * Complex.I * e.value i + (m i : ℂ) * (2 * Real.pi * Complex.I) by ring]
      rw [Complex.exp_add, hm, mul_one]
    · simp [Matrix.diagonal_apply_ne _ hij]
/-- The integral gauge vector which advances one selected row by one. -/
@[expose] def rowUnitInt {d : ℕ} (j : Fin d) : Fin d → ℤ :=
  fun i ↦ if i = j then 1 else 0
/-- Advance one selected logarithm lift by one. -/
@[expose] def Exponent.addRow {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (j : Fin d) : Exponent ρ :=
  e.addInt (rowUnitInt j)
/-- Degree-zero-inclusive finite principal parts, written as polynomials in `q⁻¹` row by row. -/
abbrev PrincipalParts (d : ℕ) := Fin d → (ℕ →₀ ℂ)
/-- The actual width-one demodulated component for an exponent in the retained basis. -/
def gaugeFunction {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) : ℍ → ℂ :=
  fun τ ↦ Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ)) * F τ j
/-- An integral lift change multiplies the gauge by a local-parameter power. -/
theorem gaugeFunction_addInt {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (m : Fin d → ℤ) (F : Values d) (j : Fin d) (τ : ℍ) :
    gaugeFunction (e.addInt m) F j τ =
      Function.Periodic.qParam 1 (τ : ℂ) ^ (-(m j)) * gaugeFunction e F j τ := by
  change Complex.exp (-2 * Real.pi * Complex.I * (e.value j + (m j : ℂ)) * (τ : ℂ)) * F τ j =
    Function.Periodic.qParam 1 (τ : ℂ) ^ (-(m j)) *
      (Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ)) * F τ j)
  rw [TauCeti.Periodic.qParam_zpow, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring
/-- The actual gauged component is width-one periodic, derived from the full translation law. -/
theorem gaugeFunction_periodic {d : ℕ} {k : ℤ} {ρ : Representation d} (e : Exponent ρ)
    {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    Function.Periodic (gaugeFunction e F j ∘ UpperHalfPlane.ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    rw [← modular_T_smul]
    unfold gaugeFunction
    rw [ModularGroup.coe_T_smul]
    have hcov := congrFun (hF.2.1 ModularGroup.T τ) j
    norm_num [ModularGroup.coe_T] at hcov
    rw [e.translation_eq, Matrix.mulVec_diagonal] at hcov
    change _ * F ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T • τ) j = _
    rw [hcov, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
/-- The actual gauged component is holomorphic on the upper half-plane. -/
theorem gaugeFunction_mdifferentiable {d : ℕ} {k : ℤ} {ρ : Representation d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (gaugeFunction e F j) := by
  unfold gaugeFunction
  apply MDifferentiable.mul
  · exact Complex.differentiable_exp.mdifferentiable.comp
      (mdifferentiable_const.mul mdifferentiable_coe)
  · exact hF.1 j
/-- Integer translates by the modular generator preserve the actual gauged component. -/
theorem gaugeFunction_T_zpow {d : ℕ} {k : ℤ} {ρ : Representation d} (e : Exponent ρ)
    {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) (n : ℤ) (τ : ℍ) :
    gaugeFunction e F j (ModularGroup.T ^ n • τ) = gaugeFunction e F j τ := by
  have hper := (gaugeFunction_periodic e hF j).int_mul n (τ : ℂ)
  have hof : UpperHalfPlane.ofComplex ((τ : ℂ) + (n : ℂ)) = (n : ℝ) +ᵥ τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using τ.im_pos)]
    apply UpperHalfPlane.coe_injective
    simp [UpperHalfPlane.coe_vadd, add_comm]
  rw [UpperHalfPlane.modular_T_zpow_smul]
  simpa [Function.comp_apply, hof] using hper
private theorem norm_gaugeFactor_le {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (j : Fin d) (τ : ℍ) (hre : |τ.re| ≤ 1) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ))‖ ≤
      Real.exp (2 * Real.pi * |(e.value j).re| * τ.im +
        2 * Real.pi * |(e.value j).im|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have him : 0 ≤ τ.im := τ.im_pos.le
  have hx_upper : (e.value j).re ≤ |(e.value j).re| := le_abs_self _
  have hx_im : (e.value j).re * τ.im ≤ |(e.value j).re| * τ.im :=
    mul_le_mul_of_nonneg_right hx_upper him
  have hy_re : (e.value j).im * τ.re ≤ |(e.value j).im| := by
    calc
      (e.value j).im * τ.re ≤ |(e.value j).im * τ.re| := le_abs_self _
      _ = |(e.value j).im| * |τ.re| := abs_mul _ _
      _ ≤ |(e.value j).im| * 1 := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
      _ = |(e.value j).im| := mul_one _
  norm_num [Complex.mul_re, Complex.mul_im]
  nlinarith [Real.pi_pos]
private theorem gaugeFunction_isBigO_exp {d : ℕ} {k : ℤ} {ρ : Representation d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    ∃ C : ℝ, gaugeFunction e F j =O[UpperHalfPlane.atImInfty] fun τ ↦
      Real.exp (C * τ.im) := by
  obtain ⟨A, B, hbound⟩ := hF.2.2 j (-1) 1 1 Real.zero_lt_one
  refine ⟨B + 2 * Real.pi * |(e.value j).re|, ?_⟩
  have hhigh : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun _ hτ ↦ hτ⟩
  refine Asymptotics.IsBigO.of_bound (|A| * Real.exp (2 * Real.pi * |(e.value j).im|))
    (hhigh.mono fun τ hτ ↦ ?_)
  obtain ⟨n, hn⟩ := UpperHalfPlane.ModularGroup_T_zpow_mem_verticalStrip τ
    (N := 1) Nat.zero_lt_one
  have hindex : ((1 : ℕ) : ℤ) * n = n := one_mul n
  rw [hindex] at hn
  have hre : |(ModularGroup.T ^ n • τ).re| ≤ (1 : ℝ) := by
    simpa only [Nat.cast_one] using hn.1
  have him : (ModularGroup.T ^ n • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_zpow_smul]
    simp
  have hFbound : ‖F (ModularGroup.T ^ n • τ) j‖ ≤
      |A| * Real.exp (B * (ModularGroup.T ^ n • τ).im) :=
    (hbound (ModularGroup.T ^ n • τ) (neg_le_of_abs_le hre)
      (le_of_abs_le hre) (by rw [him]; exact hτ)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
  rw [← gaugeFunction_T_zpow e hF j n τ, gaugeFunction, norm_mul]
  refine (mul_le_mul (norm_gaugeFactor_le e j _ hre) hFbound
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [him]
  simp only [Real.norm_eq_abs, Real.abs_exp]
  rw [show (B + 2 * Real.pi * |(e.value j).re|) * τ.im =
    2 * Real.pi * |(e.value j).re| * τ.im + B * τ.im by ring]
  rw [Real.exp_add, Real.exp_add]
  ring
/-- Native growth gives the actual gauged component a meromorphic cusp germ. -/
theorem gaugeFunction_meromorphicAt_cusp {d : ℕ} {k : ℤ} {ρ : Representation d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (gaugeFunction e F j)) 0 := by
  obtain ⟨C, hC⟩ := gaugeFunction_isBigO_exp e hF j
  exact UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp Real.zero_lt_one
    (gaugeFunction_periodic e hF j)
    (.of_forall fun _ ↦ (gaugeFunction_mdifferentiable e hF j).mdifferentiableAt) hC
/-- Multiplication by `jⁿ` commutes pointwise with the exponential gauge. -/
theorem gaugeFunction_jPowMulValues {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (n : ℕ) (F : Values d) (i : Fin d) :
    gaugeFunction e (jPowMulValues n F) i =
      (TauCeti.ModularForm.j ^ n) * gaugeFunction e F i := by
  funext τ
  simp [gaugeFunction, jPowMulValues, mul_assoc]
  ring
/-- The native Laurent expansion of a `jⁿ`-multiple is the actual Hahn-series product. -/
theorem laurentQExpansion_gaugeFunction_jPowMulValues {d : ℕ} {k : ℤ}
    {ρ : Representation d} (e : Exponent ρ) (n : ℕ) {F : Values d}
    (hF : NativeWeak k ρ F) (i : Fin d) :
    UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e (jPowMulValues n F) i) =
      UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ n *
        UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F i) := by
  rw [gaugeFunction_jPowMulValues, UpperHalfPlane.laurentQExpansion_mul
    (UpperHalfPlane.meromorphicAt_cuspFunction_pow
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j n)
    (gaugeFunction_meromorphicAt_cusp e hF i),
    UpperHalfPlane.laurentQExpansion_pow TauCeti.ModularForm.meromorphicAt_cuspFunction_j]
/-- The native Laurent coefficient of the actual demodulated component. -/
def gaugeCoeff {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (n : ℤ) : ℂ :=
  (UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F j)).coeff n
/-- Laurent coefficients reindex under an integral lift when the old cusp germ is meromorphic. -/
theorem gaugeCoeff_addInt_of_meromorphic {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (m : Fin d → ℤ) (F : Values d) (j : Fin d) (n : ℤ)
    (hF : MeromorphicAt (UpperHalfPlane.cuspFunction 1 (gaugeFunction e F j)) 0) :
    gaugeCoeff (e.addInt m) F j n = gaugeCoeff e F j (n + m j) := by
  have hq := (UpperHalfPlane.analyticAt_cuspFunction_qParam 1).meromorphicAt
  have hfun : gaugeFunction (e.addInt m) F j =
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) ^ (-(m j)) *
        gaugeFunction e F j := by
    funext τ
    exact gaugeFunction_addInt e m F j τ
  have hqexp : UpperHalfPlane.laurentQExpansion 1
      (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) = HahnSeries.single 1 1 := by
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
      (UpperHalfPlane.analyticAt_cuspFunction_qParam 1)]
    rw [UpperHalfPlane.qExpansion_qParam (by positivity)]
    exact HahnSeries.ofPowerSeries_X
  unfold gaugeCoeff
  rw [hfun, UpperHalfPlane.laurentQExpansion_mul
    (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hq (-(m j))) hF,
    UpperHalfPlane.laurentQExpansion_zpow hq, hqexp, ← RatFunc.single_zpow,
    HahnSeries.coeff_single_mul, one_mul]
  congr 1
  omega
/-- Actual weak-function coefficients reindex under every integral logarithm change. -/
theorem gaugeCoeff_addInt {d : ℕ} {k : ℤ} {ρ : Representation d} (e : Exponent ρ)
    (m : Fin d → ℤ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) (n : ℤ) :
    gaugeCoeff (e.addInt m) F j n = gaugeCoeff e F j (n + m j) :=
  gaugeCoeff_addInt_of_meromorphic e m F j n (gaugeFunction_meromorphicAt_cusp e hF j)
/-- Laurent vanishing forces actual gauged-function vanishing by analytic continuation. -/
theorem gaugeFunction_eq_zero_of_laurentQExpansion_eq_zero {d : ℕ} {k : ℤ}
    {ρ : Representation d} (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F)
    (j : Fin d) (hzero : UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F j) = 0) :
    gaugeFunction e F j = 0 := by
  have hcuspZero : UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_zero]
  have hmeroZero : MeromorphicAt (UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    rw [hcuspZero]
    exact analyticAt_const.meromorphicAt
  have hev : gaugeFunction e F j =ᶠ[UpperHalfPlane.atImInfty] 0 := by
    apply (UpperHalfPlane.laurentQExpansion_eq_laurentQExpansion_iff (f := gaugeFunction e F j)
      (g := 0) Real.zero_lt_one (gaugeFunction_periodic e hF j) (fun _ ↦ rfl)
      (gaugeFunction_meromorphicAt_cusp e hF j) hmeroZero).mp
    simpa using hzero
  change {τ | gaugeFunction e F j τ = 0} ∈ UpperHalfPlane.atImInfty at hev
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hev
  let Y := max A 0 + 1
  let z₀ : ℂ := Complex.I * Y
  have hY : 0 < Y := by dsimp [Y]; linarith [le_max_right A 0]
  have hz₀ : 0 < z₀.im := by simp [z₀, hY]
  have hAz₀ : A < z₀.im := by dsimp [z₀, Y]; simp; linarith [le_max_left A 0]
  have hlocal : (gaugeFunction e F j ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hAz₀,
      UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀] with z hAz hz
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact hA ⟨z, hz⟩ (le_of_lt hAz)
  have han : AnalyticOnNhd ℂ (gaugeFunction e F j ∘ UpperHalfPlane.ofComplex)
      {z : ℂ | 0 < z.im} := fun z hz ↦
    (UpperHalfPlane.mdifferentiable_iff.mp (gaugeFunction_mdifferentiable e hF j)).analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hglobal := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ hlocal
  funext τ
  have hτ := hglobal τ.coe_im_pos
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply] at hτ
  exact hτ.trans (by apply Complex.ext <;> norm_num)
/-- Every native Laurent expansion has only finitely many nonzero nonpositive coefficients. -/
theorem principalSupport_finite {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) :
    (Function.support fun m : ℕ ↦ gaugeCoeff e F j (-(m : ℤ))).Finite := by
  obtain ⟨N, hN⟩ :=
    UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 (gaugeFunction e F j)
  refine (Set.finite_Iic N).subset ?_
  intro m hm
  change m ≤ N
  by_contra hmn
  apply hm
  unfold gaugeCoeff
  exact UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
    (h := 1) (f := gaugeFunction e F j) (k := N) (n := -(m : ℤ)) hN (by omega)
/-- The actual degree-zero-inclusive principal part of a weak function. -/
def principalPart {d : ℕ} {ρ : Representation d} (e : Exponent ρ)
    (F : Values d) : PrincipalParts d :=
  fun j ↦ Finsupp.ofSupportFinite (fun m ↦ gaugeCoeff e F j (-(m : ℤ)))
    (principalSupport_finite e F j)
/-- The exact actual carrier, native coefficients, and principal maps used throughout. -/
structure ActualPrincipalFamily {d : ℕ} (k : ℤ) (ρ : Representation d) where
  /-- The entire actual weak-function space. -/
  weakSpace : Submodule ℂ (Values d)
  /-- Exact identification with the full analytic function predicate. -/
  exact_weakSpace : ExactWeakCarrier k ρ weakSpace
  /-- A linear view of every actual native Laurent coefficient. -/
  coeff : (e : Exponent ρ) → weakSpace →ₗ[ℂ] Fin d → ℤ → ℂ
  /-- The linear coefficient view is pointwise the native Laurent dictionary. -/
  coeff_eq_native : ∀ e F j n, coeff e F j n = gaugeCoeff e F.val j n
  /-- The degree-zero-inclusive principal map at every compatible exponent. -/
  principalMap : Exponent ρ → weakSpace →ₗ[ℂ] PrincipalParts d
  /-- The principal map is exactly the native nonpositive coefficient extraction. -/
  principalMap_apply : ∀ e F j m, principalMap e F j m = coeff e F j (-(m : ℤ))
namespace ActualPrincipalFamily
variable {d : ℕ} {k : ℤ} {ρ : Representation d} (S : ActualPrincipalFamily k ρ)
/-- Multiplication by `jⁿ` on the entire actual weak-function space. -/
def jPowEnd (n : ℕ) : S.weakSpace →ₗ[ℂ] S.weakSpace where
  toFun F := ⟨jPowMulValues n F.val, (S.exact_weakSpace _).mpr
    ((S.exact_weakSpace F.val).mp F.property |>.jPowMul n)⟩
  map_add' F G := Subtype.ext (jPowMulValues_add n F.val G.val)
  map_smul' c F := Subtype.ext (jPowMulValues_smul n c F.val)
/-- Exactness of the supplied principal map as an equality of actual principal parts. -/
theorem principalMap_eq_principalPart (e : Exponent ρ) (F : S.weakSpace) :
    S.principalMap e F = principalPart e F.val := by
  funext j
  apply Finsupp.ext
  intro m
  rw [S.principalMap_apply, S.coeff_eq_native]
  rfl
/-- The supplied coefficient dictionary inherits native integral-gauge reindexing. -/
theorem coeff_addInt (e : Exponent ρ) (m : Fin d → ℤ) (F : S.weakSpace)
    (j : Fin d) (n : ℤ) :
    S.coeff (e.addInt m) F j n = S.coeff e F j (n + m j) := by
  rw [S.coeff_eq_native, S.coeff_eq_native]
  exact gaugeCoeff_addInt e m ((S.exact_weakSpace F.val).mp F.property) j n
/-- Coefficients of `jⁿ F` come from the native Laurent Hahn-series product. -/
theorem coeff_jPowEnd (e : Exponent ρ) (n : ℕ) (F : S.weakSpace)
    (j : Fin d) (m : ℤ) :
    S.coeff e (S.jPowEnd n F) j m =
      (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ n *
        UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val j)).coeff m := by
  rw [S.coeff_eq_native]
  change gaugeCoeff e (jPowMulValues n F.val) j m = _
  unfold gaugeCoeff
  rw [laurentQExpansion_gaugeFunction_jPowMulValues e n
    ((S.exact_weakSpace F.val).mp F.property) j]
/-- The zero actual function has zero principal part at every exponent. -/
@[simp]
theorem principalMap_zero (e : Exponent ρ) : S.principalMap e 0 = 0 :=
  map_zero _
/-- The actual functions with zero principal part at a specified exponent. -/
abbrev Kernel (e : Exponent ρ) := LinearMap.ker (S.principalMap e)
/-- The actual obstruction space at a specified exponent. -/
abbrev Cokernel (e : Exponent ρ) :=
  (PrincipalParts d) ⧸ LinearMap.range (S.principalMap e)
/-- The finite set of strictly positive coefficients selected by a nonnegative row cutoff. -/
abbrev PositiveJetIndex (b : Fin d → ℕ) := Σ j, Fin (b j)
/-- The finite native positive-coefficient map on the actual old kernel. -/
def positiveJet (e : Exponent ρ) (b : Fin d → ℕ) :
    S.Kernel e →ₗ[ℂ] (PositiveJetIndex b → ℂ) where
  toFun F a := S.coeff e F.val a.1 (a.2.val + 1)
  map_add' F G := by
    funext a
    simp
  map_smul' c F := by
    funext a
    simp
/-- The positive window ordered to match principal parts after rowwise shifting. -/
def shiftedKernelJet (e : Exponent ρ) (b : Fin d → ℕ) :
    S.Kernel e →ₗ[ℂ] (PositiveJetIndex b → ℂ) where
  toFun F a := S.coeff e F.val a.1 (-((a.2.val : ℕ) : ℤ) + (b a.1 : ℤ))
  map_add' F G := by
    funext a
    simp
  map_smul' c F := by
    funext a
    simp
/-- Rows with cutoff zero contribute no coordinates to the finite positive jet. -/
theorem positiveJet_no_coordinate_of_eq_zero (_e : Exponent ρ) (b : Fin d → ℕ)
    {j : Fin d} (hj : b j = 0) (a : PositiveJetIndex b) : a.1 ≠ j := by
  intro h
  subst h
  simpa [hj] using a.2.isLt
/-- Multiplication by `q⁻¹` on one row of the principal-part carrier. -/
def raiseRow (j : Fin d) : PrincipalParts d →ₗ[ℂ] PrincipalParts d where
  toFun p i := if i = j then Finsupp.lmapDomain ℂ ℂ Nat.succ (p i) else p i
  map_add' p q := by
    funext i
    by_cases hi : i = j
    · simpa only [hi, Pi.add_apply, ite_true] using
        (Finsupp.lmapDomain ℂ ℂ Nat.succ).map_add (p i) (q i)
    · simp [hi]
  map_smul' c p := by
    funext i
    by_cases hi : i = j
    · simpa only [hi, Pi.smul_apply, RingHom.id_apply, ite_true] using
        (Finsupp.lmapDomain ℂ ℂ Nat.succ).map_smul c (p i)
    · simp [hi]
/-- Multiplication by `q` followed by discarding the positive term on one row. -/
def lowerRow (j : Fin d) : PrincipalParts d →ₗ[ℂ] PrincipalParts d where
  toFun p i := if i = j then Finsupp.lcomapDomain Nat.succ Nat.succ_injective (p i) else p i
  map_add' p q := by
    funext i
    by_cases hi : i = j
    · simpa only [hi, Pi.add_apply, ite_true] using
        (Finsupp.lcomapDomain (R := ℂ) (M := ℂ)
          Nat.succ Nat.succ_injective).map_add (p i) (q i)
    · simp [hi]
  map_smul' c p := by
    funext i
    by_cases hi : i = j
    · simpa only [hi, Pi.smul_apply, RingHom.id_apply, ite_true] using
        (Finsupp.lcomapDomain (R := ℂ) (M := ℂ)
          Nat.succ Nat.succ_injective).map_smul c (p i)
    · simp [hi]
/-- The degree-zero coefficient in a selected row. -/
def constantCoeff (j : Fin d) : PrincipalParts d →ₗ[ℂ] ℂ where
  toFun p := p j 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- The principal part supported only at degree zero in a selected row. -/
def constantRow (j : Fin d) : ℂ →ₗ[ℂ] PrincipalParts d where
  toFun c i := if i = j then Finsupp.single 0 c else 0
  map_add' c c' := by
    apply funext
    intro i
    apply Finsupp.ext
    intro n
    by_cases hi : i = j <;> simp [hi]
  map_smul' c c' := by
    apply funext
    intro i
    apply Finsupp.ext
    intro n
    by_cases hi : i = j <;> simp [hi]
/-- Lowering is a left inverse to raising, including on the zero carrier. -/
theorem lowerRow_comp_raiseRow (j : Fin d) :
    (lowerRow j).comp (raiseRow j) = LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply funext
  intro i
  by_cases hi : i = j
  · subst i
    simpa [lowerRow, raiseRow] using
      Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℂ) (M := ℂ)
        Nat.succ Nat.succ_injective (p j)
  · simp [lowerRow, raiseRow, hi]
/-- Raising after lowering deletes exactly the selected row's constant coordinate. -/
theorem raiseRow_lowerRow_apply (j : Fin d) (p : PrincipalParts d) (i : Fin d) :
    raiseRow j (lowerRow j p) i =
      if i = j then (p i).erase 0 else p i := by
  by_cases hi : i = j
  · subst i
    simpa [raiseRow, lowerRow] using
      Finsupp.mapDomain_comapDomain_nat_add_one (p j)
  · simp [raiseRow, lowerRow, hi]
/-- Every principal part is its shifted tail plus its selected degree-zero coordinate. -/
theorem raise_lower_add_constant (j : Fin d) (p : PrincipalParts d) :
    raiseRow j (lowerRow j p) + constantRow j (constantCoeff j p) = p := by
  apply funext
  intro i
  apply Finsupp.ext
  intro n
  by_cases hi : i = j
  · subst i
    change (raiseRow j (lowerRow j p) j) n +
      (constantRow j (constantCoeff j p) j) n = (p j) n
    rw [raiseRow_lowerRow_apply,
      show (if j = j then (p j).erase 0 else p j) = (p j).erase 0 by simp,
      show constantCoeff j p = (p j) 0 from rfl,
      show constantRow j ((p j) 0) j = Finsupp.single 0 ((p j) 0) by
        unfold constantRow
        simp,
      add_comm]
    exact DFunLike.congr_fun ((p j).single_add_erase 0) n
  · simp [raiseRow_lowerRow_apply, constantRow, hi]
/-- The inserted constant row is killed by the row-lowering map. -/
@[simp]
theorem lowerRow_constantRow (j : Fin d) (c : ℂ) :
    lowerRow j (constantRow j c) = 0 := by
  apply funext
  intro i
  apply Finsupp.ext
  intro n
  by_cases hi : i = j
  · subst i
    simp [lowerRow, constantRow]
  · simp [lowerRow, constantRow, hi]
/-- The selected constant coefficient recovers the inserted scalar. -/
@[simp]
theorem constantCoeff_constantRow (j : Fin d) (c : ℂ) :
    constantCoeff j (constantRow j c) = c := by
  change (if j = j then Finsupp.single 0 c else 0) 0 = c
  simp
/-- Lowering the principal part after a one-row exponent shift recovers the old principal part. -/
theorem lowerRow_principalMap_addRow (e : Exponent ρ) (j : Fin d) (F : S.weakSpace) :
    lowerRow j (S.principalMap (e.addRow j) F) = S.principalMap e F := by
  apply funext
  intro i
  apply Finsupp.ext
  intro n
  by_cases hi : i = j
  · subst i
    rw [show lowerRow j (S.principalMap (e.addRow j) F) j =
      Finsupp.lcomapDomain (R := ℂ) (M := ℂ) Nat.succ Nat.succ_injective
        (S.principalMap (e.addRow j) F j) by simp [lowerRow]]
    rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
      S.principalMap_apply, S.principalMap_apply]
    unfold Exponent.addRow
    rw [S.coeff_addInt]
    simp [rowUnitInt]
  · rw [show lowerRow j (S.principalMap (e.addRow j) F) i =
      S.principalMap (e.addRow j) F i by simp [lowerRow, hi]]
    rw [S.principalMap_apply, S.principalMap_apply]
    unfold Exponent.addRow
    rw [S.coeff_addInt]
    simp [rowUnitInt, hi]
/-- The new degree-zero coordinate in the shifted row is the old degree-one coefficient. -/
theorem constantCoeff_principalMap_addRow (e : Exponent ρ) (j : Fin d) (F : S.weakSpace) :
    constantCoeff j (S.principalMap (e.addRow j) F) = S.coeff e F j 1 := by
  rw [show constantCoeff j (S.principalMap (e.addRow j) F) =
    S.principalMap (e.addRow j) F j 0 from rfl]
  rw [S.principalMap_apply]
  unfold Exponent.addRow
  rw [S.coeff_addInt]
  simp [rowUnitInt]
/-- A one-row exponent shift inserts the old degree-one coefficient after raising. -/
theorem principalMap_addRow (e : Exponent ρ) (j : Fin d) (F : S.weakSpace) :
    S.principalMap (e.addRow j) F =
      raiseRow j (S.principalMap e F) + constantRow j (S.coeff e F j 1) := by
  rw [← lowerRow_principalMap_addRow S e j F,
    ← constantCoeff_principalMap_addRow S e j F]
  exact (raise_lower_add_constant j (S.principalMap (e.addRow j) F)).symm
/-- The natural inclusion from the new kernel into the old kernel after a one-row shift. -/
def kernelInclusion (e : Exponent ρ) (j : Fin d) :
    S.Kernel (e.addRow j) →ₗ[ℂ] S.Kernel e where
  toFun F := ⟨F.val, by
    change S.principalMap e F.val = 0
    rw [← lowerRow_principalMap_addRow S e j F.val, F.property, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- The degree-one coefficient on the old kernel, which detects loss of one kernel direction. -/
def kernelStepCoeff (e : Exponent ρ) (j : Fin d) : S.Kernel e →ₗ[ℂ] ℂ where
  toFun F := S.coeff e F.val j 1
  map_add' F G := by simp
  map_smul' c F := by simp
/-- The kernel inclusion is genuinely injective, including when the coordinate carrier is empty. -/
theorem kernelInclusion_injective (e : Exponent ρ) (j : Fin d) :
    Function.Injective (S.kernelInclusion e j) := by
  intro F G h
  apply Subtype.ext
  exact congrArg (fun H : S.Kernel e ↦ H.val) h
/-- Old-kernel vectors lie in the new kernel exactly when degree one vanishes. -/
theorem range_kernelInclusion_eq_ker_kernelStepCoeff (e : Exponent ρ) (j : Fin d) :
    LinearMap.range (S.kernelInclusion e j) = LinearMap.ker (S.kernelStepCoeff e j) := by
  ext F
  constructor
  · rintro ⟨G, rfl⟩
    rw [LinearMap.mem_ker]
    change S.coeff e G.val j 1 = 0
    rw [← constantCoeff_principalMap_addRow S e j G.val, G.property, map_zero]
  · intro hF
    rw [LinearMap.mem_ker] at hF
    refine ⟨⟨F.val, ?_⟩, ?_⟩
    · change S.principalMap (e.addRow j) F.val = 0
      rw [principalMap_addRow S e j F.val, F.property, map_zero, zero_add,
        show S.coeff e F.val j 1 = 0 from hF, map_zero]
    · rfl
/-- The connecting map inserts one constant row modulo the new principal-map range. -/
def connectingMap (e : Exponent ρ) (j : Fin d) : ℂ →ₗ[ℂ] S.Cokernel (e.addRow j) :=
  (LinearMap.range (S.principalMap (e.addRow j))).mkQ.comp (constantRow j)
/-- A scalar constant vanishes exactly when supplied by an old-kernel degree-one coefficient. -/
theorem range_kernelStepCoeff_eq_ker_connectingMap (e : Exponent ρ) (j : Fin d) :
    LinearMap.range (S.kernelStepCoeff e j) = LinearMap.ker (S.connectingMap e j) := by
  ext c
  constructor
  · rintro ⟨F, rfl⟩
    rw [LinearMap.mem_ker]
    change (LinearMap.range (S.principalMap (e.addRow j))).mkQ
      (constantRow j (S.coeff e F.val j 1)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    refine ⟨F.val, ?_⟩
    simpa [F.property] using principalMap_addRow S e j F.val
  · intro hc
    rw [LinearMap.mem_ker] at hc
    change (LinearMap.range (S.principalMap (e.addRow j))).mkQ
      (constantRow j c) = 0 at hc
    have hmem : constantRow j c ∈ LinearMap.range (S.principalMap (e.addRow j)) := by
      have hker : constantRow j c ∈
          LinearMap.ker (LinearMap.range (S.principalMap (e.addRow j))).mkQ := by
        rw [LinearMap.mem_ker]
        exact hc
      simpa only [Submodule.ker_mkQ] using hker
    obtain ⟨F, hF⟩ := hmem
    refine ⟨⟨F, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      change S.principalMap e F = 0
      rw [← lowerRow_principalMap_addRow S e j F, hF, lowerRow_constantRow]
    · change S.coeff e F j 1 = c
      rw [← constantCoeff_principalMap_addRow S e j F, hF,
        constantCoeff_constantRow]
/-- Lowering sends the new principal-map range into the old principal-map range. -/
theorem range_principalMap_addRow_le_comap (e : Exponent ρ) (j : Fin d) :
    LinearMap.range (S.principalMap (e.addRow j)) ≤
      (LinearMap.range (S.principalMap e)).comap (lowerRow j) := by
  intro p hp
  obtain ⟨F, rfl⟩ := hp
  change lowerRow j (S.principalMap (e.addRow j) F) ∈
    LinearMap.range (S.principalMap e)
  rw [lowerRow_principalMap_addRow S e j F]
  exact ⟨F, rfl⟩
/-- Lowering principal parts descends from the new cokernel to the old cokernel. -/
def cokernelLower (e : Exponent ρ) (j : Fin d) :
    S.Cokernel (e.addRow j) →ₗ[ℂ] S.Cokernel e :=
  (LinearMap.range (S.principalMap (e.addRow j))).mapQ
    (LinearMap.range (S.principalMap e)) (lowerRow j)
      (range_principalMap_addRow_le_comap S e j)
/-- The terminal cokernel map in the one-row sequence is surjective. -/
theorem cokernelLower_surjective (e : Exponent ρ) (j : Fin d) :
    Function.Surjective (S.cokernelLower e j) := by
  intro q
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (S.principalMap e)) q
  refine ⟨(LinearMap.range (S.principalMap (e.addRow j))).mkQ (raiseRow j p), ?_⟩
  change ((LinearMap.range (S.principalMap (e.addRow j))).mapQ
    (LinearMap.range (S.principalMap e)) (lowerRow j) _)
      ((LinearMap.range (S.principalMap (e.addRow j))).mkQ (raiseRow j p)) = _
  calc
    _ = (LinearMap.range (S.principalMap e)).mkQ (lowerRow j (raiseRow j p)) := by
      exact LinearMap.congr_fun (Submodule.mapQ_mkQ (p :=
        LinearMap.range (S.principalMap (e.addRow j))) (q :=
        LinearMap.range (S.principalMap e)) (lowerRow j)
          (h := range_principalMap_addRow_le_comap S e j)) (raiseRow j p)
    _ = _ := by
      apply congrArg (LinearMap.range (S.principalMap e)).mkQ
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (lowerRow_comp_raiseRow j) p
/-- A new obstruction lowers to zero exactly when represented by a scalar constant row. -/
theorem range_connectingMap_eq_ker_cokernelLower (e : Exponent ρ) (j : Fin d) :
    LinearMap.range (S.connectingMap e j) = LinearMap.ker (S.cokernelLower e j) := by
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change (LinearMap.range (S.principalMap e)).mkQ
      (lowerRow j (constantRow j c)) = 0
    rw [lowerRow_constantRow, map_zero]
  · intro hq
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (S.principalMap (e.addRow j))) q
    rw [LinearMap.mem_ker] at hq
    change (LinearMap.range (S.principalMap e)).mkQ (lowerRow j p) = 0 at hq
    have hlower_mem : lowerRow j p ∈ LinearMap.range (S.principalMap e) := by
      have hker : lowerRow j p ∈
          LinearMap.ker (LinearMap.range (S.principalMap e)).mkQ := by
        rw [LinearMap.mem_ker]
        exact hq
      simpa only [Submodule.ker_mkQ] using hker
    obtain ⟨F, hF⟩ := hlower_mem
    let r : PrincipalParts d := p - S.principalMap (e.addRow j) F
    have hr_lower : lowerRow j r = 0 := by
      change lowerRow j (p - S.principalMap (e.addRow j) F) = 0
      rw [map_sub, lowerRow_principalMap_addRow S e j F, hF, sub_self]
    have hr_constant : constantRow j (constantCoeff j r) = r := by
      simpa [hr_lower] using raise_lower_add_constant j r
    refine ⟨constantCoeff j r, ?_⟩
    change (LinearMap.range (S.principalMap (e.addRow j))).mkQ
      (constantRow j (constantCoeff j r)) =
        (LinearMap.range (S.principalMap (e.addRow j))).mkQ p
    rw [hr_constant]
    change (LinearMap.range (S.principalMap (e.addRow j))).mkQ
      (p - S.principalMap (e.addRow j) F) = _
    rw [map_sub]
    have hprincipal : (LinearMap.range (S.principalMap (e.addRow j))).mkQ
        (S.principalMap (e.addRow j) F) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨F, rfl⟩
    rw [hprincipal, sub_zero]
/-- The complete one-row six-term exact package attached to an actual exponent shift. -/
structure OneRowExactSequence (e : Exponent ρ) (j : Fin d) : Prop where
  kernelInclusion_injective : Function.Injective (S.kernelInclusion e j)
  exact_at_oldKernel :
    LinearMap.range (S.kernelInclusion e j) = LinearMap.ker (S.kernelStepCoeff e j)
  exact_at_scalar :
    LinearMap.range (S.kernelStepCoeff e j) = LinearMap.ker (S.connectingMap e j)
  exact_at_newCokernel :
    LinearMap.range (S.connectingMap e j) = LinearMap.ker (S.cokernelLower e j)
  cokernelLower_surjective : Function.Surjective (S.cokernelLower e j)
/-- Every actual one-row shift carries the canonical six-term exact sequence. -/
theorem oneRow_exactSequence (e : Exponent ρ) (j : Fin d) :
    S.OneRowExactSequence e j where
  kernelInclusion_injective := kernelInclusion_injective S e j
  exact_at_oldKernel := range_kernelInclusion_eq_ker_kernelStepCoeff S e j
  exact_at_scalar := range_kernelStepCoeff_eq_ker_connectingMap S e j
  exact_at_newCokernel := range_connectingMap_eq_ker_cokernelLower S e j
  cokernelLower_surjective := cokernelLower_surjective S e j
/-- Principal-map surjectivity propagates when the old kernel supplies the exposed scalar. -/
theorem principalMap_addRow_surjective_of_kernelStepCoeff_surjective
    (e : Exponent ρ) (j : Fin d) (hprincipal : Function.Surjective (S.principalMap e))
    (hstep : Function.Surjective (S.kernelStepCoeff e j)) :
    Function.Surjective (S.principalMap (e.addRow j)) := by
  intro p
  obtain ⟨F, hF⟩ := hprincipal (lowerRow j p)
  let r : PrincipalParts d := p - S.principalMap (e.addRow j) F
  have hr_lower : lowerRow j r = 0 := by
    change lowerRow j (p - S.principalMap (e.addRow j) F) = 0
    rw [map_sub, lowerRow_principalMap_addRow S e j F, hF, sub_self]
  have hr_constant : constantRow j (constantCoeff j r) = r := by
    simpa [hr_lower] using raise_lower_add_constant j r
  obtain ⟨K, hK⟩ := hstep (constantCoeff j r)
  refine ⟨F + K.val, ?_⟩
  rw [map_add, principalMap_addRow S e j K.val, K.property, map_zero, zero_add]
  change S.coeff e K.val j 1 = constantCoeff j r at hK
  rw [hK, hr_constant]
  change S.principalMap (e.addRow j) F +
    (p - S.principalMap (e.addRow j) F) = p
  abel
/-- A surjective one-step coefficient map lowers the finite kernel dimension by exactly one. -/
theorem kernel_finrank_addRow_add_one {e : Exponent ρ} (j : Fin d)
    [FiniteDimensional ℂ (S.Kernel e)]
    (hstep : Function.Surjective (S.kernelStepCoeff e j)) :
    Module.finrank ℂ (S.Kernel (e.addRow j)) + 1 = Module.finrank ℂ (S.Kernel e) := by
  let _ : FiniteDimensional ℂ (S.Kernel (e.addRow j)) :=
    FiniteDimensional.of_injective (V := S.Kernel (e.addRow j)) (V₂ := S.Kernel e)
      (S.kernelInclusion e j)
      (S.kernelInclusion_injective e j)
  have hrange : LinearMap.range (S.kernelStepCoeff e j) = ⊤ :=
    LinearMap.range_eq_top.mpr hstep
  calc
    Module.finrank ℂ (S.Kernel (e.addRow j)) + 1 =
        Module.finrank ℂ (LinearMap.range (S.kernelInclusion e j)) +
          Module.finrank ℂ (LinearMap.range (S.kernelStepCoeff e j)) := by
      rw [LinearMap.finrank_range_of_inj (S.kernelInclusion_injective e j), hrange]
      simp
    _ = Module.finrank ℂ (LinearMap.ker (S.kernelStepCoeff e j)) +
          Module.finrank ℂ (LinearMap.range (S.kernelStepCoeff e j)) := by
      rw [S.range_kernelInclusion_eq_ker_kernelStepCoeff e j]
    _ = Module.finrank ℂ (S.Kernel e) := by
      simpa only [add_comm] using
        (LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := S.Kernel e)
          (V₂ := ℂ) (S.kernelStepCoeff e j))
/-- A concrete integer lift between two retained logarithm vectors. -/
structure IntegerGauge (e μ : Exponent ρ) where
  /-- The integer added in each row. -/
  shift : Fin d → ℤ
  /-- The logarithms differ by precisely that integer vector. -/
  value_eq : ∀ j, μ.value j = e.value j + shift j
/-- The canonical integer gauge from an exponent to its explicit integral lift. -/
def IntegerGauge.addInt (e : Exponent ρ) (m : Fin d → ℤ) :
    IntegerGauge e (e.addInt m) where
  shift := m
  value_eq _ := rfl
/-- The number of forward one-entry shifts in a nonnegative integer gauge. -/
@[expose] def IntegerGauge.length {e μ : Exponent ρ} (g : IntegerGauge e μ)
    (_h : ∀ j, 0 ≤ g.shift j) : ℕ :=
  ∑ j, (g.shift j).toNat
/-- A positive native coefficient simultaneously minimal in every row. -/
structure FirstPositive (e : Exponent ρ) (F : S.weakSpace) where
  /-- The first strictly positive Laurent degree. -/
  degree : ℕ
  degree_pos : 0 < degree
  /-- The selected row witnessing nonvanishing at the first degree. -/
  row : Fin d
  nonzero : S.coeff e F row degree ≠ 0
  vanishes_before : ∀ (j : Fin d) (n : ℕ),
    0 < n → n < degree → S.coeff e F j n = 0
/-- Before the first positive degree, coefficients vanish by kernel membership and minimality. -/
theorem FirstPositive.coeff_eq_zero_of_lt {e : Exponent ρ} {F : S.Kernel e}
    (p : S.FirstPositive e F.val) (j : Fin d) (n : ℤ)
    (hn : n < (p.degree : ℤ)) : S.coeff e F.val j n = 0 := by
  by_cases hnpos : 0 < n
  · have hnat : ((n.toNat : ℕ) : ℤ) = n := by omega
    rw [← hnat]
    exact p.vanishes_before j n.toNat (by omega) (by omega)
  · have hnrepr : n = -(((-n).toNat : ℕ) : ℤ) := by omega
    have hkernel := DFunLike.congr_fun (congrFun F.property j) (-n).toNat
    rw [S.principalMap_apply] at hkernel
    rw [hnrepr]
    exact hkernel
/-- The selected gauged Laurent series has order exactly its first positive degree. -/
theorem FirstPositive.orderTop_gaugeFunction {e : Exponent ρ} {F : S.Kernel e}
    (p : S.FirstPositive e F.val) :
    (UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val p.row)).orderTop =
      (p.degree : ℤ) := by
  apply HahnSeries.orderTop_eq_of_le
  · rw [HahnSeries.mem_support]
    change gaugeCoeff e F.val p.row p.degree ≠ 0
    rw [← S.coeff_eq_native]
    exact p.nonzero
  · intro n hn
    by_contra hdegree
    rw [HahnSeries.mem_support] at hn
    apply hn
    change gaugeCoeff e F.val p.row n = 0
    rw [← S.coeff_eq_native]
    exact p.coeff_eq_zero_of_lt (S := S) p.row n (lt_of_not_ge hdegree)
/-- Every row starts no earlier than the common first positive degree. -/
theorem FirstPositive.le_orderTop_gaugeFunction {e : Exponent ρ} {F : S.Kernel e}
    (p : S.FirstPositive e F.val) (j : Fin d) :
    (p.degree : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val j)).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  change gaugeCoeff e F.val j n = 0
  rw [← S.coeff_eq_native]
  apply p.coeff_eq_zero_of_lt (S := S)
  exact WithTop.coe_lt_coe.mp hn
/-- Multiplying by exactly one fewer power of `j` leaves every row holomorphic at the cusp. -/
theorem FirstPositive.one_le_orderTop_jPow_mul_gauge {e : Exponent ρ}
    {F : S.Kernel e} (p : S.FirstPositive e F.val) (j : Fin d) :
    (1 : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ (p.degree - 1) *
        UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val j)).orderTop := by
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_pow,
    TauCeti.ModularForm.orderTop_laurentQExpansion_j]
  have harith : (1 : ℤ) = -((p.degree - 1 : ℕ) : ℤ) + (p.degree : ℤ) := by
    have := p.degree_pos
    omega
  calc
    (1 : WithTop ℤ) = ((-((p.degree - 1 : ℕ) : ℤ) + (p.degree : ℤ) : ℤ) :
        WithTop ℤ) := congrArg ((↑) : ℤ → WithTop ℤ) harith
    _ = (p.degree - 1) • (-1 : WithTop ℤ) + (p.degree : WithTop ℤ) := by
      norm_num [nsmul_eq_mul]
    _ ≤ (p.degree - 1) • (-1 : WithTop ℤ) +
        (UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val j)).orderTop :=
      add_le_add (le_refl _) (p.le_orderTop_gaugeFunction (S := S) j)
/-- In the selected row the preceding lower bound is exact. -/
theorem FirstPositive.orderTop_jPow_mul_selected {e : Exponent ρ}
    {F : S.Kernel e} (p : S.FirstPositive e F.val) :
    (UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j ^ (p.degree - 1) *
      UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val p.row)).orderTop = 1 := by
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_pow,
    TauCeti.ModularForm.orderTop_laurentQExpansion_j,
    p.orderTop_gaugeFunction (S := S)]
  have harith : -((p.degree - 1 : ℕ) : ℤ) + (p.degree : ℤ) = 1 := by
    have := p.degree_pos
    omega
  norm_num [nsmul_eq_mul]
  simpa using congrArg ((↑) : ℤ → WithTop ℤ) harith
/-- Multiplication by `j^(m-1)` preserves a first-positive old-kernel vector. -/
def FirstPositive.loweredKernel {e : Exponent ρ} {F : S.Kernel e}
    (p : S.FirstPositive e F.val) : S.Kernel e :=
  ⟨S.jPowEnd (p.degree - 1) F.val, by
    apply funext
    intro j
    apply Finsupp.ext
    intro m
    rw [S.principalMap_apply, S.coeff_jPowEnd]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    have hmInt : -((m : ℕ) : ℤ) < 1 :=
      (neg_nonpos.mpr (Int.natCast_nonneg m)).trans_lt Int.zero_lt_one
    have hm : (-((m : ℕ) : ℤ) : WithTop ℤ) < 1 := WithTop.coe_lt_coe.mpr hmInt
    exact hm.trans_le
      (p.one_le_orderTop_jPow_mul_gauge (S := S) j)⟩
/-- In the selected row, the lowered kernel vector has nonzero degree-one coefficient. -/
theorem FirstPositive.loweredKernel_coeff_one_ne_zero {e : Exponent ρ}
    {F : S.Kernel e} (p : S.FirstPositive e F.val) :
    S.coeff e (p.loweredKernel (S := S)).val p.row 1 ≠ 0 := by
  change S.coeff e (S.jPowEnd (p.degree - 1) F.val) p.row 1 ≠ 0
  rw [S.coeff_jPowEnd]
  exact HahnSeries.coeff_orderTop_ne (p.orderTop_jPow_mul_selected (S := S))
/-- A first-positive kernel vector makes the next one-row coefficient map surjective. -/
theorem FirstPositive.kernelStepCoeff_surjective {e : Exponent ρ} {F : S.Kernel e}
    (p : S.FirstPositive e F.val) :
    Function.Surjective (S.kernelStepCoeff e p.row) := by
  intro c
  let K := p.loweredKernel (S := S)
  have hK : S.coeff e K.val p.row 1 ≠ 0 := p.loweredKernel_coeff_one_ne_zero (S := S)
  refine ⟨(c / S.coeff e K.val p.row 1) • K, ?_⟩
  rw [map_smul]
  change c / S.coeff e K.val p.row 1 * S.coeff e K.val p.row 1 = c
  exact div_mul_cancel₀ c hK
/-- Every nonzero old-kernel function has a nonzero positive native coefficient. -/
theorem exists_positive_coeff_of_ne_zero {e : Exponent ρ} {F : S.Kernel e}
    (hF : F ≠ 0) : ∃ (j : Fin d) (n : ℕ), 0 < n ∧ S.coeff e F.val j n ≠ 0 := by
  by_contra hpositive
  push Not at hpositive
  have hcoeff (j : Fin d) (n : ℤ) : S.coeff e F.val j n = 0 := by
    by_cases hn : 0 < n
    · have hnat : ((n.toNat : ℕ) : ℤ) = n := by omega
      rw [← hnat]
      exact hpositive j n.toNat (by omega)
    · have hnrepr : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      have hkernel := DFunLike.congr_fun (congrFun F.property j) (-n).toNat
      rw [S.principalMap_apply] at hkernel
      rw [hnrepr]
      exact hkernel
  apply hF
  apply Subtype.ext
  apply Subtype.ext
  funext τ j
  have hseries : UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F.val j) = 0 := by
    ext n
    change gaugeCoeff e F.val j n = 0
    rw [← S.coeff_eq_native]
    exact hcoeff j n
  have hgauge := gaugeFunction_eq_zero_of_laurentQExpansion_eq_zero e
    ((S.exact_weakSpace F.val).mp F.val.property) j hseries
  have hpoint := congrFun hgauge τ
  unfold gaugeFunction at hpoint
  exact (mul_eq_zero.mp hpoint).resolve_left (Complex.exp_ne_zero _)
/-- The least positive coefficient of a nonzero actual kernel function, chosen across all rows. -/
noncomputable def firstPositiveOfNeZero {e : Exponent ρ} (F : S.Kernel e) (hF : F ≠ 0) :
    S.FirstPositive e F.val := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ j : Fin d, S.coeff e F.val j n ≠ 0 := by
    obtain ⟨j, n, hn, hj⟩ := S.exists_positive_coeff_of_ne_zero hF
    exact ⟨n, hn, j, hj⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  let j := Classical.choose hn.2
  have hj := Classical.choose_spec hn.2
  refine ⟨n, hn.1, j, hj, ?_⟩
  intro i m hm hmn
  by_contra him
  exact (not_le_of_gt hmn) (Nat.find_min' hex ⟨hm, i, him⟩)
/-- The two independent analytic inputs of the conditional chosen-exponent theorem. -/
structure ConditionalInputs (η : Exponent ρ) where
  /-- The initial actual degree-zero-inclusive principal map is surjective. -/
  initial_surjective : Function.Surjective (S.principalMap η)
  /-- A real threshold at which all compatible exponent maps are injective. -/
  highDecayBound : ℝ
  /-- High real parts imply injectivity; this remains independent of initial surjectivity. -/
  high_decay_injective : ∀ μ : Exponent ρ,
    (∀ j, highDecayBound ≤ (μ.value j).re) → Function.Injective (S.principalMap μ)
/-- A rowwise natural shift large enough to cross the supplied high-decay threshold. -/
noncomputable def ConditionalInputs.highCutoff {e : Exponent ρ}
    (I : S.ConditionalInputs e) (μ : Exponent ρ) (j : Fin d) : ℕ :=
  Classical.choose (exists_nat_ge (I.highDecayBound - (μ.value j).re))
/-- The selected high cutoff satisfies its defining Archimedean bound. -/
theorem ConditionalInputs.highCutoff_spec {e : Exponent ρ}
    (I : S.ConditionalInputs e) (μ : Exponent ρ) (j : Fin d) :
    I.highDecayBound - (μ.value j).re ≤ (I.highCutoff (S := S) μ j : ℝ) :=
  Classical.choose_spec (exists_nat_ge (I.highDecayBound - (μ.value j).re))
/-- Shifting by the high cutoff places every logarithm beyond the injectivity threshold. -/
theorem ConditionalInputs.highCutoff_addInt {e : Exponent ρ}
    (I : S.ConditionalInputs e) (μ : Exponent ρ) (j : Fin d) :
    I.highDecayBound ≤
      ((μ.addInt fun i ↦ (I.highCutoff (S := S) μ i : ℤ)).value j).re := by
  change I.highDecayBound ≤ (μ.value j + (I.highCutoff (S := S) μ j : ℤ)).re
  norm_num
  linarith [I.highCutoff_spec (S := S) μ j]
/-- High-decay injectivity makes the finite shifted window separate the old kernel. -/
theorem shiftedKernelJet_injective {e : Exponent ρ} (I : S.ConditionalInputs e)
    (μ : Exponent ρ) :
    Function.Injective (S.shiftedKernelJet μ (I.highCutoff (S := S) μ)) := by
  intro F G hFG
  apply Subtype.ext
  apply I.high_decay_injective
    (μ.addInt fun j ↦ (I.highCutoff (S := S) μ j : ℤ))
      (I.highCutoff_addInt (S := S) μ)
  apply funext
  intro j
  apply Finsupp.ext
  intro m
  rw [S.principalMap_apply, S.principalMap_apply, S.coeff_addInt, S.coeff_addInt]
  by_cases hm : m < I.highCutoff (S := S) μ j
  · exact congrFun hFG ⟨j, ⟨m, hm⟩⟩
  · have hindex : -((m : ℕ) : ℤ) + (I.highCutoff (S := S) μ j : ℤ) =
        -(((m - I.highCutoff (S := S) μ j : ℕ) : ℤ)) := by
      omega
    rw [hindex]
    have hFzero := DFunLike.congr_fun (congrFun F.property j)
      (m - I.highCutoff (S := S) μ j)
    have hGzero := DFunLike.congr_fun (congrFun G.property j)
      (m - I.highCutoff (S := S) μ j)
    rw [S.principalMap_apply] at hFzero hGzero
    simpa using hFzero.trans hGzero.symm
/-- Every actual kernel embeds into a finite window and is finite-dimensional. -/
theorem kernel_finiteDimensional {e : Exponent ρ} (I : S.ConditionalInputs e)
    (μ : Exponent ρ) : FiniteDimensional ℂ (S.Kernel μ) :=
  FiniteDimensional.of_injective
    (S.shiftedKernelJet μ (I.highCutoff (S := S) μ))
    (S.shiftedKernelJet_injective I μ)
/-- A positive-dimensional surjective stage admits a row shift with exact dimension drop. -/
theorem exists_surjective_addRow_finrank_drop {e : Exponent ρ}
    [FiniteDimensional ℂ (S.Kernel e)] (hsurj : Function.Surjective (S.principalMap e))
    (hpos : 0 < Module.finrank ℂ (S.Kernel e)) :
    ∃ j : Fin d, Function.Surjective (S.principalMap (e.addRow j)) ∧
      Module.finrank ℂ (S.Kernel (e.addRow j)) + 1 = Module.finrank ℂ (S.Kernel e) := by
  obtain ⟨F, hF⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := S.Kernel e)).mp hpos
  let p := S.firstPositiveOfNeZero F hF
  have hstep := p.kernelStepCoeff_surjective (S := S)
  exact ⟨p.row, S.principalMap_addRow_surjective_of_kernelStepCoeff_surjective
    e p.row hsurj hstep, S.kernel_finrank_addRow_add_one p.row hstep⟩
end ActualPrincipalFamily
end TauCeti.ModularForm.VectorValued
