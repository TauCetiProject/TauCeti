/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.ModularForms.VectorValued.Representation
public import TauCeti.NumberTheory.Modular.PrimitiveBottomRow
public import TauCeti.NumberTheory.Modular.Reduction
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Estimates for high-weight vector-valued Poincare series

This file supplies the representation-theoretic and lattice estimates used by the
Knopp--Mason high-weight existence theorem in `PoincareExistence.Basic`: a translation
eigenbasis with normalized exponents in `[0, 1)`, polynomial growth of the representation along
primitive bottom rows, and the elementary exponential seeds.  The output weight is part of the
construction: the result does not assert existence at a prescribed low weight.

For the original construction, see Marvin Knopp and Geoffrey Mason,
*Logarithmic vector-valued modular forms*, [arXiv:0910.3976v1](https://arxiv.org/abs/0910.3976v1),
§§3.1–3.4, Theorems 3.3 and 3.10–3.11.
-/

public noncomputable section

open Complex FixedDetMatrix Matrix Matrix.SpecialLinearGroup MatrixGroups ModularGroup
  UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti

/-- The representation norm is submultiplicative when read as continuous linear maps. -/
theorem representation_opNorm_mul_le {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (g h : SL(2, ℤ)) :
    ‖(ρ (g * h)).toContinuousLinearMap‖ ≤
      ‖(ρ g).toContinuousLinearMap‖ * ‖(ρ h).toContinuousLinearMap‖ := by
  rw [map_mul, Module.End.mul_eq_comp, LinearMap.toContinuousLinearMap_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Inverses of alternating modular words obey the same kind of exponential block bound. -/
theorem TranslationEigenbasis.exists_opNorm_modularBlockWord_inv_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ns : List ℤ,
      ‖(ρ (modularBlockWord ns)⁻¹).toContinuousLinearMap‖ ≤ B ^ ns.length := by
  obtain ⟨C, _, hT⟩ := E.exists_opNorm_map_zpow_le
  let B := max 1 (C * ‖(ρ S⁻¹).toContinuousLinearMap‖)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B, hB, ?_⟩
  intro ns
  induction ns with
  | nil =>
      rw [List.length_nil, pow_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simp
  | cons n ns ih =>
      have hblock : ‖(ρ (S * T ^ n)⁻¹).toContinuousLinearMap‖ ≤
          C * ‖(ρ S⁻¹).toContinuousLinearMap‖ := by
        rw [_root_.mul_inv_rev, ← _root_.zpow_neg]
        exact (representation_opNorm_mul_le ρ (T ^ (-n)) S⁻¹).trans
          (mul_le_mul_of_nonneg_right (hT (-n)) (norm_nonneg _))
      calc
        ‖(ρ (modularBlockWord (n :: ns))⁻¹).toContinuousLinearMap‖ ≤
            ‖(ρ (modularBlockWord ns)⁻¹).toContinuousLinearMap‖ *
              ‖(ρ (S * T ^ n)⁻¹).toContinuousLinearMap‖ := by
                simpa only [modularBlockWord_cons, _root_.mul_inv_rev] using
                  representation_opNorm_mul_le ρ
                  (modularBlockWord ns)⁻¹ (S * T ^ n)⁻¹
        _ ≤ B ^ ns.length * (C * ‖(ρ S⁻¹).toContinuousLinearMap‖) :=
          mul_le_mul ih hblock (norm_nonneg _) (pow_nonneg hB0 _)
        _ ≤ B ^ ns.length * B :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hB0 _)
        _ = B ^ (n :: ns).length := by simp [pow_succ]

/-- Terminal Euclidean factors have uniformly bounded representation norm. -/
theorem TranslationEigenbasis.exists_opNorm_terminal_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : SL(2, ℤ), g 1 0 = 0 →
      ‖(ρ g).toContinuousLinearMap‖ ≤ C := by
  obtain ⟨CT, hCT, hT⟩ := E.exists_opNorm_map_zpow_le
  let C := max CT (‖(ρ (-1)).toContinuousLinearMap‖ * CT)
  refine ⟨C, hCT.trans (le_max_left _ _), ?_⟩
  intro g hg
  rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hg with h | h
  · rw [h]
    exact (hT _).trans (le_max_left _ _)
  · rw [h, neg_eq_neg_one_mul]
    exact (representation_opNorm_mul_le ρ (-1) _).trans
      ((mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)).trans (le_max_right _ _))

/-- The representation norm has polynomial growth in the lower-left entry. -/
theorem TranslationEigenbasis.exists_opNorm_polynomial_lowerLeft_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ A : SL(2, ℤ),
      ‖(ρ A).toContinuousLinearMap‖ ≤
        C * ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m := by
  obtain ⟨B, hB, hword⟩ := E.exists_opNorm_modularBlockWord_inv_le
  obtain ⟨m, hpoly⟩ := exists_pow_modularEuclidQuotients_length_le B hB
  obtain ⟨C, hC, hterminal⟩ := E.exists_opNorm_terminal_le
  refine ⟨m, C, hC, fun A ↦ ?_⟩
  let qs := modularEuclidQuotients A
  let R := fixedDetOneToSL (modularEuclidReduced A)
  have hw : ‖(ρ (modularBlockWord qs.reverse)⁻¹).toContinuousLinearMap‖ ≤
      B ^ qs.length := by
    simpa [qs] using hword qs.reverse
  have hR : R 1 0 = 0 := by
    simpa only [R, fixedDetOneToSL_apply] using modularEuclidReduced_lowerLeft_eq_zero A
  have ht : ‖(ρ R).toContinuousLinearMap‖ ≤ C := hterminal R hR
  have hp : B ^ qs.length ≤
      ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m := by
    simpa [qs] using hpoly A
  calc
    ‖(ρ A).toContinuousLinearMap‖ =
        ‖(ρ ((modularBlockWord qs.reverse)⁻¹ * R)).toContinuousLinearMap‖ := by
      rw [eq_blockWord_inv_mul_modularEuclidReduced A]
    _ ≤ ‖(ρ (modularBlockWord qs.reverse)⁻¹).toContinuousLinearMap‖ *
        ‖(ρ R).toContinuousLinearMap‖ :=
      representation_opNorm_mul_le ρ _ _
    _ ≤ B ^ qs.length * C := mul_le_mul hw ht (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ ≤ ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m * C :=
      mul_le_mul_of_nonneg_right hp hC
    _ = C * ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m := mul_comm _ _

/-- Canonical integral offsets make every frequency nonnegative and separate coordinates into
disjoint intervals of width one. -/
noncomputable def TranslationEigenbasis.canonicalOffset {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) : ℤ :=
  ⌈-E.shift j⌉ + 2 * ((j : ℕ) : ℤ)

/-- The canonical offset consists of ceiling-normalization and the integer frequency spacing. -/
theorem TranslationEigenbasis.canonicalOffset_eq {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    E.canonicalOffset j = ⌈-E.shift j⌉ + 2 * ((j : ℕ) : ℤ) := by rfl

/-- The effective frequency after applying the canonical integral offset. -/
noncomputable def TranslationEigenbasis.canonicalFrequency {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) : ℝ :=
  E.shift j + (E.canonicalOffset j : ℝ)

/-- The canonical frequency is the normalized shift plus the canonical offset. -/
theorem TranslationEigenbasis.canonicalFrequency_eq {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    E.canonicalFrequency j = E.shift j + (E.canonicalOffset j : ℝ) := by rfl

/-- Every canonically shifted translation frequency is nonnegative. -/
theorem TranslationEigenbasis.shift_add_canonicalOffset_nonneg {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    0 ≤ E.shift j + (E.canonicalOffset j : ℝ) := by
  have hceil : -E.shift j ≤ (⌈-E.shift j⌉ : ℤ) := Int.le_ceil _
  rw [canonicalOffset, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have hj : 0 ≤ ((j : ℕ) : ℝ) := by positivity
  linarith [hj]

/-- The canonical frequency for coordinate `j` lies at or above `2j`. -/
theorem TranslationEigenbasis.two_mul_le_canonicalFrequency {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    2 * (j : ℕ) ≤ E.canonicalFrequency j := by
  have hceil : -E.shift j ≤ (⌈-E.shift j⌉ : ℤ) := Int.le_ceil _
  simp only [canonicalFrequency, canonicalOffset, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  linarith

/-- The canonical frequency for coordinate `j` is strictly below `2j+1`. -/
theorem TranslationEigenbasis.canonicalFrequency_lt_two_mul_add_one {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    E.canonicalFrequency j < 2 * (j : ℕ) + 1 := by
  have hceil : ((⌈-E.shift j⌉ : ℤ) : ℝ) < -E.shift j + 1 :=
    Int.ceil_lt_add_one _
  simp only [canonicalFrequency, canonicalOffset, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  linarith

/-- Canonical frequencies are strictly increasing, so repeated translation eigenvalues still
produce distinct leading frequencies. -/
theorem TranslationEigenbasis.canonicalFrequency_strictMono {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    StrictMono E.canonicalFrequency := by
  intro i j hij
  have hsep : 2 * (i : ℕ) + 1 ≤ 2 * (j : ℕ) := by omega
  have hsepR : 2 * ((i : ℕ) : ℝ) + 1 ≤ 2 * ((j : ℕ) : ℝ) := by
    exact_mod_cast hsep
  exact (E.canonicalFrequency_lt_two_mul_add_one i).trans_le
    (hsepR.trans (E.two_mul_le_canonicalFrequency j))

/-- The positive real base obtained by sampling a canonical seed one unit up the imaginary
axis. -/
noncomputable def TranslationEigenbasis.canonicalCuspBase {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) : ℂ :=
  Complex.exp ((-2 * Real.pi * E.canonicalFrequency j : ℝ) : ℂ)

/-- The canonical cusp base is the real exponential of the negative scaled frequency. -/
theorem TranslationEigenbasis.canonicalCuspBase_eq {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    E.canonicalCuspBase j = Complex.exp ((-2 * Real.pi * E.canonicalFrequency j : ℝ) : ℂ) :=
  by rfl

/-- Strict frequency separation gives distinct positive cusp bases. -/
theorem TranslationEigenbasis.canonicalCuspBase_injective {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    Function.Injective E.canonicalCuspBase := by
  intro i j hij
  have hreal : Real.exp (-2 * Real.pi * E.canonicalFrequency i) =
      Real.exp (-2 * Real.pi * E.canonicalFrequency j) := by
    simpa only [E.canonicalCuspBase_eq, Complex.exp_ofReal_re] using congrArg Complex.re hij
  have hfreq : E.canonicalFrequency i = E.canonicalFrequency j := by
    have harg := Real.exp_injective hreal
    nlinarith [Real.pi_pos]
  exact E.canonicalFrequency_strictMono.injective hfreq

/-- The imaginary-sample matrix with every exponent shifted by two is a row-scaled Vandermonde
matrix of the separated scalar exponentials, hence nonsingular. -/
theorem TranslationEigenbasis.det_canonicalCuspBase_add_two_pow_ne_zero {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    Matrix.det (fun i j : Fin d ↦ E.canonicalCuspBase i ^ ((j : ℕ) + 2)) ≠ 0 := by
  let q : Fin d → ℂ := E.canonicalCuspBase
  have hV : Matrix.det (Matrix.vandermonde q) ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr E.canonicalCuspBase_injective
  have hD : Matrix.det (Matrix.diagonal fun i ↦ q i ^ 2) ≠ 0 := by
    simp only [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _)
  have hfactor : (fun i j : Fin d ↦ q i ^ ((j : ℕ) + 2)) =
      Matrix.diagonal (fun i ↦ q i ^ 2) * Matrix.vandermonde q := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_add, mul_comm]
  rw [hfactor, Matrix.det_mul]
  exact mul_ne_zero hD hV

/-- The `j`th fixed sampling point on the positive imaginary axis. -/
noncomputable def canonicalCuspSample {d : ℕ} (j : Fin d) : ℍ :=
  ⟨(((j : ℕ) + 2 : ℝ) : ℂ) * Complex.I, by
    have hj : 0 < ((j : ℕ) + 2 : ℝ) := by positivity
    simpa only [mul_im, ofReal_re, Complex.I_im, mul_one, ofReal_im, Complex.I_re, zero_mul,
      add_zero] using hj⟩

@[simp]
theorem canonicalCuspSample_im {d : ℕ} (j : Fin d) :
    (canonicalCuspSample j).im = (j : ℕ) + 2 := by
  simp [canonicalCuspSample, mul_im]

theorem canonicalCuspSample_coe {d : ℕ} (j : Fin d) :
    (canonicalCuspSample j : ℂ) = (((j : ℕ) + 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- A polynomial bound on the operator norm of the representation evaluated at each inverse
primitive-row completion. The integral exponent can be absorbed into the weight. -/
def HasPolynomialCompletionGrowth {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (m : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ cd : PrimitiveBottomRow,
    ‖(ρ cd.completion⁻¹).toContinuousLinearMap‖ ≤ C * ‖cd.val‖ ^ m

/-- The completion-growth bound consists of a nonnegative constant and one operator-norm
inequality per row. -/
theorem hasPolynomialCompletionGrowth_iff {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (m : ℕ) (C : ℝ) :
    HasPolynomialCompletionGrowth ρ m C ↔
      0 ≤ C ∧ ∀ cd : PrimitiveBottomRow,
        ‖(ρ cd.completion⁻¹).toContinuousLinearMap‖ ≤ C * ‖cd.val‖ ^ m :=
  Iff.rfl

/-- Semisimple unit-circle translation spectrum bounds the operator norm of the representation
at each inverse primitive-row completion by a polynomial in the row norm. -/
theorem TranslationEigenbasis.exists_polynomialCompletionGrowth {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ m : ℕ, ∃ C : ℝ, HasPolynomialCompletionGrowth ρ m C := by
  obtain ⟨m, C, hC, hbound⟩ := E.exists_opNorm_polynomial_lowerLeft_le
  refine ⟨m, C * 2 ^ m, mul_nonneg hC (pow_nonneg (by norm_num) _), ?_⟩
  intro cd
  have hcoord : ((Int.natAbs (cd.val 0) : ℕ) : ℝ) ≤ ‖cd.val‖ := by
    have h := norm_le_pi_norm cd.val (0 : Fin 2)
    rw [Int.norm_eq_abs] at h
    calc
      ((Int.natAbs (cd.val 0) : ℕ) : ℝ) = ((|cd.val 0| : ℤ) : ℝ) := Nat.cast_natAbs _
      _ = |((cd.val 0 : ℤ) : ℝ)| := Int.cast_abs
      _ ≤ ‖cd.val‖ := h
  have hnorm_one : (1 : ℝ) ≤ ‖cd.val‖ := one_le_pi_norm_iff_ne_zero.mpr cd.property.ne_zero
  have hbase :
      ((max 1 (2 * Int.natAbs (cd.completion⁻¹ 1 0)) : ℕ) : ℝ) ≤
        2 * ‖cd.val‖ := by
    rw [Matrix.SpecialLinearGroup.inv_apply_one_zero, cd.completion_apply_one_zero,
      Int.natAbs_neg, Nat.cast_max,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    exact max_le (by linarith) (mul_le_mul_of_nonneg_left hcoord (by norm_num))
  calc
    ‖(ρ cd.completion⁻¹).toContinuousLinearMap‖ ≤
        C * ((max 1 (2 * Int.natAbs (cd.completion⁻¹ 1 0)) : ℕ) : ℝ) ^ m :=
      hbound cd.completion⁻¹
    _ ≤ C * (2 * ‖cd.val‖) ^ m := by gcongr
    _ = (C * 2 ^ m) * ‖cd.val‖ ^ m := by rw [mul_pow]; ring

/-- At every canonical sampling point above height one, every nonhorizontal primitive row has
automorphy denominator of norm strictly greater than one. -/
theorem PrimitiveBottomRow.one_lt_norm_denom_completion_canonicalCuspSample {d : ℕ}
    (cd : PrimitiveBottomRow) (hc : cd.val 0 ≠ 0) (j : Fin d) :
    1 < ‖denom cd.completion (canonicalCuspSample j)‖ := by
  rw [← Complex.one_lt_normSq_iff]
  have hsq := UpperHalfPlane.c_mul_im_sq_le_normSq_denom
    (cd.completion : GL (Fin 2) ℝ) (canonicalCuspSample j)
  have hcabs : (1 : ℝ) ≤ |(cd.val 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hj : (2 : ℝ) ≤ (canonicalCuspSample j).im := by
    simp [canonicalCuspSample]
  have hprod : (2 : ℝ) ≤ |(cd.val 0 : ℝ)| * (canonicalCuspSample j).im := by
    simpa using mul_le_mul hcabs hj (by norm_num) (abs_nonneg _)
  have hbound : ((cd.val 0 : ℝ) * (canonicalCuspSample j).im) ^ 2 ≤
      Complex.normSq (denom cd.completion (canonicalCuspSample j)) := by
    simpa using hsq
  have habs : (2 : ℝ) ≤ |(cd.val 0 : ℝ) * (canonicalCuspSample j).im| := by
    rwa [abs_mul, abs_of_pos (canonicalCuspSample j).im_pos]
  nlinarith [sq_abs ((cd.val 0 : ℝ) * (canonicalCuspSample j).im)]

/-- Every primitive-row denominator has norm at least one at a canonical sample. -/
theorem PrimitiveBottomRow.one_le_norm_denom_completion_canonicalCuspSample {d : ℕ}
    (cd : PrimitiveBottomRow) (j : Fin d) :
    1 ≤ ‖denom cd.completion (canonicalCuspSample j)‖ := by
  by_cases hc : cd.val 0 = 0
  · rcases cd.eq_one_or_negOne_of_apply_zero hc with rfl | rfl <;>
      simp [PrimitiveBottomRow.denom_completion]
  · exact (cd.one_lt_norm_denom_completion_canonicalCuspSample hc j).le

/-- The elementary exponential seed attached to a translation eigenvector. -/
noncomputable def poincareSeed {d : ℕ} (r : ℝ) (b : Fin d → ℂ) (τ : ℍ) : Fin d → ℂ :=
  Complex.exp (2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) • b

/-- Evaluation of an exponential seed. -/
theorem poincareSeed_apply {d : ℕ} (r : ℝ) (b : Fin d → ℂ) (τ : ℍ) :
    poincareSeed r b τ = Complex.exp (2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) • b :=
  by rfl

/-- Every component of an exponential seed is holomorphic. -/
theorem poincareSeed_component_mdifferentiable {d : ℕ} (r : ℝ) (b : Fin d → ℂ)
    (j : Fin d) : MDiff fun τ ↦ poincareSeed r b τ j := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (2 * Real.pi * (r : ℂ) * z * Complex.I) * b j) := by
    fun_prop
  refine h.differentiableOn.congr ?_
  intro z hz
  simp [poincareSeed, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- A seed with nonnegative frequency has norm at most the norm of its eigenvector. -/
theorem norm_poincareSeed_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (b : Fin d → ℂ) (τ : ℍ) : ‖poincareSeed r b τ‖ ≤ ‖b‖ := by
  unfold poincareSeed
  rw [norm_smul, Complex.norm_exp]
  have hre : (2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I).re =
      -(2 * Real.pi * r * τ.im) := by
    simp [mul_re, mul_im]
  rw [hre]
  have hnonneg : 0 ≤ 2 * Real.pi * r * τ.im := by positivity
  have hnonpos : -(2 * Real.pi * r * τ.im) ≤ 0 := neg_nonpos.mpr hnonneg
  calc
    Real.exp (-(2 * Real.pi * r * τ.im)) * ‖b‖ ≤ 1 * ‖b‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hnonpos) (norm_nonneg b)
    _ = ‖b‖ := one_mul _

end TauCeti
