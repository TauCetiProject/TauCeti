/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.NumberTheory.ModularForms.QExpansion.Derivative
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.RingTheory.HahnSeries.Inverse

/-!
# Weight-two weak forms and their principal parts in level one

This file proves the one-dimensional obstruction for principal parts of scalar weak modular
forms of weight two on the full modular group.  The basic weak form is
`E₄² E₆ / Δ = -D j`; multiplying it by powers of `j` gives a unitriangular family whose
constant Laurent coefficients vanish.

The main results reconstruct and uniquely determine forms from finite negative principal parts in
`eq_weightTwoPrincipalForm` and `existsUnique_isWeakForm_weightTwo_principalPart`. The
constant-term obstruction is characterized by `exists_isWeakForm_weightTwo_principalPart_iff`.
The equivalence `weightTwoPrincipalEquiv` identifies pole-order-at-most-`N` forms with `N`
coefficients, yielding `finrank_weightTwoPoleSpace N = N`. Integral principal data give integral
basis parameters and Laurent coefficients. Together these results classify finite principal parts
of level-one weight-two weak forms.
-/

public noncomputable section

open UpperHalfPlane MatrixGroups Filter Topology Function
open scoped Manifold ModularForm

namespace TauCeti.ModularForm

/-- The canonical weight-two weak form `E₄² E₆ / Δ`. -/
def weightTwoSeed : ℍ → ℂ :=
  ⇑(_root_.ModularForm.E₄) ^ 2 * ⇑(_root_.ModularForm.E₆) *
    _root_.ModularForm.discriminant⁻¹

/-- The seed evaluated in Eisenstein series and the discriminant. -/
theorem weightTwoSeed_apply (τ : ℍ) :
    weightTwoSeed τ = _root_.ModularForm.E₄ τ ^ 2 * _root_.ModularForm.E₆ τ /
      _root_.ModularForm.discriminant τ := by
  simp only [weightTwoSeed, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]

/-- The canonical seed is an actual weak modular form of weight two. -/
theorem isWeakForm_weightTwoSeed : IsWeakForm ⊤ 2 weightTwoSeed := by
  have h4 : IsWeakForm ⊤ 4 ⇑(_root_.ModularForm.E₄) :=
    _root_.ModularForm.isWeakForm_levelOne _
  have h6 : IsWeakForm ⊤ 6 ⇑(_root_.ModularForm.E₆) :=
    _root_.ModularForm.isWeakForm_levelOne _
  simpa [weightTwoSeed] using ((h4.pow 2).mul h6).mul isWeakForm_inv_discriminant

/-- The modular invariant, regarded as a function, is an actual weak modular form of weight zero. -/
theorem isWeakForm_j : IsWeakForm ⊤ 0 j := by
  have h4 : IsWeakForm ⊤ 4 ⇑(_root_.ModularForm.E₄) :=
    _root_.ModularForm.isWeakForm_levelOne _
  have h := (h4.pow 3).mul isWeakForm_inv_discriminant
  have hj : j = ⇑(_root_.ModularForm.E₄) ^ 3 *
      _root_.ModularForm.discriminant⁻¹ := by
    funext τ
    simp only [j_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
  rw [hj]
  simpa using h

/-- The `r`-th canonical weight-two weak form, with leading term `q⁻ʳ⁻¹`. -/
def weightTwoBasis (r : ℕ) : ℍ → ℂ := weightTwoSeed * j ^ r

/-- The zeroth canonical basis element is the seed. -/
@[simp] theorem weightTwoBasis_zero : weightTwoBasis 0 = weightTwoSeed := by
  simp [weightTwoBasis]

/-- The next canonical basis element is obtained by multiplication by `j`. -/
theorem weightTwoBasis_succ (r : ℕ) : weightTwoBasis (r + 1) = weightTwoBasis r * j := by
  simp [weightTwoBasis, pow_succ, mul_assoc]

/-- Every member of the canonical family is an actual weak modular form of weight two. -/
theorem isWeakForm_weightTwoBasis (r : ℕ) : IsWeakForm ⊤ 2 (weightTwoBasis r) := by
  simpa [weightTwoBasis] using isWeakForm_weightTwoSeed.mul (isWeakForm_j.pow r)

private theorem meromorphicAt_cuspFunction_weightTwoBasis (r : ℕ) :
    MeromorphicAt (cuspFunction 1 (weightTwoBasis r)) 0 := by
  simpa using (isWeakForm_weightTwoBasis r).meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))

private theorem meromorphicAt_cuspFunction_weightTwoSeed :
    MeromorphicAt (cuspFunction 1 weightTwoSeed) 0 := by
  simpa only [weightTwoBasis_zero] using meromorphicAt_cuspFunction_weightTwoBasis 0

/-- The elementary identity `D j = -E₄² E₆ / Δ`. -/
theorem normalizedDerivOfComplex_j :
    Derivative.normalizedDerivOfComplex j = -weightTwoSeed := by
  have hjΔ : j * _root_.ModularForm.discriminant =
      ⇑(_root_.ModularForm.E₄) ^ 3 := by
    funext τ
    simp [j_apply, _root_.ModularForm.discriminant_ne_zero]
  have hD := congrArg Derivative.normalizedDerivOfComplex hjΔ
  rw [Derivative.normalizedDerivOfComplex_mul j _root_.ModularForm.discriminant
      j_mdifferentiable
      CuspForm.discriminant.holo',
    Derivative.normalizedDerivOfComplex_pow ⇑(_root_.ModularForm.E₄) 3
      (ModularFormClass.holo _root_.ModularForm.E₄),
    _root_.ModularForm.normalizedDerivOfComplex_discriminant,
    Derivative.normalizedDerivOfComplex_E₄] at hD
  funext τ
  have hDτ := congrFun hD τ
  have hjΔτ := congrFun hjΔ τ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply,
    Pi.neg_apply, Pi.natCast_apply] at hDτ ⊢
  simp only [Pi.mul_apply, Pi.pow_apply] at hjΔτ
  norm_num at hDτ
  rw [weightTwoSeed]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
  field_simp [_root_.ModularForm.discriminant_ne_zero τ]
  linear_combination hDτ - EisensteinSeries.E2 τ * hjΔτ

/-- The normalized derivative of `j ^ (r + 1)` is `-(r + 1)` times the `r`-th canonical basis
element. -/
theorem normalizedDerivOfComplex_j_pow (r : ℕ) :
    Derivative.normalizedDerivOfComplex (j ^ (r + 1)) =
      (-((r + 1 : ℕ) : ℂ)) • weightTwoBasis r := by
  rw [Derivative.normalizedDerivOfComplex_pow j (r + 1) j_mdifferentiable,
    normalizedDerivOfComplex_j]
  ext τ
  simp only [weightTwoBasis, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.neg_apply,
    Pi.natCast_apply, Nat.add_sub_cancel]
  push_cast
  ring

/-- Every canonical weight-two basis element has zero constant Laurent coefficient. -/
@[simp] theorem laurentQExpansion_weightTwoBasis_coeff_zero (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff 0 = 0 := by
  have hf : MDiff (j ^ (r + 1)) := j_mdifferentiable.pow (r + 1)
  have hper : Periodic ((j ^ (r + 1)) ∘ ofComplex) 1 := fun z ↦
    congrArg (fun x : ℂ ↦ x ^ (r + 1)) (periodic_j_comp_ofComplex z)
  have hmero : MeromorphicAt (cuspFunction 1 (j ^ (r + 1))) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
      meromorphicAt_cuspFunction_j (r + 1)
  have hzero := TauCeti.UpperHalfPlane.laurentQExpansion_normalizedDerivOfComplex_coeff_zero
    hf hper hmero
  rw [normalizedDerivOfComplex_j_pow,
    TauCeti.UpperHalfPlane.laurentQExpansion_smul
      (meromorphicAt_cuspFunction_weightTwoBasis r)] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)))

private theorem cuspFunction_E₄_zero :
    cuspFunction 1 ⇑(_root_.ModularForm.E₄) 0 = 1 := by
  have h : (qExpansion 1 ⇑(_root_.ModularForm.E₄)).coeff 0 = 1 := by
    simpa using EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨2, rfl⟩
  simpa [_root_.UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using h

private theorem cuspFunction_E₆_zero :
    cuspFunction 1 ⇑(_root_.ModularForm.E₆) 0 = 1 := by
  have h : (qExpansion 1 ⇑(_root_.ModularForm.E₆)).coeff 0 = 1 := by
    simpa using EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨3, rfl⟩
  simpa [_root_.UpperHalfPlane.qExpansion_coeff, iteratedDeriv_zero] using h

private theorem analyticAt_cuspFunction_E₄ :
    AnalyticAt ℂ (cuspFunction 1 _root_.ModularForm.E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL

private theorem analyticAt_cuspFunction_E₆ :
    AnalyticAt ℂ (cuspFunction 1 _root_.ModularForm.E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero _root_.ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL

private theorem analyticAt_cuspFunction_discriminant :
    AnalyticAt ℂ (cuspFunction 1 _root_.ModularForm.discriminant) 0 := by
  simpa only [CuspForm.coe_discriminant] using
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL

private theorem orderTop_laurentQExpansion_E₄ :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₄).orderTop = 0 := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₄,
    PowerSeries.orderTop_coe]
  have horder : (qExpansion 1 _root_.ModularForm.E₄).order = (0 : ENat) :=
    PowerSeries.order_eq_nat.mpr ⟨by
      exact (EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨2, rfl⟩).trans_ne
        one_ne_zero,
      by intro i hi; omega⟩
  rw [horder]
  simp

private theorem orderTop_laurentQExpansion_E₆ :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₆).orderTop = 0 := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt analyticAt_cuspFunction_E₆,
    PowerSeries.orderTop_coe]
  have horder : (qExpansion 1 _root_.ModularForm.E₆).order = (0 : ENat) :=
    PowerSeries.order_eq_nat.mpr ⟨by
      exact (EisensteinSeries.E_qExpansion_coeff_zero (by omega) ⟨3, rfl⟩).trans_ne
        one_ne_zero,
      by intro i hi; omega⟩
  rw [horder]
  simp

private theorem leadingCoeff_laurentQExpansion_E₄ :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₄).leadingCoeff = 1 := by
  have hne : TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₄ ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, orderTop_laurentQExpansion_E₄]
    exact WithTop.coe_ne_top
  have hord : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.E₄).order = 0 := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, orderTop_laurentQExpansion_E₄]
    norm_num
  rw [HahnSeries.leadingCoeff_eq, hord,
    TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt
      analyticAt_cuspFunction_E₄, cuspFunction_E₄_zero]

private theorem leadingCoeff_laurentQExpansion_E₆ :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₆).leadingCoeff = 1 := by
  have hne : TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₆ ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, orderTop_laurentQExpansion_E₆]
    exact WithTop.coe_ne_top
  have hord : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.E₆).order = 0 := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, orderTop_laurentQExpansion_E₆]
    norm_num
  rw [HahnSeries.leadingCoeff_eq, hord,
    TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt
      analyticAt_cuspFunction_E₆, cuspFunction_E₆_zero]

private theorem orderTop_laurentQExpansion_discriminant_inv :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (_root_.ModularForm.discriminant : ℍ → ℂ)⁻¹).orderTop = -1 := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv
    analyticAt_cuspFunction_discriminant.meromorphicAt]
  let s := TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.discriminant
  have hsTop : s.orderTop = ((1 : ℤ) : WithTop ℤ) := by
    simpa [s] using TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow
      (N := 1) 1
  have hsne : s ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, hsTop]
    exact WithTop.coe_ne_top
  have hsord : s.order = (1 : ℤ) := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hsne, hsTop]
  have hinv : s⁻¹ ≠ 0 := inv_ne_zero hsne
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hinv, HahnSeries.order_inv, hsord]
  norm_num

private theorem leadingCoeff_laurentQExpansion_discriminant_inv :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (_root_.ModularForm.discriminant : ℍ → ℂ)⁻¹).leadingCoeff = 1 := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv
    analyticAt_cuspFunction_discriminant.meromorphicAt, HahnSeries.leadingCoeff_inv]
  have htop : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.discriminant).orderTop = ((1 : ℤ) : WithTop ℤ) := by
    simpa using TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow (N := 1) 1
  have hne : TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.discriminant ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, htop]
    exact WithTop.coe_ne_top
  have hord : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.discriminant).order = 1 := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, htop]
  have hcoeff : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.discriminant).coeff ((1 : ℕ) : ℤ) = 1 := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt
      analyticAt_cuspFunction_discriminant]
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    convert TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_self (N := 1) using 1
    norm_num
  have hlead : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      _root_.ModularForm.discriminant).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hord]
    exact hcoeff
  rw [hlead, inv_one]

private theorem laurentQExpansion_weightTwoSeed :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₄ ^ 2 *
        TauCeti.UpperHalfPlane.laurentQExpansion 1 _root_.ModularForm.E₆ *
          (TauCeti.UpperHalfPlane.laurentQExpansion 1
            _root_.ModularForm.discriminant)⁻¹ := by
  rw [weightTwoSeed,
    TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
          analyticAt_cuspFunction_E₄.meromorphicAt 2)
        analyticAt_cuspFunction_E₆.meromorphicAt)
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv
        analyticAt_cuspFunction_discriminant.meromorphicAt),
    TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow
        analyticAt_cuspFunction_E₄.meromorphicAt 2)
      analyticAt_cuspFunction_E₆.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_pow
      analyticAt_cuspFunction_E₄.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_inv
      analyticAt_cuspFunction_discriminant.meromorphicAt]

private theorem orderTop_laurentQExpansion_weightTwoSeed :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).orderTop = -1 := by
  rw [laurentQExpansion_weightTwoSeed, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_mul, HahnSeries.orderTop_pow,
    orderTop_laurentQExpansion_E₄, orderTop_laurentQExpansion_E₆]
  have := orderTop_laurentQExpansion_discriminant_inv
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv
    analyticAt_cuspFunction_discriminant.meromorphicAt] at this
  rw [this]
  norm_num

private theorem leadingCoeff_laurentQExpansion_weightTwoSeed :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).leadingCoeff = 1 := by
  rw [laurentQExpansion_weightTwoSeed, HahnSeries.leadingCoeff_mul,
    HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_pow,
    leadingCoeff_laurentQExpansion_E₄, leadingCoeff_laurentQExpansion_E₆,
    HahnSeries.leadingCoeff_inv]
  have := leadingCoeff_laurentQExpansion_discriminant_inv
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv
    analyticAt_cuspFunction_discriminant.meromorphicAt] at this
  rw [← HahnSeries.leadingCoeff_inv, this]
  norm_num

private theorem laurentQExpansion_weightTwoBasis_eq_seed_mul (r : ℕ) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r) =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed *
        TauCeti.UpperHalfPlane.laurentQExpansion 1 j ^ r := by
  rw [weightTwoBasis, TauCeti.UpperHalfPlane.laurentQExpansion_mul
    meromorphicAt_cuspFunction_weightTwoSeed
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_j r),
    TauCeti.UpperHalfPlane.laurentQExpansion_pow meromorphicAt_cuspFunction_j]

/-- The `r`-th canonical basis element has exact Laurent order `-(r+1)`. -/
@[simp] theorem orderTop_laurentQExpansion_weightTwoBasis (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).orderTop =
      -(r + 1 : ℕ) := by
  rw [laurentQExpansion_weightTwoBasis_eq_seed_mul,
    HahnSeries.orderTop_mul, orderTop_laurentQExpansion_weightTwoSeed,
    HahnSeries.orderTop_pow, orderTop_laurentQExpansion_j]
  norm_num

/-- The leading Laurent coefficient of every canonical basis element is `1`. -/
@[simp] theorem leadingCoeff_laurentQExpansion_weightTwoBasis (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).leadingCoeff = 1 := by
  rw [laurentQExpansion_weightTwoBasis_eq_seed_mul,
    HahnSeries.leadingCoeff_mul, leadingCoeff_laurentQExpansion_weightTwoSeed,
    HahnSeries.leadingCoeff_pow, leadingCoeff_laurentQExpansion_j]
  simp

/-- Coefficients strictly below the leading exponent of a canonical basis element vanish. -/
theorem laurentQExpansion_weightTwoBasis_coeff_eq_zero_of_lt (r : ℕ) {n : ℤ}
    (hn : n < -(r + 1 : ℕ)) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff n = 0 := by
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
    rw [orderTop_laurentQExpansion_weightTwoBasis]
    simpa using (WithTop.coe_lt_coe.mpr hn :
      (n : WithTop ℤ) < ((-(r + 1 : ℕ) : ℤ) : WithTop ℤ)))

/-- The coefficient at the leading exponent of a canonical basis element is `1`. -/
theorem laurentQExpansion_weightTwoBasis_coeff_leading (r : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff
      (-(r + 1 : ℕ)) = 1 := by
  have htop : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoBasis r)).orderTop ≠ ⊤ := by
    rw [orderTop_laurentQExpansion_weightTwoBasis]
    exact WithTop.coe_ne_top
  have h := HahnSeries.coeff_untop_eq_leadingCoeff htop
  have hord : (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoBasis r)).orderTop = ((-(r + 1 : ℕ) : ℤ) : WithTop ℤ) := by
    simp
  simpa only [hord, WithTop.untop_coe,
    leadingCoeff_laurentQExpansion_weightTwoBasis] using h

/-- The finite principal-coefficient matrix of the canonical weight-two family. -/
def weightTwoPrincipalMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i r ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1
    (weightTwoBasis r)).coeff (-(i + 1 : ℕ))

/-- Every matrix entry is the corresponding negative Laurent coefficient of the basis. -/
theorem weightTwoPrincipalMatrix_apply (N : ℕ) (i r : Fin N) :
    weightTwoPrincipalMatrix N i r =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff (-(i + 1 : ℕ)) :=
  (rfl)

/-- The principal-coefficient matrix is upper triangular. -/
theorem weightTwoPrincipalMatrix_isUpperTriangular (N : ℕ) :
    (weightTwoPrincipalMatrix N).IsUpperTriangular := by
  intro i r hri
  -- The Fin strict order is definitionally the order on natural-number values.
  change (r : ℕ) < i at hri
  exact laurentQExpansion_weightTwoBasis_coeff_eq_zero_of_lt r (by
    push_cast
    omega)

@[simp] theorem weightTwoPrincipalMatrix_diag (N : ℕ) (r : Fin N) :
    weightTwoPrincipalMatrix N r r = 1 :=
  laurentQExpansion_weightTwoBasis_coeff_leading r

@[simp] theorem weightTwoPrincipalMatrix_det (N : ℕ) :
    (weightTwoPrincipalMatrix N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (weightTwoPrincipalMatrix_isUpperTriangular N)]
  simp

/-- An `Invertible` structure on the unitriangular principal-coefficient matrix, built from its
unit determinant. -/
@[instance_reducible] noncomputable def weightTwoPrincipalMatrixInvertible (N : ℕ) :
    Invertible (weightTwoPrincipalMatrix N) :=
  Matrix.invertibleOfIsUnitDet (weightTwoPrincipalMatrix N) (by simp)

/-- The explicit inverse-matrix parameters realizing prescribed negative coefficients. -/
noncomputable def weightTwoPrincipalParameters (N : ℕ) (c : Fin N → ℂ) : Fin N → ℂ :=
  ((weightTwoPrincipalMatrix N).toLinearEquiv'
    (weightTwoPrincipalMatrixInvertible N)).symm c

@[simp] theorem weightTwoPrincipalMatrix_mulVec_weightTwoPrincipalParameters
    (N : ℕ) (c : Fin N → ℂ) :
    Matrix.mulVec (weightTwoPrincipalMatrix N) (weightTwoPrincipalParameters N c) = c := by
  calc
    _ = (weightTwoPrincipalMatrix N).toLinearEquiv'
        (weightTwoPrincipalMatrixInvertible N)
          ((weightTwoPrincipalMatrix N).toLinearEquiv'
            (weightTwoPrincipalMatrixInvertible N) |>.symm c) := by
      exact congrArg
        (fun L : Module.End ℂ (Fin N → ℂ) ↦ L (weightTwoPrincipalParameters N c))
        (Matrix.toLinearEquiv'_apply (weightTwoPrincipalMatrix N)
          (weightTwoPrincipalMatrixInvertible N)).symm
    _ = c := LinearEquiv.apply_symm_apply _ c

/-- The actual weight-two weak form realizing a prescribed negative principal part. -/
noncomputable def weightTwoPrincipalForm (N : ℕ) (c : Fin N → ℂ) : ℍ → ℂ :=
  ∑ r, weightTwoPrincipalParameters N c r • weightTwoBasis r

/-- The principal form is the finite combination with its explicit matrix parameters. -/
theorem weightTwoPrincipalForm_eq_sum (N : ℕ) (c : Fin N → ℂ) :
    weightTwoPrincipalForm N c =
      ∑ r, weightTwoPrincipalParameters N c r • weightTwoBasis r := (rfl)

private theorem isWeakForm_sum_weightTwoBasis {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (r : ι → ℕ) : IsWeakForm ⊤ 2 (∑ i ∈ s, a i • weightTwoBasis (r i)) := by
  exact (mem_weakFormCarrier_iff _ _ _).mp
    (Submodule.sum_smul_mem (weakFormCarrier ⊤ 2) a fun i _ ↦
      (mem_weakFormCarrier_iff _ _ _).mpr (isWeakForm_weightTwoBasis (r i)))

/-- The principal-part construction is an actual full-group weak form of weight two. -/
theorem isWeakForm_weightTwoPrincipalForm (N : ℕ) (c : Fin N → ℂ) :
    IsWeakForm ⊤ 2 (weightTwoPrincipalForm N c) := by
  classical
  unfold weightTwoPrincipalForm
  exact isWeakForm_sum_weightTwoBasis Finset.univ (weightTwoPrincipalParameters N c) Fin.val

private theorem meromorphicAt_cuspFunction_weightTwoPrincipalForm
    (N : ℕ) (c : Fin N → ℂ) :
    MeromorphicAt (cuspFunction 1 (weightTwoPrincipalForm N c)) 0 := by
  have hf := isWeakForm_weightTwoPrincipalForm N c
  simpa using hf.meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))

/-- The Laurent expansion of the principal form is its parameter-weighted basis expansion. -/
theorem laurentQExpansion_weightTwoPrincipalForm
    (N : ℕ) (c : Fin N → ℂ) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoPrincipalForm N c) =
      ∑ r, weightTwoPrincipalParameters N c r •
        TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r) := by
  classical
  unfold weightTwoPrincipalForm
  have hmero (s : Finset (Fin N)) : MeromorphicAt
      (cuspFunction 1 (∑ r ∈ s, weightTwoPrincipalParameters N c r • weightTwoBasis r)) 0 := by
    simpa using (isWeakForm_sum_weightTwoBasis s (weightTwoPrincipalParameters N c)
      Fin.val).meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert r t hrt ih =>
      rw [Finset.sum_insert hrt, Finset.sum_insert hrt]
      have hr : MeromorphicAt
          (cuspFunction 1 (weightTwoPrincipalParameters N c r • weightTwoBasis r)) 0 := by
        simpa using ((isWeakForm_weightTwoBasis r).smul
          (weightTwoPrincipalParameters N c r)).meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hr (hmero t),
        TauCeti.UpperHalfPlane.laurentQExpansion_smul
          (meromorphicAt_cuspFunction_weightTwoBasis r), ih]

/-- The constructed weak form has exactly the prescribed negative coefficients. -/
theorem laurentQExpansion_weightTwoPrincipalForm_coeff
    (N : ℕ) (c : Fin N → ℂ) (i : Fin N) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N c)).coeff (-(i + 1 : ℕ)) = c i := by
  rw [laurentQExpansion_weightTwoPrincipalForm]
  have h := congrFun (weightTwoPrincipalMatrix_mulVec_weightTwoPrincipalParameters N c) i
  simpa [Matrix.mulVec, dotProduct, weightTwoPrincipalMatrix,
    HahnSeries.coeff_sum, HahnSeries.coeff_smul, mul_comm] using h

/-- The construction has no Laurent terms below its prescribed pole cutoff. -/
theorem laurentQExpansion_weightTwoPrincipalForm_coeff_eq_zero_of_lt
    (N : ℕ) (c : Fin N → ℂ) {n : ℤ} (hn : n < -N) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N c)).coeff n = 0 := by
  rw [laurentQExpansion_weightTwoPrincipalForm, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [HahnSeries.coeff_smul,
    laurentQExpansion_weightTwoBasis_coeff_eq_zero_of_lt r (by omega), smul_zero]

/-- The constructed weight-two weak form has zero constant Laurent coefficient. -/
@[simp] theorem laurentQExpansion_weightTwoPrincipalForm_coeff_zero
    (N : ℕ) (c : Fin N → ℂ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N c)).coeff 0 = 0 := by
  rw [laurentQExpansion_weightTwoPrincipalForm, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [HahnSeries.coeff_smul, laurentQExpansion_weightTwoBasis_coeff_zero, smul_zero]

private theorem exists_fin_eq_neg_of_neg_le {N : ℕ} {n : ℤ}
    (hN : -N ≤ n) (hn : n < 0) : ∃ i : Fin N, n = -(i + 1 : ℕ) := by
  let i : ℕ := (-n).toNat - 1
  have hi : i < N := by
    dsimp [i]
    omega
  refine ⟨⟨i, hi⟩, ?_⟩
  dsimp [i]
  omega

private theorem eq_zero_of_isWeakForm_orderTop_nonneg {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ 2 f)
    (h0 : 0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop) : f = 0 := by
  have hbdd : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[(2 : ℤ)] g) := by
    intro g
    rw [hf.slash_eq g (Subgroup.mem_top g)]
    have ht := hf.tendsto_slash_atImInfty (1 : SL(2, ℤ)) (by simpa using h0)
    rw [SlashAction.slash_one] at ht
    exact Tendsto.isBigO_one ℝ ht
  obtain ⟨F, hF⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hf, hbdd⟩
  have hmap : Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (⊤ : Subgroup (SL(2, ℤ))) = 𝒮ℒ := Subgroup.map_top _
  let F' : _root_.ModularForm 𝒮ℒ 2 :=
    _root_.ModularForm.mcast rfl F hmap.symm
  have hF' : ⇑F' = f := by simpa [F'] using hF
  have hF0 : F' = 0 := rank_zero_iff_forall_zero.mp
    _root_.ModularForm.levelOne_weight_two_rank_zero F'
  rw [hF0] at hF'
  simpa using hF'.symm

/-- A weight-two weak form with pole order at most `N` is the canonical construction determined
by its `N` negative Laurent coefficients. -/
theorem eq_weightTwoPrincipalForm (N : ℕ) {f : ℍ → ℂ} (hf : IsWeakForm ⊤ 2 f)
    (hN : ((-N : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop) :
    f = weightTwoPrincipalForm N fun i ↦
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ)) := by
  let c : Fin N → ℂ := fun i ↦
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ))
  let g := f - weightTwoPrincipalForm N c
  have hg : IsWeakForm ⊤ 2 g := hf.sub (isWeakForm_weightTwoPrincipalForm N c)
  have hfbelow := HahnSeries.le_orderTop_iff_forall.mp hN
  have hL : TauCeti.UpperHalfPlane.laurentQExpansion 1 g =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 f -
        TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoPrincipalForm N c) := by
    exact TauCeti.UpperHalfPlane.laurentQExpansion_sub
      (by simpa using hf.meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ)))
      (meromorphicAt_cuspFunction_weightTwoPrincipalForm N c)
  have hg0 : 0 ≤ (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    rw [hL, HahnSeries.coeff_sub]
    by_cases hnN : n < -N
    · rw [hfbelow n (WithTop.coe_lt_coe.mpr hnN),
        laurentQExpansion_weightTwoPrincipalForm_coeff_eq_zero_of_lt N c hnN, sub_zero]
    · obtain ⟨i, rfl⟩ := exists_fin_eq_neg_of_neg_le (le_of_not_gt hnN)
        (WithTop.coe_lt_coe.mp hn)
      rw [laurentQExpansion_weightTwoPrincipalForm_coeff]
      simp [c]
  have : g = 0 := eq_zero_of_isWeakForm_orderTop_nonneg hg hg0
  exact sub_eq_zero.mp this

/-- Every actual full-group weak modular form of weight two has zero constant Laurent
coefficient. -/
theorem laurentQExpansion_coeff_zero_of_isWeakForm_weight_two {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ 2 f) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 = 0 := by
  have hm : MeromorphicAt (cuspFunction 1 f) 0 := by
    simpa using hf.meromorphicAt_cuspFunction_slash (1 : SL(2, ℤ))
  obtain ⟨N, hN⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 f
  have horder : ((-N : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop := by
    rwa [TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hm]
  rw [eq_weightTwoPrincipalForm N hf horder]
  exact laurentQExpansion_weightTwoPrincipalForm_coeff_zero _ _

private theorem weightTwoPrincipalForm_orderTop (N : ℕ) (c : Fin N → ℂ) :
    ((-N : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1
        (weightTwoPrincipalForm N c)).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro n hn
  exact laurentQExpansion_weightTwoPrincipalForm_coeff_eq_zero_of_lt N c
    (WithTop.coe_lt_coe.mp hn)

/-- Every prescribed list of `N` negative coefficients is realized by a unique actual
weight-two weak form with pole order at most `N`. -/
theorem existsUnique_isWeakForm_weightTwo_principalPart (N : ℕ) (c : Fin N → ℂ) :
    ∃! f : ℍ → ℂ, IsWeakForm ⊤ 2 f ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop ∧
      ∀ i : Fin N, (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
        (-(i + 1 : ℕ)) = c i := by
  refine ⟨weightTwoPrincipalForm N c,
    ⟨isWeakForm_weightTwoPrincipalForm N c, weightTwoPrincipalForm_orderTop N c,
      laurentQExpansion_weightTwoPrincipalForm_coeff N c⟩, ?_⟩
  rintro f ⟨hf, horder, hcoeff⟩
  calc
    f = weightTwoPrincipalForm N (fun i ↦
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ))) :=
      eq_weightTwoPrincipalForm N hf horder
    _ = weightTwoPrincipalForm N c := by
      congr 1
      funext i
      exact hcoeff i

/-- Data on exponents `[-N,0]` are realizable by an actual weight-two weak form exactly when
the specified constant term is zero. -/
theorem exists_isWeakForm_weightTwo_principalPart_iff (N : ℕ) (c : Fin N → ℂ) (a₀ : ℂ) :
    (∃ f : ℍ → ℂ, IsWeakForm ⊤ 2 f ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop ∧
      (∀ i : Fin N, (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
        (-(i + 1 : ℕ)) = c i) ∧
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff 0 = a₀) ↔ a₀ = 0 := by
  constructor
  · rintro ⟨f, hf, _, _, hzero⟩
    rw [laurentQExpansion_coeff_zero_of_isWeakForm_weight_two hf] at hzero
    exact hzero.symm
  · rintro rfl
    exact ⟨weightTwoPrincipalForm N c, isWeakForm_weightTwoPrincipalForm N c,
      weightTwoPrincipalForm_orderTop N c,
      laurentQExpansion_weightTwoPrincipalForm_coeff N c,
      laurentQExpansion_weightTwoPrincipalForm_coeff_zero N c⟩

/-- At cutoff zero the principal-part construction is the zero function. -/
@[simp] theorem weightTwoPrincipalForm_zero_cutoff (c : Fin 0 → ℂ) :
    weightTwoPrincipalForm 0 c = 0 := by
  simp [weightTwoPrincipalForm]

/-- Zero principal data produce the zero weak form. -/
@[simp] theorem weightTwoPrincipalForm_zero (N : ℕ) :
    weightTwoPrincipalForm N 0 = 0 := by
  symm
  have h := eq_weightTwoPrincipalForm N
    (isWeakForm_zero : IsWeakForm ⊤ 2 (0 : ℍ → ℂ)) (by simp)
  have hc : (fun _ : Fin N ↦ (0 : ℂ)) = (0 : Fin N → ℂ) := rfl
  simpa only [TauCeti.UpperHalfPlane.laurentQExpansion_zero, HahnSeries.coeff_zero, hc] using h

/-- At cutoff one, unit principal data give the canonical seed. -/
theorem weightTwoPrincipalForm_one :
    weightTwoPrincipalForm 1 (fun _ ↦ 1) = weightTwoSeed := by
  have horder : ((-(1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).orderTop := by
    rw [← weightTwoBasis_zero,
      orderTop_laurentQExpansion_weightTwoBasis]
    norm_num
  have h := eq_weightTwoPrincipalForm 1 isWeakForm_weightTwoSeed horder
  calc
    weightTwoPrincipalForm 1 (fun _ ↦ 1) =
        weightTwoPrincipalForm 1 (fun i ↦
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).coeff
            (-(i + 1 : ℕ))) := by
      congr 1
      funext i
      fin_cases i
      simpa only [weightTwoBasis_zero] using
        (laurentQExpansion_weightTwoBasis_coeff_leading 0).symm
    _ = weightTwoSeed := h.symm

/-- The linear construction from principal coefficients to actual functions. -/
noncomputable def weightTwoPrincipalFormLinearMap (N : ℕ) :
    (Fin N → ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun := weightTwoPrincipalForm N
  map_add' c d := by
    funext τ
    simp [weightTwoPrincipalForm, weightTwoPrincipalParameters, map_add,
      Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    funext τ
    simp [weightTwoPrincipalForm, weightTwoPrincipalParameters, map_smul,
      Finset.mul_sum, mul_assoc]

/-- The bundled construction evaluates to the principal-part construction. -/
@[simp] theorem weightTwoPrincipalFormLinearMap_apply (N : ℕ) (c : Fin N → ℂ) :
    weightTwoPrincipalFormLinearMap N c = weightTwoPrincipalForm N c := by
  simp [weightTwoPrincipalFormLinearMap]

/-- The native space of actual level-one weight-two weak forms with pole order at most `N`. -/
def WeightTwoPoleSpace (N : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  LinearMap.range (weightTwoPrincipalFormLinearMap N)

/-- A function lies in `WeightTwoPoleSpace N` iff it is a full-group weight-two weak form with
Laurent order at least `-N`. -/
theorem mem_weightTwoPoleSpace_iff (N : ℕ) (f : ℍ → ℂ) :
    f ∈ WeightTwoPoleSpace N ↔ IsWeakForm ⊤ 2 f ∧
      ((-N : ℤ) : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).orderTop := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [weightTwoPrincipalFormLinearMap_apply]
    exact ⟨isWeakForm_weightTwoPrincipalForm N c, weightTwoPrincipalForm_orderTop N c⟩
  · rintro ⟨hf, horder⟩
    exact ⟨fun i ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff
      (-(i + 1 : ℕ)), (eq_weightTwoPrincipalForm N hf horder).symm⟩

theorem weightTwoPrincipalFormLinearMap_injective (N : ℕ) :
    Function.Injective (weightTwoPrincipalFormLinearMap N) := by
  intro c d h
  simp only [weightTwoPrincipalFormLinearMap_apply] at h
  funext i
  have hi := congrArg (fun f : ℍ → ℂ ↦
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(i + 1 : ℕ))) h
  rw [laurentQExpansion_weightTwoPrincipalForm_coeff,
    laurentQExpansion_weightTwoPrincipalForm_coeff] at hi
  exact hi

/-- Principal coefficients and actual weight-two weak forms of pole order at most `N` are
complex-linearly equivalent. -/
noncomputable def weightTwoPrincipalEquiv (N : ℕ) :
    (Fin N → ℂ) ≃ₗ[ℂ] WeightTwoPoleSpace N :=
  LinearEquiv.ofBijective (weightTwoPrincipalFormLinearMap N).rangeRestrict
    ⟨(fun c d h ↦ weightTwoPrincipalFormLinearMap_injective N
        (congrArg Subtype.val h)), fun f ↦ by
      rcases f.property with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩⟩

/-- The forward equivalence is the principal-part construction as an actual function. -/
@[simp] theorem coe_weightTwoPrincipalEquiv_apply (N : ℕ) (c : Fin N → ℂ) :
    ((weightTwoPrincipalEquiv N c : WeightTwoPoleSpace N) : ℍ → ℂ) =
      weightTwoPrincipalForm N c := by
  simp only [weightTwoPrincipalEquiv]
  exact weightTwoPrincipalFormLinearMap_apply N c

/-- The inverse linear equivalence is the genuine negative-principal-coefficient map. -/
@[simp] theorem weightTwoPrincipalEquiv_symm_apply (N : ℕ) (f : WeightTwoPoleSpace N)
    (i : Fin N) :
    (weightTwoPrincipalEquiv N).symm f i =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (f : ℍ → ℂ)).coeff
        (-(i + 1 : ℕ)) := by
  let c := (weightTwoPrincipalEquiv N).symm f
  have hfun : weightTwoPrincipalForm N c = (f : ℍ → ℂ) := by
    simpa only [coe_weightTwoPrincipalEquiv_apply] using
      congrArg Subtype.val ((weightTwoPrincipalEquiv N).apply_symm_apply f)
  calc
    (weightTwoPrincipalEquiv N).symm f i =
        (TauCeti.UpperHalfPlane.laurentQExpansion 1
          (weightTwoPrincipalForm N c)).coeff (-(i + 1 : ℕ)) := by
      symm
      exact laurentQExpansion_weightTwoPrincipalForm_coeff N c i
    _ = (TauCeti.UpperHalfPlane.laurentQExpansion 1 (f : ℍ → ℂ)).coeff
          (-(i + 1 : ℕ)) := congrArg (fun g : ℍ → ℂ ↦
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 g).coeff (-(i + 1 : ℕ))) hfun

/-- The complex dimension of the pole-`N` weight-two weak space is exactly `N`. -/
@[simp] theorem finrank_weightTwoPoleSpace (N : ℕ) :
    Module.finrank ℂ (WeightTwoPoleSpace N) = N := by
  rw [← (weightTwoPrincipalEquiv N).finrank_eq]
  simp

private theorem qExpansion_qParam_mul_weightTwoSeed_mul_discriminant :
    qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ * weightTwoSeed τ) *
        qExpansion 1 _root_.ModularForm.discriminant =
      PowerSeries.X * qExpansion 1 _root_.ModularForm.E₄ ^ 2 *
        qExpansion 1 _root_.ModularForm.E₆ := by
  have h := _root_.ModularForm.qExpansion_qParam_mul_div_discriminant_mul_qExpansion_discriminant
    ((_root_.ModularForm.E₄.pow 2).mul _root_.ModularForm.E₆)
  rw [_root_.ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    _root_.ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at h
  simpa only [weightTwoSeed, _root_.ModularForm.coe_mul, _root_.ModularForm.coe_pow,
    Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv,
    mul_assoc] using h

private theorem qExpansion_qParam_mul_weightTwoSeed_mem_intRange :
    qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 τ * weightTwoSeed τ) ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range := by
  have h4 : qExpansion 1 _root_.ModularForm.E₄ ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range :=
    ⟨_, qExpansion_E₄_eq.symm⟩
  have h6 : qExpansion 1 _root_.ModularForm.E₆ ∈
      (PowerSeries.map (Int.castRingHom ℂ)).range :=
    ⟨_, qExpansion_E₆_eq.symm⟩
  apply mem_range_map_of_qExpansion_discriminant_mul_mem (Int.castRingHom ℂ)
  rw [mul_comm, qExpansion_qParam_mul_weightTwoSeed_mul_discriminant]
  exact mul_mem (mul_mem ⟨PowerSeries.X, by simp⟩ (pow_mem h4 2)) h6

/-- Every Laurent coefficient of the canonical weight-two seed is an integer. -/
theorem exists_laurentQExpansion_weightTwoSeed_coeff_eq_intCast (n : ℤ) :
    ∃ m : ℤ,
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed).coeff n = m := by
  have hmero := meromorphicAt_cuspFunction_weightTwoSeed
  have hk : ((-(1 : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (cuspFunction 1 weightTwoSeed) 0 := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmero,
      ← weightTwoBasis_zero, orderTop_laurentQExpansion_weightTwoBasis]
    norm_num
  have hL := TauCeti.UpperHalfPlane.laurentQExpansion_eq one_pos hmero (k := 1) hk
  rw [hL,
    HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with hn
  · exact ⟨0, by simp⟩
  · rcases qExpansion_qParam_mul_weightTwoSeed_mem_intRange with ⟨Q, hQ⟩
    refine ⟨Q.coeff (n - -(1 : ℤ)).natAbs, ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff (n - -(1 : ℤ)).natAbs) hQ
    simpa using hcoeff.symm

/-- Every Laurent coefficient of every canonical weight-two basis element is an integer. -/
theorem exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast (r : ℕ) (n : ℤ) :
    ∃ m : ℤ,
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r)).coeff n = m := by
  have hseed : TauCeti.UpperHalfPlane.laurentQExpansion 1 weightTwoSeed ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS :=
    HahnSeries.mem_map_rangeS.mpr fun n ↦ by
      obtain ⟨m, hm⟩ := exists_laurentQExpansion_weightTwoSeed_coeff_eq_intCast n
      exact ⟨m, (map_intCast (Int.castRingHom ℂ) m).trans hm.symm⟩
  have hbasis : TauCeti.UpperHalfPlane.laurentQExpansion 1 (weightTwoBasis r) ∈
      (HahnSeries.mapRingHom (Int.castRingHom ℂ) :
        LaurentSeries ℤ →+* LaurentSeries ℂ).rangeS := by
    rw [laurentQExpansion_weightTwoBasis_eq_seed_mul]
    exact mul_mem hseed (pow_mem (laurentQExpansion_j_mem_map_rangeS
      (Int.castRingHom ℂ)) r)
  obtain ⟨m, hm⟩ := HahnSeries.mem_map_rangeS.mp hbasis n
  exact ⟨m, hm.symm⟩

/-- The integral lift of the canonical principal-coefficient matrix. -/
noncomputable def weightTwoPrincipalMatrixInt (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i r ↦ Classical.choose
    (exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast r (-(i + 1 : ℕ)))

@[simp] theorem weightTwoPrincipalMatrixInt_cast (N : ℕ) (i r : Fin N) :
    (weightTwoPrincipalMatrixInt N i r : ℂ) = weightTwoPrincipalMatrix N i r := by
  exact (Classical.choose_spec
    (exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast r (-(i + 1 : ℕ)))).symm

@[simp] theorem weightTwoPrincipalMatrixInt_det (N : ℕ) :
    (weightTwoPrincipalMatrixInt N).det = 1 := by
  apply Int.cast_injective (α := ℂ)
  calc
    ((weightTwoPrincipalMatrixInt N).det : ℂ) =
        ((Int.castRingHom ℂ).mapMatrix (weightTwoPrincipalMatrixInt N)).det := by
      exact (Int.castRingHom ℂ).map_det (weightTwoPrincipalMatrixInt N)
    _ = (weightTwoPrincipalMatrix N).det := by
      congr 1
      ext i r
      exact weightTwoPrincipalMatrixInt_cast N i r
    _ = (1 : ℤ) := by simp

/-- Integral principal data give integral coefficients in the canonical basis. -/
theorem exists_weightTwoPrincipalParameters_eq_intCast (N : ℕ) (c : Fin N → ℤ) :
    ∃ p : Fin N → ℤ,
      weightTwoPrincipalParameters N (fun i ↦ (c i : ℂ)) = fun r ↦ (p r : ℂ) := by
  let M := weightTwoPrincipalMatrixInt N
  let p := Matrix.mulVec M.adjugate c
  have hp : Matrix.mulVec M p = c := by
    rw [show Matrix.mulVec M p = Matrix.mulVec (M * M.adjugate) c by
      simp only [p, Matrix.mulVec_mulVec], Matrix.mul_adjugate,
      weightTwoPrincipalMatrixInt_det, one_smul, Matrix.one_mulVec]
  refine ⟨p, ?_⟩
  apply ((weightTwoPrincipalMatrix N).toLinearEquiv'
    (weightTwoPrincipalMatrixInvertible N)).injective
  -- The matrix linear equivalence applies by mulVec, which the named inverse law computes.
  change Matrix.mulVec (weightTwoPrincipalMatrix N)
      (weightTwoPrincipalParameters N (fun i ↦ (c i : ℂ))) =
    Matrix.mulVec (weightTwoPrincipalMatrix N) (fun r ↦ (p r : ℂ))
  rw [weightTwoPrincipalMatrix_mulVec_weightTwoPrincipalParameters]
  have hM : (Int.castRingHom ℂ).mapMatrix M = weightTwoPrincipalMatrix N := by
    ext i r
    exact weightTwoPrincipalMatrixInt_cast N i r
  funext i
  rw [← hp]
  calc
    ((Matrix.mulVec M p i : ℤ) : ℂ) =
        Matrix.mulVec ((Int.castRingHom ℂ).mapMatrix M)
          ((Int.castRingHom ℂ) ∘ p) i :=
      (Int.castRingHom ℂ).map_mulVec M p i
    _ = Matrix.mulVec (weightTwoPrincipalMatrix N) (fun r ↦ (p r : ℂ)) i := by
      rw [hM]
      congr 1

/-- For integral principal data, every Laurent coefficient of the constructed actual weak form
is an integer. -/
theorem exists_laurentQExpansion_weightTwoPrincipalForm_coeff_eq_intCast
    (N : ℕ) (c : Fin N → ℤ) (n : ℤ) :
    ∃ m : ℤ, (TauCeti.UpperHalfPlane.laurentQExpansion 1
      (weightTwoPrincipalForm N fun i ↦ (c i : ℂ))).coeff n = m := by
  classical
  obtain ⟨p, hp⟩ := exists_weightTwoPrincipalParameters_eq_intCast N c
  choose b hb using fun r : Fin N ↦
    exists_laurentQExpansion_weightTwoBasis_coeff_eq_intCast r n
  refine ⟨∑ r, p r * b r, ?_⟩
  rw [laurentQExpansion_weightTwoPrincipalForm, HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_smul, hp, hb]
  push_cast
  simp [smul_eq_mul]

end TauCeti.ModularForm
