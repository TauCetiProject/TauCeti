/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.ApparentSingularity.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.ODE.Complex.Wronskian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Order.BigOperators.Sum.RangeCard
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Data.Fin.StrictMono
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Solution space and removability at an apparent singularity

For an arbitrary analytic family whose Wronskian is nonzero off the centre of a punctured ball,
this module proves that its constant combinations solve the associated monic equation and that
every analytic solution is such a combination. It also proves that all Wronskian coefficients are
removable exactly when the centre Wronskian is nonzero. The adapted-basis results specialize these
theorems, identify the indicial polynomial, characterize removability by consecutive leading
orders, produce a genuine negative-order pole for nonconsecutive orders, and compute the exact
analytic order of the Wronskian.

The main general results are
`iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero_on_puncturedBall`,
`exists_eqOn_sum_smul_of_derivWronskian_ne_zero`, and
`forall_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero`.
-/

open scoped BigOperators

namespace TauCeti
namespace ApparentSingularity

public noncomputable section

open TauCeti (derivWronskian)

/-- On a sufficiently small punctured neighbourhood of the centre, every adapted basis vector
satisfies the monic equation with coefficients `wronskianMonicCoefficient B.basis`. -/
theorem eventually_iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero
    {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ, ∀ i,
      iteratedDeriv s (B.basis i) z +
        ∑ j, wronskianMonicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
  filter_upwards [eventually_derivWronskian_ne_zero B] with z hz
  exact fun i ↦
    TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero B.basis z hz i

/-- A constant linear combination of a pointwise analytic finite family is analytic. -/
theorem analyticOnNhd_sum_smul {s : ℕ} {f : Fin s → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (c : Fin s → ℂ) :
    AnalyticOnNhd ℂ ((∑ i, c i • f i)) U := by
  intro z hz
  apply Finset.analyticAt_sum
  intro i _
  exact (hf i z hz).const_smul (c := c i)

private theorem sum_smul_satisfies_and_exists_eqOn_sum_smul_of_derivWronskian_ne_zero
    {s : ℕ} (f : Fin s → ℂ → ℂ)
    (center : ℂ) (r : ℝ) (V : Set ℂ)
    (hball : Metric.ball center r ⊆ V) (hf : ∀ i, AnalyticOnNhd ℂ (f i) V)
    (hregular : ∀ z ∈ Metric.ball center r, z ≠ center → derivWronskian f z ≠ 0) :
    (∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball center r \ {center},
      iteratedDeriv s ((∑ i, c i • f i)) z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) ((∑ i, c i • f i)) z = 0) ∧
    ∀ y : ℂ → ℂ, AnalyticOnNhd ℂ y (Metric.ball center r \ {center}) →
      (∀ z ∈ Metric.ball center r \ {center}, iteratedDeriv s y z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) y z = 0) →
      ∃ c : Fin s → ℂ, Set.EqOn y ((∑ i, c i • f i))
        (Metric.ball center r \ {center}) ∧ AnalyticOnNhd ℂ ((∑ i, c i • f i)) V := by
  by_cases hr : 0 < r
  swap
  · have hempty : Metric.ball center r = ∅ := Metric.ball_eq_empty.mpr (le_of_not_gt hr)
    refine ⟨?_, fun y _ _ ↦ ⟨0, ?_, analyticOnNhd_sum_smul hf 0⟩⟩
    · simp [hempty]
    · simp [hempty, Set.EqOn]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨fun c z _ ↦ by simp, fun y _ hyeq ↦
      ⟨0, fun z hz ↦ by simpa using hyeq z hz,
        analyticOnNhd_sum_smul hf 0⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs.ne'
  have hconn : IsConnected (Metric.ball center r \ {center}) :=
    TauCeti.isConnected_ball_sdiff_singleton
      (by rw [Complex.rank_real_complex]; norm_num) center hr
  let U : TopologicalSpace.Opens ℂ :=
    ⟨Metric.ball center r \ {center}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hdet : ∀ z ∈ U, derivWronskian f z ≠ 0 := fun z hz ↦
    hregular z hz.1 (by simpa using hz.2)
  have ha : ∀ j, DifferentiableOn ℂ (wronskianMonicCoefficient f j) U := fun j z hz ↦
    (TauCeti.analyticAt_wronskianMonicCoefficient (fun i ↦ hf i z (hball hz.1)) j
      (hdet z hz)).differentiableAt.differentiableWithinAt
  let E : TauCeti.LinearEquation U (n + 1) :=
    ⟨hs, fun j ↦ TauCeti.HolomorphicFunctions.of U (wronskianMonicCoefficient f j) (ha j)⟩
  have hsol (y : ℂ → ℂ) : E.IsSolution y ↔ AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U,
      iteratedDeriv (n + 1) y z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) y z = 0 := by
    rw [TauCeti.LinearEquation.isSolution_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
    simp only [E, TauCeti.HolomorphicFunctions.extend_of (ha _) hz]
  have hB (i : Fin (n + 1)) : E.IsSolution (f i) := (hsol _).2
    ⟨fun z hz ↦ hf i z (hball hz.1),
      fun z hz ↦ TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero
        f z (hdet z hz) i⟩
  have hcomb (c : Fin (n + 1) → ℂ) : E.IsSolution ((∑ i, c i • f i)) := by
    exact Finset.sum_induction _ E.IsSolution (fun _ _ hf hg ↦ hf.add hg)
      E.isSolution_zero fun i _ ↦ (hB i).const_smul (c i)
  refine ⟨fun c ↦ ((hsol _).1 (hcomb c)).2, fun y hy hyeq ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := hconn.nonempty
  obtain ⟨c, hc, -⟩ := TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero
    hconn.isPreconnected hB hz₁ (hdet z₁ hz₁) ((hsol y).2 ⟨hy, hyeq⟩)
  exact ⟨c, hc, analyticOnNhd_sum_smul hf c⟩

/-- Every constant combination of an analytic family satisfies its Wronskian equation on a
punctured ball where the Wronskian is nonzero. -/
theorem iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero_on_puncturedBall
    {s : ℕ} (f : Fin s → ℂ → ℂ) (center : ℂ) (r : ℝ) (V : Set ℂ)
    (hball : Metric.ball center r ⊆ V) (hf : ∀ i, AnalyticOnNhd ℂ (f i) V)
    (hregular : ∀ z ∈ Metric.ball center r, z ≠ center → derivWronskian f z ≠ 0) :
    ∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball center r \ {center},
      iteratedDeriv s ((∑ i, c i • f i)) z +
        ∑ j, wronskianMonicCoefficient f j z *
          iteratedDeriv (j : ℕ) ((∑ i, c i • f i)) z = 0 :=
  (sum_smul_satisfies_and_exists_eqOn_sum_smul_of_derivWronskian_ne_zero
    f center r V hball hf hregular).1

/-- Every analytic solution of a family's Wronskian equation on a punctured ball agrees there
with a constant combination of the family. -/
theorem exists_eqOn_sum_smul_of_derivWronskian_ne_zero
    {s : ℕ} (f : Fin s → ℂ → ℂ) (center : ℂ) (r : ℝ) (V : Set ℂ)
    (hball : Metric.ball center r ⊆ V) (hf : ∀ i, AnalyticOnNhd ℂ (f i) V)
    (hregular : ∀ z ∈ Metric.ball center r, z ≠ center → derivWronskian f z ≠ 0) :
    ∀ y : ℂ → ℂ, AnalyticOnNhd ℂ y (Metric.ball center r \ {center}) →
      (∀ z ∈ Metric.ball center r \ {center}, iteratedDeriv s y z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) y z = 0) →
      ∃ c : Fin s → ℂ, Set.EqOn y ((∑ i, c i • f i))
        (Metric.ball center r \ {center}) ∧ AnalyticOnNhd ℂ ((∑ i, c i • f i)) V :=
  (sum_smul_satisfies_and_exists_eqOn_sum_smul_of_derivWronskian_ne_zero
    f center r V hball hf hregular).2

/-- On some positive ball within an adapted basis's disc, all constant basis combinations satisfy
the associated Wronskian equation off the centre. -/
theorem
    AdaptedBasis.exists_ball_iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero
    {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      ∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball B.center r \ {B.center},
        iteratedDeriv s ((∑ i, c i • B.basis i)) z +
          ∑ j, wronskianMonicCoefficient B.basis j z *
            iteratedDeriv (j : ℕ) ((∑ i, c i • B.basis i)) z = 0 := by
  obtain ⟨r, hr, hrB, hregular⟩ := exists_puncturedDisc_derivWronskian_ne_zero B
  refine ⟨r, hr, hrB, ?_⟩
  exact iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero_on_puncturedBall
    B.basis B.center r
    (Metric.ball B.center B.radius) (Metric.ball_subset_ball hrB)
    (fun i ↦ B.analyticOnNhd_ball i) hregular

/-- On some positive ball within an adapted basis's disc, every analytic solution of its
Wronskian equation agrees off the centre with a constant basis combination. -/
theorem AdaptedBasis.exists_ball_forall_exists_eqOn_sum_smul_of_iteratedDeriv_add_sum_eq_zero
    {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball B.center r \ {B.center}) →
        (∀ z ∈ Metric.ball B.center r \ {B.center}, iteratedDeriv s f z +
          ∑ j, wronskianMonicCoefficient B.basis j z * iteratedDeriv (j : ℕ) f z = 0) →
        ∃ c : Fin s → ℂ, Set.EqOn f ((∑ i, c i • B.basis i))
          (Metric.ball B.center r \ {B.center}) ∧
          AnalyticOnNhd ℂ ((∑ i, c i • B.basis i)) (Metric.ball B.center B.radius) := by
  obtain ⟨r, hr, hrB, hregular⟩ := exists_puncturedDisc_derivWronskian_ne_zero B
  refine ⟨r, hr, hrB, ?_⟩
  exact exists_eqOn_sum_smul_of_derivWronskian_ne_zero B.basis B.center r
    (Metric.ball B.center B.radius) (Metric.ball_subset_ball hrB)
    (fun i ↦ B.analyticOnNhd_ball i) hregular

/-- The holomorphic extension of the regular-singularly normalized `j`th coefficient. -/
noncomputable def regularizedMonicCoefficient {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  regularizedCramerNumerator B j z / (regularizedWronskianMatrix B z).det

theorem regularizedMonicCoefficient_apply {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) :
    regularizedMonicCoefficient B j z =
      regularizedCramerNumerator B j z / (regularizedWronskianMatrix B z).det :=
  by rw [regularizedMonicCoefficient]

theorem analyticAt_regularizedMonicCoefficient {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) : AnalyticAt ℂ (regularizedMonicCoefficient B j) B.center := by
  apply (analyticAt_regularizedCramerNumerator B j).div
    (analyticAt_det_regularizedWronskianMatrix B)
  exact det_regularizedWronskianMatrix_center_ne_zero B

/-- The centre values of the extended coefficients satisfy the regularized Cramer system. -/
private theorem regularizedMonicCoefficient_center_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    ∑ j, regularizedWronskianMatrix B B.center i j *
        regularizedMonicCoefficient B j B.center =
      -regularizedDerivative B i s B.center := by
  let R := regularizedWronskianMatrix B B.center
  let b : Fin s → ℂ := fun r ↦ -regularizedDerivative B r s B.center
  have hdet : R.det ≠ 0 := det_regularizedWronskianMatrix_center_ne_zero B
  simpa only [R, b, regularizedMonicCoefficient_apply, regularizedCramerNumerator_apply] using
    Matrix.sum_mul_updateCol_det_div_det R b hdet i

/-- The centre coefficients annihilate the falling-factorial jet at every adapted order. -/
private theorem regularizedMonicCoefficient_center_root_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (B.order i).descFactorial s +
        ∑ j, regularizedMonicCoefficient B j B.center *
          (B.order i).descFactorial (j : ℕ) = 0 := by
  have hsystem := regularizedMonicCoefficient_center_equation B i
  rw [regularizedDerivative_apply_center] at hsystem
  simp_rw [regularizedWronskianMatrix_apply_center] at hsystem
  have hscaled : B.leadingCoefficient i *
      ((B.order i).descFactorial s +
        ∑ j, regularizedMonicCoefficient B j B.center *
          (B.order i).descFactorial (j : ℕ)) = 0 := by
    rw [mul_add, Finset.mul_sum]
    calc
      B.leadingCoefficient i * (B.order i).descFactorial s +
          ∑ j, B.leadingCoefficient i *
            (regularizedMonicCoefficient B j B.center *
              (B.order i).descFactorial (j : ℕ)) =
        (B.order i).descFactorial s * B.leadingCoefficient i +
          ∑ j, (fallingFactorialMatrix ℂ B.order i j * B.leadingCoefficient i) *
            regularizedMonicCoefficient B j B.center := by
              apply congrArg₂ (· + ·)
              · ring
              · apply Finset.sum_congr rfl
                intro j _
                rw [fallingFactorialMatrix_apply]
                ring
      _ = 0 := by rw [hsystem]; ring
  exact (mul_eq_zero.mp hscaled).resolve_left (B.leadingCoefficient_ne_zero i)

/-- The indicial polynomial read directly from the centre values of the normalized Cramer
coefficients. -/
noncomputable def coefficientIndicialPolynomial {s : ℕ}
    (B : AdaptedBasis s) : Polynomial ℂ :=
  descPochhammer ℂ s + ∑ j, Polynomial.C (regularizedMonicCoefficient B j B.center) *
    descPochhammer ℂ (j : ℕ)

theorem coefficientIndicialPolynomial_def {s : ℕ} (B : AdaptedBasis s) :
    coefficientIndicialPolynomial B =
      descPochhammer ℂ s + ∑ j, Polynomial.C (regularizedMonicCoefficient B j B.center) *
        descPochhammer ℂ (j : ℕ) :=
  by rw [coefficientIndicialPolynomial]

private theorem eval_order_coefficientIndicialPolynomial_eq_zero {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (coefficientIndicialPolynomial B).eval (B.order i : ℂ) = 0 := by
  rw [coefficientIndicialPolynomial_def, Polynomial.eval_add, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial]
  exact regularizedMonicCoefficient_center_root_equation B i

private theorem coefficientIndicialPolynomial_monic {s : ℕ} (B : AdaptedBasis s) :
    (coefficientIndicialPolynomial B).Monic := by
  apply (monic_descPochhammer (R := ℂ) s).add_of_left
  rw [TauCeti.descPochhammer_degree]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 ?_
  intro j _
  calc
    (Polynomial.C (regularizedMonicCoefficient B j B.center) *
        descPochhammer ℂ (j : ℕ)).degree ≤
        (Polynomial.C (regularizedMonicCoefficient B j B.center)).degree +
          (descPochhammer ℂ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ (j : WithBot ℕ) := by
      rw [TauCeti.descPochhammer_degree]
      calc
        (Polynomial.C (regularizedMonicCoefficient B j B.center)).degree + (j : WithBot ℕ) =
            (j : WithBot ℕ) +
              (Polynomial.C (regularizedMonicCoefficient B j B.center)).degree := add_comm _ _
        _ ≤ (j : WithBot ℕ) + 0 := add_le_add_right Polynomial.degree_C_le _
        _ = (j : WithBot ℕ) := add_zero _
    _ < (s : WithBot ℕ) := by
      exact WithBot.coe_lt_coe.2 j.isLt

/-- The Cramer coefficient extensions recover exactly the product over the adapted orders. -/
theorem coefficientIndicialPolynomial_eq_indicialPolynomial {s : ℕ} (B : AdaptedBasis s) :
    coefficientIndicialPolynomial B = indicialPolynomial B.order := by
  have hinjective : Function.Injective (fun i : Fin s ↦ (B.order i : ℂ)) := by
    intro i j hij
    apply B.order_strictMono.injective
    exact Nat.cast_injective hij
  have hproductMonic : (indicialPolynomial B.order).Monic := by
    simpa only [indicialPolynomial_def] using
      (Lagrange.nodal_monic (s := Finset.univ)
        (v := fun i : Fin s ↦ (B.order i : ℂ)))
  have hdvd : indicialPolynomial B.order ∣ coefficientIndicialPolynomial B := by
    rw [indicialPolynomial_def, Lagrange.nodal_eq]
    apply Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinjective)
    intro i
    rw [Polynomial.dvd_iff_isRoot]
    exact eval_order_coefficientIndicialPolynomial_eq_zero B i
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hproductMonic
    (coefficientIndicialPolynomial_monic B) hdvd
  rw [indicialPolynomial_def, Lagrange.natDegree_nodal]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [coefficientIndicialPolynomial]
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · rw [descPochhammer_natDegree]
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [descPochhammer_natDegree]
    simp only [Polynomial.natDegree_C, zero_add]
    exact j.isLt.le

/-- On the punctured neighbourhood, the extension is the regular-singular normalization of the
actual Cramer coefficient. -/
theorem eventually_pow_mul_wronskianMonicCoefficient_eq_regularizedMonicCoefficient {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ,
      (z - B.center) ^ (s - (j : ℕ)) * wronskianMonicCoefficient B.basis j z =
        regularizedMonicCoefficient B j z := by
  have hR : ∀ᶠ z in nhds B.center, (regularizedWronskianMatrix B z).det ≠ 0 :=
    (analyticAt_det_regularizedWronskianMatrix B).continuousAt.eventually_ne
      (det_regularizedWronskianMatrix_center_ne_zero B)
  filter_upwards [
    (eventually_pow_mul_wronskianCramerNumerator_eq_pow_mul_regularizedCramerNumerator
      B j).filter_mono nhdsWithin_le_nhds,
    (eventually_pow_mul_derivWronskian_eq_pow_mul_det B).filter_mono nhdsWithin_le_nhds,
    eventually_derivWronskian_ne_zero B,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hw hW hRz hz
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  let T := ∑ k : Fin s, (k : ℕ)
  let S := ∑ i, B.order i
  let d := s - (j : ℕ)
  have hc' : (z - B.center) ^ T *
      ((z - B.center) ^ d * wronskianCramerNumerator B.basis j z) =
        (z - B.center) ^ S * regularizedCramerNumerator B j z := by
    rw [cramerColumnOrder_eq] at hc
    simpa only [T, S, d, pow_add, mul_assoc] using hc
  have hcrossScaled :
      (z - B.center) ^ (T + S) *
          (((z - B.center) ^ d * wronskianCramerNumerator B.basis j z) *
            (regularizedWronskianMatrix B z).det) =
        (z - B.center) ^ (T + S) *
          (regularizedCramerNumerator B j z * derivWronskian B.basis z) := by
    calc
      _ = ((z - B.center) ^ T *
            ((z - B.center) ^ d * wronskianCramerNumerator B.basis j z)) *
          ((z - B.center) ^ S * (regularizedWronskianMatrix B z).det) := by
            rw [pow_add]
            ring
      _ = ((z - B.center) ^ S * regularizedCramerNumerator B j z) *
          ((z - B.center) ^ T * derivWronskian B.basis z) := by
            rw [hc', hw]
      _ = _ := by
            rw [pow_add]
            ring
  have hcross :
      ((z - B.center) ^ d * wronskianCramerNumerator B.basis j z) *
          (regularizedWronskianMatrix B z).det =
        regularizedCramerNumerator B j z * derivWronskian B.basis z :=
    mul_left_cancel₀ (pow_ne_zero _ ht) hcrossScaled
  rw [wronskianMonicCoefficient_apply, regularizedMonicCoefficient_apply]
  field_simp [hW, hRz]
  simpa only [d] using hcross.trans (mul_comm _ _)

/-- Every Cramer coefficient is meromorphic at the apparent singularity. -/
theorem meromorphicAt_wronskianMonicCoefficient {s : ℕ} (B : AdaptedBasis s) (j : Fin s) :
    MeromorphicAt (wronskianMonicCoefficient B.basis j) B.center := by
  have h := (analyticAt_wronskianCramerNumerator B j).meromorphicAt.div
    B.analyticAt_derivWronskian.meromorphicAt
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ by
    simpa only [Pi.div_apply] using (wronskianMonicCoefficient_apply B.basis j z).symm

/-- A coefficient with nonnegative meromorphic order has zero regular-singular residue.
Only the punctured germ is used, so its assigned value at the centre is irrelevant. -/
theorem regularizedMonicCoefficient_center_eq_zero_of_meromorphicOrderAt_nonneg {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s)
    (h : 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center) :
    regularizedMonicCoefficient B j B.center = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (meromorphicAt_wronskianMonicCoefficient B j) h
  have hpos : 0 < s - (j : ℕ) := Nat.sub_pos_of_lt j.isLt
  have hpower : Filter.Tendsto (fun z : ℂ ↦ (z - B.center) ^ (s - (j : ℕ)))
      (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    have hcontinuous : ContinuousAt (fun z : ℂ ↦ (z - B.center) ^ (s - (j : ℕ)))
        B.center := (continuousAt_id.sub continuousAt_const).pow _
    simpa [hpos.ne'] using hcontinuous.tendsto.mono_left
      (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  have hlhs : Filter.Tendsto
      (fun z ↦ (z - B.center) ^ (s - (j : ℕ)) * wronskianMonicCoefficient B.basis j z)
      (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    simpa only [zero_mul] using hpower.mul hc
  have hrhs := (analyticAt_regularizedMonicCoefficient B j).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  exact (tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (eventually_pow_mul_wronskianMonicCoefficient_eq_regularizedMonicCoefficient B j)).symm

private theorem orders_eq_indices_of_extension_center_zero {s : ℕ} (B : AdaptedBasis s)
    (hzero : ∀ j, regularizedMonicCoefficient B j B.center = 0) :
    ∀ i, B.order i = i := by
  have hcoefficient : coefficientIndicialPolynomial B = descPochhammer ℂ s := by
    rw [coefficientIndicialPolynomial_def]
    simp only [hzero, Polynomial.C_0, zero_mul, Finset.sum_const_zero, add_zero]
  have hpoly : descPochhammer ℂ s = indicialPolynomial B.order :=
    hcoefficient.symm.trans (coefficientIndicialPolynomial_eq_indicialPolynomial B)
  have hlt : ∀ i, B.order i < s := by
    intro i
    have heval := congrArg (Polynomial.eval (B.order i : ℂ)) hpoly
    rw [indicialPolynomial_def,
      Lagrange.eval_nodal_at_node (v := fun i : Fin s ↦ (B.order i : ℂ)) (Finset.mem_univ i)]
      at heval
    rw [descPochhammer_eval_eq_descFactorial] at heval
    have hnat : (B.order i).descFactorial s = 0 := by exact_mod_cast heval
    exact Nat.descFactorial_eq_zero_iff_lt.mp hnat
  exact B.order_strictMono.eq_index_of_forall_lt hlt

private theorem AdaptedBasis.order_lt_of_derivWronskian_center_ne_zero {s : ℕ}
    (B : AdaptedBasis s)
    (hdet : derivWronskian B.basis B.center ≠ 0) (i : Fin s) : B.order i < s := by
  by_contra hi
  apply hdet
  rw [← det_wronskianMatrix]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  rw [wronskianMatrix_apply]
  exact B.iteratedDeriv_eq_zero_of_lt_order i (j.isLt.trans_le (Nat.le_of_not_gt hi))

/-- The Wronskian of an adapted basis is nonzero at the centre exactly for the consecutive order
sequence; equivalently, the initial-jet evaluation map at the centre is invertible. -/
theorem AdaptedBasis.derivWronskian_center_ne_zero_iff {s : ℕ} (B : AdaptedBasis s) :
    derivWronskian B.basis B.center ≠ 0 ↔ ∀ i, B.order i = i := by
  constructor
  · exact fun hdet ↦
      B.order_strictMono.eq_index_of_forall_lt
        (B.order_lt_of_derivWronskian_center_ne_zero hdet)
  · intro horder
    have htri : (wronskianMatrix B.basis B.center).IsUpperTriangular := by
      intro i k hki
      rw [wronskianMatrix_apply]
      apply B.iteratedDeriv_eq_zero_of_lt_order
      simpa [horder i] using hki
    rw [← det_wronskianMatrix, htri.det_ne_zero_iff]
    intro i
    rw [Matrix.diag_apply, wronskianMatrix_apply]
    simpa only [horder i] using B.iteratedDeriv_order_ne_zero i

/-- Pointwise analyticity of all ordinary coefficients is equivalent to consecutive orders. -/
theorem all_wronskianMonicCoefficient_analyticAt_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, AnalyticAt ℂ (wronskianMonicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, regularizedMonicCoefficient B j B.center = 0 :=
      fun j ↦ regularizedMonicCoefficient_center_eq_zero_of_meromorphicOrderAt_nonneg B j
        (hall j).meromorphicOrderAt_nonneg
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    have hdet : derivWronskian B.basis B.center ≠ 0 :=
      B.derivWronskian_center_ne_zero_iff.mpr horder
    apply ((analyticAt_wronskianCramerNumerator B j).div
      B.analyticAt_derivWronskian hdet).congr
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Pi.div_apply] using (wronskianMonicCoefficient_apply B.basis j z).symm

/-- All coefficient germs have nonnegative order exactly for consecutive adapted orders. -/
theorem forall_meromorphicOrderAt_wronskianMonicCoefficient_nonneg_iff
    {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, regularizedMonicCoefficient B j B.center = 0 :=
      fun j ↦ regularizedMonicCoefficient_center_eq_zero_of_meromorphicOrderAt_nonneg B j (hall j)
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    exact ((all_wronskianMonicCoefficient_analyticAt_iff B).mpr horder j).meromorphicOrderAt_nonneg

/-- Removability means an analytic extension of each coefficient's punctured germ. -/
theorem all_wronskianMonicCoefficient_removable_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      wronskianMonicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      ∀ i, B.order i = i := by
  rw [← forall_meromorphicOrderAt_wronskianMonicCoefficient_nonneg_iff B]
  exact forall_congr' fun j ↦
    (meromorphicAt_wronskianMonicCoefficient B j).meromorphicOrderAt_nonneg_iff.symm

/-- A nonconsecutive adapted order sequence produces an actual nonremovable meromorphic pole. -/
theorem exists_meromorphicOrderAt_wronskianMonicCoefficient_neg {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, MeromorphicAt (wronskianMonicCoefficient B.basis j) B.center ∧
      meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center < 0 := by
  have h : ¬∀ j, 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center := by
    intro hall
    obtain ⟨i, hi⟩ := horder
    exact hi ((forall_meromorphicOrderAt_wronskianMonicCoefficient_nonneg_iff B).mp hall i)
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, meromorphicAt_wronskianMonicCoefficient B j, hj⟩

/-- Analytic extensions of all Cramer coefficients prevent a Wronskian zero. -/
private theorem derivWronskian_ne_zero_of_forall_wronskianMonicCoefficient_removable {n : ℕ}
    (f : Fin (n + 1) → ℂ → ℂ) (center : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) center)
    (hpunct : ∀ᶠ z in nhdsWithin center {center}ᶜ, derivWronskian f z ≠ 0)
    (hall : ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g center ∧
      wronskianMonicCoefficient f j =ᶠ[nhdsWithin center {center}ᶜ] g) :
    derivWronskian f center ≠ 0 := by
  intro hzero
  obtain ⟨g, hg, hag⟩ := hall (Fin.last n)
  have hf_eventually : ∀ᶠ z in nhds center, ∀ i, AnalyticAt ℂ (f i) z :=
    Filter.eventually_all.2 fun i ↦ (hf i).eventually_analyticAt
  have hquot : wronskianMonicCoefficient f (Fin.last n) =ᶠ[nhdsWithin center {center}ᶜ]
      -logDeriv (derivWronskian f) := by
    filter_upwards [hpunct, hf_eventually.filter_mono nhdsWithin_le_nhds] with z hWz hfz
    have heq := fun i ↦
      TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero f z hWz i
    have hderiv := TauCeti.hasDerivAt_derivWronskian_of_iteratedDeriv_add_sum_eq_zero
      (f := f) (x := z) (c := fun j ↦ wronskianMonicCoefficient f j z)
      (fun i k _ ↦ by simpa only [iteratedDeriv_eq_iterate] using
        ((hfz i).iterated_deriv k).differentiableAt) heq
    simp only [Pi.neg_apply, logDeriv, Pi.div_apply]
    rw [hderiv.deriv]
    field_simp
  have hcoefficient_nonneg :
      0 ≤ meromorphicOrderAt (wronskianMonicCoefficient f (Fin.last n)) center := by
    rw [meromorphicOrderAt_congr hag]
    exact hg.meromorphicOrderAt_nonneg
  have hW_analytic : AnalyticAt ℂ (derivWronskian f) center :=
    TauCeti.analyticAt_derivWronskian hf
  have hfinite := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    hW_analytic.meromorphicAt).2 hpunct
  have hnonzero : meromorphicOrderAt (derivWronskian f) center ≠ 0 := by
    rw [hW_analytic.meromorphicOrderAt_eq]
    simpa using hW_analytic.analyticOrderAt_ne_zero.mpr hzero
  have hquot_formula : meromorphicOrderAt (-logDeriv (derivWronskian f)) center = -1 := by
    rw [← meromorphicOrderAt_neg]
    exact meromorphicOrderAt_logDeriv_eq_neg_one hnonzero hfinite
  rw [(meromorphicOrderAt_congr hquot).trans hquot_formula] at hcoefficient_nonneg
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (neg_one_lt_zero : (-1 : ℤ) < 0)))
    hcoefficient_nonneg

/-- For an arbitrary analytic family whose Wronskian is nonzero on a punctured neighbourhood,
all Cramer coefficients extend analytically exactly when the Wronskian does not vanish at the
centre. -/
theorem forall_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero {s : ℕ}
    (f : Fin s → ℂ → ℂ) (center : ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) center)
    (hpunct : ∀ᶠ z in nhdsWithin center {center}ᶜ, derivWronskian f z ≠ 0) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g center ∧
      wronskianMonicCoefficient f j =ᶠ[nhdsWithin center {center}ᶜ] g) ↔
      derivWronskian f center ≠ 0 := by
  constructor
  · intro hall
    rcases s with _ | n
    · simp
    · exact derivWronskian_ne_zero_of_forall_wronskianMonicCoefficient_removable
        f center hf hpunct hall
  · intro hW j
    refine ⟨wronskianMonicCoefficient f j,
      TauCeti.analyticAt_wronskianMonicCoefficient hf j hW, Filter.EventuallyEq.rfl⟩

/-- Removability is equivalently nonvanishing of the ordinary Wronskian at the centre, that is,
invertibility of the initial-jet evaluation map there. -/
theorem all_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero {s : ℕ}
    (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      wronskianMonicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      derivWronskian B.basis B.center ≠ 0 :=
  forall_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero B.basis B.center
    B.analyticAt_center (eventually_derivWronskian_ne_zero B)

/-- The exact Wronskian order is the adapted-order sum minus the universal derivative shift. -/
theorem AdaptedBasis.analyticOrderAt_derivWronskian {s : ℕ} (B : AdaptedBasis s) :
    analyticOrderAt (derivWronskian B.basis) B.center =
      ((∑ i, B.order i) - s * (s - 1) / 2 : ℕ) := by
  let T := ∑ i : Fin s, (i : ℕ)
  let S := ∑ i, B.order i
  have hle : T ≤ S := by
    dsimp only [T, S]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) s]
    simpa only [Fintype.card_fin] using
      Fintype.sum_range_card_le_sum_of_injective B.order_strictMono.injective
  have hnat : T + (S - T) = S := Nat.add_sub_of_le hle
  have hcast : (T : ℕ∞) + (S - T : ℕ∞) = (S : ℕ∞) := by
    exact_mod_cast hnat
  rw [← Finset.sum_range_id s,
    ← (Fin.sum_univ_eq_sum_range (fun i ↦ i) s)]
  rw [ENat.natCast_sub]
  exact (ENat.addLECancellable_natCast T).inj_right.mp
    (B.sum_index_add_analyticOrderAt_derivWronskian.trans hcast.symm)

end
end ApparentSingularity
end TauCeti
