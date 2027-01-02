/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.ApparentSingularity.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.ODE.Complex.Wronskian
public import TauCeti.Analysis.ODE.Wronskian.Removability
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Order.BigOperators.Sum.RangeCard
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Data.Fin.StrictMono
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Solution space and removability at an apparent singularity

For an analytic family whose Wronskian is nonzero on a preconnected open set, every analytic
solution of the associated monic equation there is a constant combination of the family
(`exists_eqOn_sum_smul_of_derivWronskian_ne_zero`). The pointwise statement that constant
combinations solve that equation is
`TauCeti.iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero`, and the general
removability criterion (all coefficients removable exactly when the centre Wronskian is nonzero)
is `TauCeti.forall_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero` in
`TauCeti.Analysis.ODE.Wronskian.Removability`.

The adapted-basis results specialize these theorems to a punctured disc
(`AdaptedBasis.exists_ball_forall_exists_eqOn_sum_smul_of_iteratedDeriv_add_sum_eq_zero`) and to
the centre
(`AdaptedBasis.forall_wronskianMonicCoefficient_removable_iff_derivWronskian_center_ne_zero`),
identify the indicial polynomial
(`AdaptedBasis.coefficientIndicialPolynomial_eq_indicialPolynomial`), characterize removability
by consecutive leading orders (`AdaptedBasis.forall_wronskianMonicCoefficient_removable_iff`),
produce a genuine negative-order pole for nonconsecutive orders
(`AdaptedBasis.exists_meromorphicOrderAt_wronskianMonicCoefficient_neg`), and compute the exact
analytic order of the Wronskian at the centre (`AdaptedBasis.analyticOrderAt_derivWronskian`).
-/

open scoped BigOperators

namespace TauCeti
namespace ApparentSingularity

public noncomputable section

open TauCeti (derivWronskian)

/-- On a preconnected open set where an analytic family has nonzero Wronskian, every analytic
solution of the family's Wronskian equation agrees there with a constant combination of the
family. -/
theorem exists_eqOn_sum_smul_of_derivWronskian_ne_zero
    {s : ℕ} (f : Fin s → ℂ → ℂ) (U : TopologicalSpace.Opens ℂ) (hU : IsPreconnected (U : Set ℂ))
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (hW : ∀ z ∈ U, derivWronskian f z ≠ 0)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U)
    (hyeq : ∀ z ∈ U, iteratedDeriv s y z +
      ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) y z = 0) :
    ∃ c : Fin s → ℂ, Set.EqOn y (∑ i, c i • f i) U := by
  rcases (U : Set ℂ).eq_empty_or_nonempty with hempty | ⟨z₁, hz₁⟩
  · exact ⟨0, fun z hz ↦ by simp [hempty] at hz⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨0, fun z hz ↦ by simpa using hyeq z hz⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs.ne'
  have ha : ∀ j, DifferentiableOn ℂ (wronskianMonicCoefficient f j) U := fun j z hz ↦
    (TauCeti.analyticAt_wronskianMonicCoefficient (fun i ↦ hf i z hz) j
      (hW z hz)).differentiableAt.differentiableWithinAt
  let E : TauCeti.LinearEquation U (n + 1) :=
    ⟨hs, fun j ↦ TauCeti.HolomorphicFunctions.of U (wronskianMonicCoefficient f j) (ha j)⟩
  have hsol (y : ℂ → ℂ) : E.IsSolution y ↔ AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U,
      iteratedDeriv (n + 1) y z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) y z = 0 := by
    rw [TauCeti.LinearEquation.isSolution_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
    simp only [E, TauCeti.HolomorphicFunctions.extend_of (ha _) hz]
  have hB (i : Fin (n + 1)) : E.IsSolution (f i) := (hsol _).2
    ⟨hf i, fun z hz ↦ TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero
        f z (hW z hz) i⟩
  obtain ⟨c, hc, -⟩ := TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero
    hU hB hz₁ (hW z₁ hz₁) ((hsol y).2 ⟨hy, hyeq⟩)
  exact ⟨c, hc⟩

namespace AdaptedBasis

/-- On a sufficiently small punctured neighbourhood of the centre, every adapted basis vector
satisfies the monic equation with coefficients `wronskianMonicCoefficient B.basis`. -/
theorem eventually_iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero
    {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ, ∀ i,
      iteratedDeriv s (B.basis i) z +
        ∑ j, wronskianMonicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
  filter_upwards [B.eventually_derivWronskian_ne_zero] with z hz
  exact fun i ↦
    TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero B.basis z hz i

/-- On some positive ball within an adapted basis's disc, all constant basis combinations satisfy
the associated Wronskian equation off the centre. -/
theorem exists_ball_iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero
    {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      ∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball B.center r \ {B.center},
        iteratedDeriv s ((∑ i, c i • B.basis i)) z +
          ∑ j, wronskianMonicCoefficient B.basis j z *
            iteratedDeriv (j : ℕ) ((∑ i, c i • B.basis i)) z = 0 := by
  obtain ⟨r, hr, hrB, hregular⟩ := B.exists_puncturedDisc_derivWronskian_ne_zero
  refine ⟨r, hr, hrB, fun c z hz ↦ ?_⟩
  exact TauCeti.iteratedDeriv_sum_smul_add_sum_wronskianMonicCoefficient_mul_eq_zero
    (fun i ↦ (B.analyticOnNhd_ball i z (Metric.ball_subset_ball hrB hz.1)).contDiffAt)
    (hregular z hz.1 (by simpa using hz.2)) c

/-- On some positive ball within an adapted basis's disc, every analytic solution of its
Wronskian equation agrees off the centre with a constant basis combination. -/
theorem exists_ball_forall_exists_eqOn_sum_smul_of_iteratedDeriv_add_sum_eq_zero
    {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball B.center r \ {B.center}) →
        (∀ z ∈ Metric.ball B.center r \ {B.center}, iteratedDeriv s f z +
          ∑ j, wronskianMonicCoefficient B.basis j z * iteratedDeriv (j : ℕ) f z = 0) →
        ∃ c : Fin s → ℂ, Set.EqOn f ((∑ i, c i • B.basis i))
          (Metric.ball B.center r \ {B.center}) ∧
          AnalyticOnNhd ℂ ((∑ i, c i • B.basis i)) (Metric.ball B.center B.radius) := by
  obtain ⟨r, hr, hrB, hregular⟩ := B.exists_puncturedDisc_derivWronskian_ne_zero
  refine ⟨r, hr, hrB, fun y hy hyeq ↦ ?_⟩
  let U : TopologicalSpace.Opens ℂ :=
    ⟨Metric.ball B.center r \ {B.center}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hconn : IsConnected (Metric.ball B.center r \ {B.center}) :=
    TauCeti.isConnected_ball_sdiff_singleton
      (by rw [Complex.rank_real_complex]; norm_num) B.center hr
  obtain ⟨c, hc⟩ := exists_eqOn_sum_smul_of_derivWronskian_ne_zero B.basis U
    hconn.isPreconnected
    (fun i z hz ↦ B.analyticOnNhd_ball i z (Metric.ball_subset_ball hrB hz.1))
    (fun z hz ↦ hregular z hz.1 (by simpa using hz.2)) y hy hyeq
  exact ⟨c, hc, Finset.univ.analyticOnNhd_sum fun i _ ↦ (B.analyticOnNhd_ball i).const_smul⟩

/-- The holomorphic extension of the regular-singularly normalized `j`th coefficient. -/
noncomputable def regularizedMonicCoefficient {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  B.regularizedCramerNumerator j z / (B.regularizedWronskianMatrix z).det

theorem regularizedMonicCoefficient_apply {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) :
    B.regularizedMonicCoefficient j z =
      B.regularizedCramerNumerator j z / (B.regularizedWronskianMatrix z).det :=
  by rw [regularizedMonicCoefficient]

theorem analyticAt_regularizedMonicCoefficient {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) : AnalyticAt ℂ (B.regularizedMonicCoefficient j) B.center := by
  rw [show B.regularizedMonicCoefficient j = _ from funext (B.regularizedMonicCoefficient_apply j)]
  apply (B.analyticAt_regularizedCramerNumerator j).div
    B.analyticAt_det_regularizedWronskianMatrix
  exact B.det_regularizedWronskianMatrix_center_ne_zero

/-- The centre values of the extended coefficients satisfy the regularized Cramer system. -/
private theorem regularizedMonicCoefficient_center_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    ∑ j, B.regularizedWronskianMatrix B.center i j *
        B.regularizedMonicCoefficient j B.center =
      -B.regularizedDerivative i s B.center := by
  let R := B.regularizedWronskianMatrix B.center
  let b : Fin s → ℂ := fun r ↦ -B.regularizedDerivative r s B.center
  have hdet : R.det ≠ 0 := B.det_regularizedWronskianMatrix_center_ne_zero
  simpa only [R, b, regularizedMonicCoefficient_apply,
    regularizedCramerNumerator_apply] using
    Matrix.sum_mul_det_updateCol_div_det R b hdet i

/-- The centre coefficients annihilate the falling-factorial jet at every adapted order. -/
private theorem regularizedMonicCoefficient_center_root_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (B.order i).descFactorial s +
        ∑ j, B.regularizedMonicCoefficient j B.center *
          (B.order i).descFactorial (j : ℕ) = 0 := by
  have hsystem := B.regularizedMonicCoefficient_center_equation i
  rw [regularizedDerivative_apply_center] at hsystem
  simp_rw [regularizedWronskianMatrix_apply_center] at hsystem
  have hscaled : B.leadingCoefficient i *
      ((B.order i).descFactorial s +
        ∑ j, B.regularizedMonicCoefficient j B.center *
          (B.order i).descFactorial (j : ℕ)) = 0 := by
    rw [mul_add, Finset.mul_sum]
    calc
      B.leadingCoefficient i * (B.order i).descFactorial s +
          ∑ j, B.leadingCoefficient i *
            (B.regularizedMonicCoefficient j B.center *
              (B.order i).descFactorial (j : ℕ)) =
        (B.order i).descFactorial s * B.leadingCoefficient i +
          ∑ j, (fallingFactorialMatrix ℂ B.order i j * B.leadingCoefficient i) *
            B.regularizedMonicCoefficient j B.center := by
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
  descPochhammer ℂ s + ∑ j, Polynomial.C (B.regularizedMonicCoefficient j B.center) *
    descPochhammer ℂ (j : ℕ)

theorem coefficientIndicialPolynomial_def {s : ℕ} (B : AdaptedBasis s) :
    B.coefficientIndicialPolynomial =
      descPochhammer ℂ s + ∑ j, Polynomial.C (B.regularizedMonicCoefficient j B.center) *
        descPochhammer ℂ (j : ℕ) :=
  by rw [coefficientIndicialPolynomial]

private theorem eval_order_coefficientIndicialPolynomial_eq_zero {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    B.coefficientIndicialPolynomial.eval (B.order i : ℂ) = 0 := by
  rw [coefficientIndicialPolynomial_def, Polynomial.eval_add, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial]
  exact B.regularizedMonicCoefficient_center_root_equation i

private theorem degree_coefficientIndicialPolynomial_lowerSum_lt {s : ℕ}
    (B : AdaptedBasis s) :
    (∑ j, Polynomial.C (B.regularizedMonicCoefficient j B.center) *
      descPochhammer ℂ (j : ℕ)).degree < (descPochhammer ℂ s).degree := by
  rw [TauCeti.descPochhammer_degree]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 ?_
  intro j _
  calc
    (Polynomial.C (B.regularizedMonicCoefficient j B.center) *
        descPochhammer ℂ (j : ℕ)).degree ≤
        (Polynomial.C (B.regularizedMonicCoefficient j B.center)).degree +
          (descPochhammer ℂ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ (j : WithBot ℕ) := by
      rw [TauCeti.descPochhammer_degree]
      calc
        (Polynomial.C (B.regularizedMonicCoefficient j B.center)).degree + (j : WithBot ℕ) =
            (j : WithBot ℕ) +
              (Polynomial.C (B.regularizedMonicCoefficient j B.center)).degree := add_comm _ _
        _ ≤ (j : WithBot ℕ) + 0 := add_le_add_right Polynomial.degree_C_le _
        _ = (j : WithBot ℕ) := add_zero _
    _ < (s : WithBot ℕ) := by
      exact WithBot.coe_lt_coe.2 j.isLt

private theorem coefficientIndicialPolynomial_monic {s : ℕ} (B : AdaptedBasis s) :
    B.coefficientIndicialPolynomial.Monic := by
  rw [coefficientIndicialPolynomial_def]
  exact (monic_descPochhammer (R := ℂ) s).add_of_left
    B.degree_coefficientIndicialPolynomial_lowerSum_lt

/-- The Cramer coefficient extensions recover exactly the product over the adapted orders. -/
theorem coefficientIndicialPolynomial_eq_indicialPolynomial {s : ℕ} (B : AdaptedBasis s) :
    B.coefficientIndicialPolynomial = indicialPolynomial B.order := by
  have hinjective : Function.Injective (fun i : Fin s ↦ (B.order i : ℂ)) := by
    intro i j hij
    apply B.order_strictMono.injective
    exact Nat.cast_injective hij
  have hdegree :
      B.coefficientIndicialPolynomial.natDegree = (Finset.univ : Finset (Fin s)).card := by
    rw [coefficientIndicialPolynomial_def,
      Polynomial.natDegree_add_eq_left_of_degree_lt
        B.degree_coefficientIndicialPolynomial_lowerSum_lt,
      descPochhammer_natDegree, Finset.card_univ, Fintype.card_fin]
  rw [indicialPolynomial_def, Lagrange.nodal_eq]
  exact Polynomial.eq_prod_X_sub_C_of_monic_of_isRoot
    B.coefficientIndicialPolynomial_monic hdegree hinjective.injOn
    (fun i _ ↦ B.eval_order_coefficientIndicialPolynomial_eq_zero i)

/-- On the punctured neighbourhood, the extension is the regular-singular normalization of the
actual Cramer coefficient. -/
theorem eventually_pow_mul_wronskianMonicCoefficient_eq_regularizedMonicCoefficient {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ,
      (z - B.center) ^ (s - (j : ℕ)) * wronskianMonicCoefficient B.basis j z =
        B.regularizedMonicCoefficient j z := by
  have hR : ∀ᶠ z in nhds B.center, (B.regularizedWronskianMatrix z).det ≠ 0 :=
    B.analyticAt_det_regularizedWronskianMatrix.continuousAt.eventually_ne
      B.det_regularizedWronskianMatrix_center_ne_zero
  filter_upwards [
    (B.eventually_pow_mul_wronskianCramerNumerator_eq_pow_mul_regularizedCramerNumerator
      j).filter_mono nhdsWithin_le_nhds,
    B.eventually_pow_mul_derivWronskian_eq_pow_mul_det.filter_mono nhdsWithin_le_nhds,
    B.eventually_derivWronskian_ne_zero,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hw hW hRz hz
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  let T := ∑ k : Fin s, (k : ℕ)
  let S := ∑ i, B.order i
  let d := s - (j : ℕ)
  have hc' : (z - B.center) ^ T *
      ((z - B.center) ^ d * wronskianCramerNumerator B.basis j z) =
        (z - B.center) ^ S * B.regularizedCramerNumerator j z := by
    simpa only [T, S, d, pow_add, mul_assoc] using hc
  have hcrossScaled :
      (z - B.center) ^ (T + S) *
          (((z - B.center) ^ d * wronskianCramerNumerator B.basis j z) *
            (B.regularizedWronskianMatrix z).det) =
        (z - B.center) ^ (T + S) *
          (B.regularizedCramerNumerator j z * derivWronskian B.basis z) := by
    calc
      _ = ((z - B.center) ^ T *
            ((z - B.center) ^ d * wronskianCramerNumerator B.basis j z)) *
          ((z - B.center) ^ S * (B.regularizedWronskianMatrix z).det) := by
            rw [pow_add]
            ring
      _ = ((z - B.center) ^ S * B.regularizedCramerNumerator j z) *
          ((z - B.center) ^ T * derivWronskian B.basis z) := by
            rw [hc', hw]
      _ = _ := by
            rw [pow_add]
            ring
  have hcross :
      ((z - B.center) ^ d * wronskianCramerNumerator B.basis j z) *
          (B.regularizedWronskianMatrix z).det =
        B.regularizedCramerNumerator j z * derivWronskian B.basis z :=
    mul_left_cancel₀ (pow_ne_zero _ ht) hcrossScaled
  rw [wronskianMonicCoefficient_apply, regularizedMonicCoefficient_apply]
  field_simp [hW, hRz]
  simpa only [d] using hcross.trans (mul_comm _ _)

/-- A coefficient with nonnegative meromorphic order has zero regular-singular residue.
Only the punctured germ is used, so its assigned value at the centre is irrelevant. -/
theorem regularizedMonicCoefficient_center_eq_zero_of_meromorphicOrderAt_nonneg {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s)
    (h : 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center) :
    B.regularizedMonicCoefficient j B.center = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (TauCeti.meromorphicAt_wronskianMonicCoefficient B.analyticAt_center j) h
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
  have hrhs := (B.analyticAt_regularizedMonicCoefficient j).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  exact (tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (B.eventually_pow_mul_wronskianMonicCoefficient_eq_regularizedMonicCoefficient j)).symm

private theorem order_lt_of_derivWronskian_center_ne_zero {s : ℕ}
    (B : AdaptedBasis s)
    (hdet : derivWronskian B.basis B.center ≠ 0) (i : Fin s) : B.order i < s := by
  by_contra hi
  apply hdet
  rw [← det_wronskianMatrix]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  rw [wronskianMatrix_apply]
  exact B.iteratedDeriv_center_eq_zero_of_lt_order i (j.isLt.trans_le (Nat.le_of_not_gt hi))

/-- The Wronskian of an adapted basis is nonzero at the centre exactly for the consecutive order
sequence; equivalently, the initial-jet evaluation map at the centre is invertible. -/
theorem derivWronskian_center_ne_zero_iff {s : ℕ} (B : AdaptedBasis s) :
    derivWronskian B.basis B.center ≠ 0 ↔ ∀ i, B.order i = i := by
  constructor
  · exact fun hdet ↦
      B.order_strictMono.eq_index_of_forall_lt
        (B.order_lt_of_derivWronskian_center_ne_zero hdet)
  · intro horder
    have htri : (wronskianMatrix B.basis B.center).IsUpperTriangular := by
      intro i k hki
      rw [wronskianMatrix_apply]
      apply B.iteratedDeriv_center_eq_zero_of_lt_order
      simpa [horder i] using hki
    rw [← det_wronskianMatrix, htri.det_ne_zero_iff]
    intro i
    rw [Matrix.diag_apply, wronskianMatrix_apply]
    simpa only [horder i] using B.iteratedDeriv_order_center_ne_zero i

/-- Removability is equivalently nonvanishing of the ordinary Wronskian at the centre, that is,
invertibility of the initial-jet evaluation map there. -/
theorem forall_wronskianMonicCoefficient_removable_iff_derivWronskian_center_ne_zero {s : ℕ}
    (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      wronskianMonicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      derivWronskian B.basis B.center ≠ 0 :=
  TauCeti.forall_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero B.basis B.center
    B.analyticAt_center B.eventually_derivWronskian_ne_zero

/-- Every coefficient's punctured germ at the centre extends analytically exactly when the
adapted orders are consecutive, `B.order i = i` for all `i`. -/
theorem forall_wronskianMonicCoefficient_removable_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      wronskianMonicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      ∀ i, B.order i = i :=
  B.forall_wronskianMonicCoefficient_removable_iff_derivWronskian_center_ne_zero.trans
    B.derivWronskian_center_ne_zero_iff

/-- All coefficient germs have nonnegative order exactly for consecutive adapted orders. -/
theorem forall_meromorphicOrderAt_wronskianMonicCoefficient_nonneg_iff
    {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  rw [← B.forall_wronskianMonicCoefficient_removable_iff]
  exact forall_congr' fun j ↦ by
    have h := TauCeti.meromorphicAt_wronskianMonicCoefficient B.analyticAt_center j
    exact h.meromorphicOrderAt_nonneg_iff

/-- Every coefficient is analytic at the centre exactly when the adapted orders are
consecutive. -/
theorem forall_analyticAt_wronskianMonicCoefficient_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, AnalyticAt ℂ (wronskianMonicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · exact fun hall ↦ B.forall_wronskianMonicCoefficient_removable_iff.mp
      fun j ↦ ⟨_, hall j, .rfl⟩
  · intro horder j
    exact TauCeti.analyticAt_wronskianMonicCoefficient B.analyticAt_center j
      (B.derivWronskian_center_ne_zero_iff.mpr horder)

/-- A nonconsecutive adapted order sequence produces an actual nonremovable meromorphic pole. -/
theorem exists_meromorphicOrderAt_wronskianMonicCoefficient_neg {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, MeromorphicAt (wronskianMonicCoefficient B.basis j) B.center ∧
      meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center < 0 := by
  have h : ¬∀ j, 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center := by
    intro hall
    obtain ⟨i, hi⟩ := horder
    exact hi (B.forall_meromorphicOrderAt_wronskianMonicCoefficient_nonneg_iff.mp hall i)
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, TauCeti.meromorphicAt_wronskianMonicCoefficient B.analyticAt_center j, hj⟩

/-- The exact Wronskian order is the adapted-order sum minus the universal derivative shift. -/
theorem analyticOrderAt_derivWronskian {s : ℕ} (B : AdaptedBasis s) :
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

end AdaptedBasis

end
end ApparentSingularity
end TauCeti
