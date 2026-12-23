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
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Solution space and removability at an apparent singularity

This module proves that the analytic solutions on a sufficiently small punctured disc are exactly
the constant combinations of an adapted basis.  It identifies the indicial polynomial from the
regularized coefficients, characterizes removability by consecutive leading orders and by a
nonzero Wronskian at the centre, proves a genuine negative-order pole for nonconsecutive orders,
and computes the exact analytic order of the Wronskian.
-/

open scoped BigOperators

namespace TauCeti
namespace ApparentSingularity

public noncomputable section

open TauCeti (derivWronskian)

/-- Every adapted basis vector satisfies the constructed equation throughout the same punctured
neighbourhood. -/
theorem eventually_basis_satisfies_monicEquation {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ, ∀ i,
      iteratedDeriv s (B.basis i) z +
        ∑ j, wronskianMonicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
  filter_upwards [eventually_derivWronskian_ne_zero B] with z hz
  exact fun i ↦
    TauCeti.basis_satisfies_monicEquation_of_derivWronskian_ne_zero B.basis z hz i

/-- A scalar function obtained as a constant linear combination of a finite family. -/
@[expose] noncomputable def basisCombination {s : ℕ} (f : Fin s → ℂ → ℂ)
    (c : Fin s → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * f i z

@[simp] theorem basisCombination_apply {s : ℕ} (f : Fin s → ℂ → ℂ)
    (c : Fin s → ℂ) (z : ℂ) : basisCombination f c z = ∑ i, c i * f i z :=
  rfl

/-- A constant linear combination of a pointwise analytic finite family is analytic. -/
theorem analyticOnNhd_basisCombination {s : ℕ} {f : Fin s → ℂ → ℂ} {U : Set ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (c : Fin s → ℂ) :
    AnalyticOnNhd ℂ (basisCombination f c) U := by
  intro z hz
  have hsum : AnalyticAt ℂ (∑ i : Fin s, fun w ↦ c i * f i w) z := by
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul (hf i z hz)
  apply hsum.congr
  exact Filter.Eventually.of_forall fun w ↦ by simp [basisCombination_apply, Finset.sum_apply]

/-- On a punctured ball where the Wronskian of an analytic family is nonzero, the full analytic
solution space of its Cramer equation is exactly its constant span. -/
theorem full_solution_space_on_puncturedBall {s : ℕ} (f : Fin s → ℂ → ℂ)
    (center : ℂ) (r : ℝ) (V : Set ℂ) (hr : 0 < r)
    (hball : Metric.ball center r ⊆ V) (hf : ∀ i, AnalyticOnNhd ℂ (f i) V)
    (hregular : ∀ z ∈ Metric.ball center r, z ≠ center → derivWronskian f z ≠ 0) :
    (∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball center r \ {center},
      iteratedDeriv s (basisCombination f c) z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) (basisCombination f c) z = 0) ∧
    ∀ y : ℂ → ℂ, AnalyticOnNhd ℂ y (Metric.ball center r \ {center}) →
      (∀ z ∈ Metric.ball center r \ {center}, iteratedDeriv s y z +
        ∑ j, wronskianMonicCoefficient f j z * iteratedDeriv (j : ℕ) y z = 0) →
      ∃ c : Fin s → ℂ, Set.EqOn y (basisCombination f c)
        (Metric.ball center r \ {center}) ∧ AnalyticOnNhd ℂ (basisCombination f c) V := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨fun c z _ ↦ by simp [basisCombination_apply], fun y _ hyeq ↦
      ⟨0, fun z hz ↦ by simpa [basisCombination_apply] using hyeq z hz,
        analyticOnNhd_basisCombination hf 0⟩⟩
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
      fun z hz ↦ TauCeti.basis_satisfies_monicEquation_of_derivWronskian_ne_zero
        f z (hdet z hz) i⟩
  have hcomb_eq (c : Fin (n + 1) → ℂ) : basisCombination f c = ∑ i, c i • f i := by
    funext z
    simp [basisCombination_apply, Finset.sum_apply]
  have hcomb (c : Fin (n + 1) → ℂ) : E.IsSolution (basisCombination f c) := by
    rw [hcomb_eq]
    exact Finset.sum_induction _ E.IsSolution (fun _ _ hf hg ↦ hf.add hg)
      E.isSolution_zero fun i _ ↦ (hB i).const_smul (c i)
  refine ⟨fun c ↦ ((hsol _).1 (hcomb c)).2, fun y hy hyeq ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := hconn.nonempty
  obtain ⟨c, hc, -⟩ := TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero
    hconn.isPreconnected hB hz₁ (hdet z₁ hz₁) ((hsol y).2 ⟨hy, hyeq⟩)
  exact ⟨c, by rwa [hcomb_eq], analyticOnNhd_basisCombination hf c⟩

/-- An adapted family has such a full solution space on a sufficiently small punctured ball. -/
theorem exists_puncturedDisc_full_solution_space {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      (∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball B.center r \ {B.center},
        iteratedDeriv s (basisCombination B.basis c) z +
          ∑ j, wronskianMonicCoefficient B.basis j z *
            iteratedDeriv (j : ℕ) (basisCombination B.basis c) z = 0) ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball B.center r \ {B.center}) →
        (∀ z ∈ Metric.ball B.center r \ {B.center}, iteratedDeriv s f z +
          ∑ j, wronskianMonicCoefficient B.basis j z * iteratedDeriv (j : ℕ) f z = 0) →
        ∃ c : Fin s → ℂ, Set.EqOn f (basisCombination B.basis c)
          (Metric.ball B.center r \ {B.center}) ∧
          AnalyticOnNhd ℂ (basisCombination B.basis c) (Metric.ball B.center B.radius) := by
  obtain ⟨r, hr, hrB, hregular⟩ := exists_puncturedDisc_derivWronskian_ne_zero B
  refine ⟨r, hr, hrB, ?_⟩
  exact full_solution_space_on_puncturedBall B.basis B.center r
    (Metric.ball B.center B.radius) hr (Metric.ball_subset_ball hrB)
    (fun i ↦ B.analyticOnNhd_ball i) hregular

/-- The holomorphic extension of the regular-singularly normalized `j`th coefficient. -/
@[expose] noncomputable def regularizedMonicCoefficient {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  regularizedCramerNumerator B j z / (regularizedWronskianMatrix B z).det

@[simp] theorem regularizedMonicCoefficient_apply {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) :
    regularizedMonicCoefficient B j z =
      regularizedCramerNumerator B j z / (regularizedWronskianMatrix B z).det :=
  rfl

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
          ∑ j, (fallingFactorialMatrix B.order i j * B.leadingCoefficient i) *
            regularizedMonicCoefficient B j B.center := by
              apply congrArg₂ (· + ·)
              · ring
              · apply Finset.sum_congr rfl
                intro j _
                change _ = (((B.order i).descFactorial (j : ℕ) : ℂ) * _) * _
                ring
      _ = 0 := by rw [hsystem]; ring
  exact (mul_eq_zero.mp hscaled).resolve_left (B.leadingCoefficient_ne_zero i)

/-- The indicial polynomial read directly from the centre values of the normalized Cramer
coefficients. -/
@[expose] noncomputable def coefficientIndicialPolynomial {s : ℕ}
    (B : AdaptedBasis s) : Polynomial ℂ :=
  descPochhammer ℂ s + ∑ j, Polynomial.C (regularizedMonicCoefficient B j B.center) *
    descPochhammer ℂ (j : ℕ)

theorem coefficientIndicialPolynomial_def {s : ℕ} (B : AdaptedBasis s) :
    coefficientIndicialPolynomial B =
      descPochhammer ℂ s + ∑ j, Polynomial.C (regularizedMonicCoefficient B j B.center) *
        descPochhammer ℂ (j : ℕ) :=
  rfl

private theorem eval_order_coefficientIndicialPolynomial_eq_zero {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (coefficientIndicialPolynomial B).eval (B.order i : ℂ) = 0 := by
  rw [coefficientIndicialPolynomial_def, Polynomial.eval_add, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial]
  exact regularizedMonicCoefficient_center_root_equation B i

private theorem coefficientIndicialPolynomial_monic {s : ℕ} (B : AdaptedBasis s) :
    (coefficientIndicialPolynomial B).Monic := by
  apply (monic_descPochhammer ℂ s).add_of_left
  rw [Polynomial.degree_eq_natDegree (monic_descPochhammer ℂ s).ne_zero,
    descPochhammer_natDegree]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 ?_
  intro j _
  calc
    (Polynomial.C (regularizedMonicCoefficient B j B.center) *
        descPochhammer ℂ (j : ℕ)).degree ≤
        (Polynomial.C (regularizedMonicCoefficient B j B.center)).degree +
          (descPochhammer ℂ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ (j : WithBot ℕ) := by
      simpa only [zero_add] using add_le_add Polynomial.degree_C_le
        (le_of_eq ((Polynomial.degree_eq_natDegree
          (monic_descPochhammer ℂ (j : ℕ)).ne_zero).trans
            (congrArg WithBot.some (descPochhammer_natDegree ℂ (j : ℕ)))))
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
theorem eventually_pow_mul_monicCoefficient_eq_extension {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ,
      (z - B.center) ^ (s - (j : ℕ)) * wronskianMonicCoefficient B.basis j z =
        regularizedMonicCoefficient B j z := by
  have hR : ∀ᶠ z in nhds B.center, (regularizedWronskianMatrix B z).det ≠ 0 :=
    (analyticAt_det_regularizedWronskianMatrix B).continuousAt.eventually_ne
      (det_regularizedWronskianMatrix_center_ne_zero B)
  filter_upwards [
    (eventually_cramerNumerator_factorization B j).filter_mono nhdsWithin_le_nhds,
    (eventually_derivWronskian_factorization B).filter_mono nhdsWithin_le_nhds,
    eventually_derivWronskian_ne_zero B,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hw hW hRz hz
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  let T := ∑ k : Fin s, (k : ℕ)
  let S := ∑ i, B.order i
  let d := s - (j : ℕ)
  have hc' : (z - B.center) ^ T *
      ((z - B.center) ^ d * cramerNumerator B.basis j z) =
        (z - B.center) ^ S * regularizedCramerNumerator B j z := by
    rw [cramerColumnOrder_eq] at hc
    simpa only [T, S, d, pow_add, mul_assoc] using hc
  have hcrossScaled :
      (z - B.center) ^ (T + S) *
          (((z - B.center) ^ d * cramerNumerator B.basis j z) *
            (regularizedWronskianMatrix B z).det) =
        (z - B.center) ^ (T + S) *
          (regularizedCramerNumerator B j z * derivWronskian B.basis z) := by
    calc
      _ = ((z - B.center) ^ T *
            ((z - B.center) ^ d * cramerNumerator B.basis j z)) *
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
      ((z - B.center) ^ d * cramerNumerator B.basis j z) *
          (regularizedWronskianMatrix B z).det =
        regularizedCramerNumerator B j z * derivWronskian B.basis z :=
    mul_left_cancel₀ (pow_ne_zero _ ht) hcrossScaled
  rw [wronskianMonicCoefficient_apply, regularizedMonicCoefficient_apply]
  field_simp [hW, hRz]
  simpa only [d] using hcross.trans (mul_comm _ _)

/-- Every Cramer coefficient is meromorphic at the apparent singularity. -/
theorem meromorphicAt_monicCoefficient {s : ℕ} (B : AdaptedBasis s) (j : Fin s) :
    MeromorphicAt (wronskianMonicCoefficient B.basis j) B.center := by
  have h := (analyticAt_cramerNumerator B j).meromorphicAt.div
    B.analyticAt_derivWronskian.meromorphicAt
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ rfl

/-- A coefficient with nonnegative meromorphic order has zero regular-singular residue.
Only the punctured germ is used, so its assigned value at the centre is irrelevant. -/
theorem regularizedMonicCoefficient_center_eq_zero_of_meromorphicOrderAt_nonneg {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s)
    (h : 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center) :
    regularizedMonicCoefficient B j B.center = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (meromorphicAt_monicCoefficient B j) h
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
    (eventually_pow_mul_monicCoefficient_eq_extension B j)).symm

/-- A strictly increasing sequence of `s` natural numbers all below `s` is `0, 1, …, s - 1`. -/
theorem eq_index_of_strictMono_of_forall_lt {s : ℕ} {ν : Fin s → ℕ} (hν : StrictMono ν)
    (hlt : ∀ i, ν i < s) (i : Fin s) : ν i = i := by
  let g : Fin s → Fin s := fun j ↦ ⟨ν j, hlt j⟩
  have hg : StrictMono g := fun _ _ hij ↦ hν hij
  exact congrArg Fin.val (congrFun hg.eq_id i)

private theorem orders_eq_indices_of_extension_center_zero {s : ℕ} (B : AdaptedBasis s)
    (hzero : ∀ j, regularizedMonicCoefficient B j B.center = 0) :
    ∀ i, B.order i = i := by
  have hzero' : ∀ j,
      regularizedCramerNumerator B j B.center /
        (regularizedWronskianMatrix B B.center).det = 0 := by
    simpa only [regularizedMonicCoefficient_apply] using hzero
  have hcoefficient : coefficientIndicialPolynomial B = descPochhammer ℂ s := by
    rw [coefficientIndicialPolynomial_def]
    simp [hzero']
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
  exact eq_index_of_strictMono_of_forall_lt B.order_strictMono hlt

private theorem AdaptedBasis.order_lt_of_derivWronskian_center_ne_zero {s : ℕ}
    (B : AdaptedBasis s)
    (hdet : derivWronskian B.basis B.center ≠ 0) (i : Fin s) : B.order i < s := by
  by_contra hi
  apply hdet
  rw [← det_wronskianMatrix]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact B.lowerJet_eq_zero i (j.isLt.trans_le (Nat.le_of_not_gt hi))

/-- The Wronskian of an adapted basis is nonzero at the centre exactly for the consecutive order
sequence; equivalently, the initial-jet evaluation map at the centre is invertible. -/
theorem AdaptedBasis.derivWronskian_center_ne_zero_iff {s : ℕ} (B : AdaptedBasis s) :
    derivWronskian B.basis B.center ≠ 0 ↔ ∀ i, B.order i = i := by
  constructor
  · exact fun hdet ↦
      eq_index_of_strictMono_of_forall_lt B.order_strictMono
        (B.order_lt_of_derivWronskian_center_ne_zero hdet)
  · intro horder
    have htri : (wronskianMatrix B.basis B.center).IsUpperTriangular := by
      intro i k hki
      apply B.lowerJet_eq_zero
      simpa [horder i] using hki
    rw [← det_wronskianMatrix, htri.det_ne_zero_iff]
    intro i
    rw [Matrix.diag_apply, wronskianMatrix_apply]
    simpa only [horder i] using B.leadingJet_ne_zero i

/-- Pointwise analyticity of all ordinary coefficients is equivalent to consecutive orders. -/
theorem all_monicCoefficient_analyticAt_iff {s : ℕ} (B : AdaptedBasis s) :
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
    exact (analyticAt_cramerNumerator B j).div B.analyticAt_derivWronskian hdet

/-- All coefficient germs have nonnegative order exactly for consecutive adapted orders. -/
theorem forall_meromorphicOrderAt_monicCoefficient_nonneg_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, regularizedMonicCoefficient B j B.center = 0 :=
      fun j ↦ regularizedMonicCoefficient_center_eq_zero_of_meromorphicOrderAt_nonneg B j (hall j)
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    exact ((all_monicCoefficient_analyticAt_iff B).mpr horder j).meromorphicOrderAt_nonneg

/-- Removability means an analytic extension of each coefficient's punctured germ. -/
theorem all_monicCoefficient_removable_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      wronskianMonicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      ∀ i, B.order i = i := by
  rw [← forall_meromorphicOrderAt_monicCoefficient_nonneg_iff B]
  exact forall_congr' fun j ↦
    (meromorphicAt_monicCoefficient B j).meromorphicOrderAt_nonneg_iff.symm

/-- A nonconsecutive adapted order sequence produces an actual nonremovable meromorphic pole. -/
theorem exists_monicCoefficient_pole_of_nonconsecutive {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, MeromorphicAt (wronskianMonicCoefficient B.basis j) B.center ∧
      meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center < 0 := by
  have h : ¬∀ j, 0 ≤ meromorphicOrderAt (wronskianMonicCoefficient B.basis j) B.center := by
    intro hall
    obtain ⟨i, hi⟩ := horder
    exact hi ((forall_meromorphicOrderAt_monicCoefficient_nonneg_iff B).mp hall i)
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, meromorphicAt_monicCoefficient B j, hj⟩

/-- Nonvanishing on a punctured neighbourhood rules out infinite analytic order. -/
private theorem analyticOrderAt_ne_top_of_eventually_ne_zero {g : ℂ → ℂ} {center : ℂ}
    (hpunct : ∀ᶠ z in nhdsWithin center {center}ᶜ, g z ≠ 0) :
    analyticOrderAt g center ≠ ⊤ := by
  intro htop
  have hzero : ∀ᶠ z in nhdsWithin center {center}ᶜ, g z = 0 :=
    (analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds
  have hfalse : ∀ᶠ _ in nhdsWithin center {center}ᶜ, False :=
    (hzero.and hpunct).mono fun _ ⟨hz, hnz⟩ ↦ hnz hz
  exact hfalse.exists.choose_spec

/-- At a finite positive-order zero, the negative logarithmic derivative has a simple pole. -/
private theorem meromorphicOrderAt_neg_deriv_div_self_eq_neg_one {g : ℂ → ℂ} {center : ℂ}
    (hg : AnalyticAt ℂ g center) (hzero : g center = 0)
    (hfinite : analyticOrderAt g center ≠ ⊤) :
    meromorphicOrderAt (fun z ↦ -(deriv g z / g z)) center = (-1 : ℤ) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hm0 : (m : ℕ∞) ≠ 0 := by
    intro hmzero
    have horder0 : analyticOrderAt g center = 0 := hm.symm.trans hmzero
    rcases analyticOrderAt_eq_zero.mp horder0 with hnot | hne
    · exact hnot hg
    · exact hne hzero
  have hg_order : meromorphicOrderAt g center = (m : WithTop ℤ) := by
    rw [hg.meromorphicOrderAt_eq, ← hm]
    simp
  have hderiv_order : meromorphicOrderAt (deriv g) center = ((m : ℤ) - 1 : WithTop ℤ) :=
    meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hm0) hg_order
  calc
    _ = meromorphicOrderAt (fun z ↦ deriv g z / g z) center := by
      change meromorphicOrderAt (-(fun z ↦ deriv g z / g z)) center = _
      exact (meromorphicOrderAt_neg (f := fun z ↦ deriv g z / g z) (x := center)).symm
    _ = _ := by
      rw [fun_meromorphicOrderAt_div hg.deriv.meromorphicAt hg.meromorphicAt,
        hderiv_order, hg_order]
      have hmn : m ≠ 0 := by exact_mod_cast hm0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmn
      have hz : (m.succ : ℤ) - 1 - (m.succ : ℤ) = -1 := by omega
      change (((m.succ : ℤ) - 1 - (m.succ : ℤ) : ℤ) : WithTop ℤ) =
        ((-1 : ℤ) : WithTop ℤ)
      exact congrArg (fun z : ℤ ↦ (z : WithTop ℤ)) hz

/-- Analytic extensions of all Cramer coefficients prevent a Wronskian zero. -/
private theorem derivWronskian_ne_zero_of_forall_monicCoefficient_removable {n : ℕ}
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
      fun z ↦ -(deriv (derivWronskian f) z / derivWronskian f z) := by
    filter_upwards [hpunct, hf_eventually.filter_mono nhdsWithin_le_nhds] with z hWz hfz
    have heq := fun i ↦
      TauCeti.basis_satisfies_monicEquation_of_derivWronskian_ne_zero f z hWz i
    have hderiv := TauCeti.hasDerivAt_derivWronskian_of_iteratedDeriv_add_sum_eq_zero
      (f := f) (x := z) (c := fun j ↦ wronskianMonicCoefficient f j z)
      (fun i k _ ↦ by simpa only [iteratedDeriv_eq_iterate] using
        ((hfz i).iterated_deriv k).differentiableAt) heq
    rw [hderiv.deriv]
    field_simp
  have hcoefficient_nonneg :
      0 ≤ meromorphicOrderAt (wronskianMonicCoefficient f (Fin.last n)) center := by
    rw [meromorphicOrderAt_congr hag]
    exact hg.meromorphicOrderAt_nonneg
  have hW_analytic : AnalyticAt ℂ (derivWronskian f) center :=
    TauCeti.analyticAt_derivWronskian hf
  have hquot_formula := meromorphicOrderAt_neg_deriv_div_self_eq_neg_one hW_analytic hzero
    (analyticOrderAt_ne_top_of_eventually_ne_zero hpunct)
  rw [(meromorphicOrderAt_congr hquot).trans hquot_formula] at hcoefficient_nonneg
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (neg_one_lt_zero : (-1 : ℤ) < 0)))
    hcoefficient_nonneg

/-- For an arbitrary analytic family whose Wronskian is nonzero on a punctured neighbourhood,
all Cramer coefficients extend analytically exactly when the Wronskian does not vanish at the
centre. -/
theorem forall_monicCoefficient_removable_iff_derivWronskian_ne_zero {s : ℕ}
    (f : Fin s → ℂ → ℂ) (center : ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) center)
    (hpunct : ∀ᶠ z in nhdsWithin center {center}ᶜ, derivWronskian f z ≠ 0) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g center ∧
      wronskianMonicCoefficient f j =ᶠ[nhdsWithin center {center}ᶜ] g) ↔
      derivWronskian f center ≠ 0 := by
  constructor
  · intro hall
    rcases s with _ | n
    · simp
    · exact derivWronskian_ne_zero_of_forall_monicCoefficient_removable f center hf hpunct hall
  · intro hW j
    refine ⟨wronskianMonicCoefficient f j,
      TauCeti.analyticAt_wronskianMonicCoefficient hf j hW, Filter.EventuallyEq.rfl⟩

/-- Removability is equivalently nonvanishing of the ordinary Wronskian at the centre, that is,
invertibility of the initial-jet evaluation map there. -/
theorem all_monicCoefficient_removable_iff_derivWronskian_ne_zero {s : ℕ}
    (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      wronskianMonicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      derivWronskian B.basis B.center ≠ 0 :=
  forall_monicCoefficient_removable_iff_derivWronskian_ne_zero B.basis B.center
    B.analyticAt_center (eventually_derivWronskian_ne_zero B)

theorem index_le_of_strictMono {s : ℕ} {ν : Fin s → ℕ} (hν : StrictMono ν) (i : Fin s) :
    (i : ℕ) ≤ ν i := by
  induction h : i.val generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      let j : Fin s := ⟨n, by omega⟩
      have hji : j < i := by
        rw [Fin.lt_def]
        dsimp only [j]
        omega
      have hprev : n ≤ ν j := by
        simpa [j] using ih j rfl
      have hlt := hν hji
      omega

theorem sum_index_le_sum_of_strictMono {s : ℕ} {ν : Fin s → ℕ} (hν : StrictMono ν) :
    (∑ i : Fin s, (i : ℕ)) ≤ ∑ i, ν i :=
  Finset.sum_le_sum fun i _ ↦ index_le_of_strictMono hν i

/-- The exact Wronskian order is the adapted-order sum minus the universal derivative shift. -/
theorem AdaptedBasis.analyticOrderAt_derivWronskian {s : ℕ} (B : AdaptedBasis s) :
    analyticOrderAt (derivWronskian B.basis) B.center =
      ((∑ i, B.order i) - s * (s - 1) / 2 : ℕ) := by
  let T := ∑ i : Fin s, (i : ℕ)
  let S := ∑ i, B.order i
  have hle : T ≤ S := sum_index_le_sum_of_strictMono B.order_strictMono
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
