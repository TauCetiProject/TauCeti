/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Core
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.ODE.Complex.Wronskian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Analytic continuation for the exact apparent-singularity criterion

This module proves exhaustion of the actual local solution space on a punctured disc, using the
spanning criterion `TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero`
and the connectedness of punctured balls `TauCeti.isConnected_ball_sdiff_singleton`, together with
coefficient extension and finite-jet removability criteria.
-/

open scoped BigOperators Manifold

namespace ModularForm
namespace ApparentSingularity

@[expose] public noncomputable section

open TauCeti (derivWronskian)

/-- Every adapted basis vector satisfies the constructed equation throughout the same punctured
neighbourhood. -/
theorem eventually_basis_satisfies_monicEquation {s : ℕ} (B : AdaptedBasis s) :
    ∀ᶠ z in nhdsWithin B.center {B.center}ᶜ, ∀ i,
      iteratedDeriv s (B.basis i) z +
        ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) (B.basis i) z = 0 := by
  filter_upwards [eventually_derivWronskian_ne_zero B] with z hz
  exact fun i ↦ basis_satisfies_monicEquation_of_det_ne_zero B z hz i

/-- A scalar function obtained as a constant linear combination of the adapted basis. -/
noncomputable def basisCombination {s : ℕ} (B : AdaptedBasis s) (c : Fin s → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * B.basis i z

/-- A constant linear combination of an adapted basis is analytic on its full input disc. -/
theorem basisCombination_analyticOn_disc {s : ℕ} (B : AdaptedBasis s) (c : Fin s → ℂ) :
    AnalyticOnNhd ℂ (basisCombination B c) (Metric.ball B.center B.radius) := by
  intro z hz
  have hsum : AnalyticAt ℂ (∑ i : Fin s, fun w ↦ c i * B.basis i w) z := by
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul (B.analyticOn_disc i z hz)
  apply hsum.congr
  exact Filter.Eventually.of_forall fun w ↦ by simp [basisCombination, Finset.sum_apply]

/-- On a sufficiently small punctured disc, the full analytic solution space of the constructed
monic equation is exactly the span of the adapted basis.  In particular every such solution is
the restriction of a function analytic across the apparent singularity. -/
theorem exists_puncturedDisc_full_solution_space {s : ℕ} (B : AdaptedBasis s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ B.radius ∧
      (∀ c : Fin s → ℂ, ∀ z ∈ Metric.ball B.center r \ {B.center},
        iteratedDeriv s (basisCombination B c) z +
          ∑ j, monicCoefficient B.basis j z *
            iteratedDeriv (j : ℕ) (basisCombination B c) z = 0) ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball B.center r \ {B.center}) →
        (∀ z ∈ Metric.ball B.center r \ {B.center},
          iteratedDeriv s f z +
            ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) f z = 0) →
        ∃ c : Fin s → ℂ,
          Set.EqOn f (basisCombination B c) (Metric.ball B.center r \ {B.center}) ∧
          AnalyticOnNhd ℂ (basisCombination B c) (Metric.ball B.center B.radius) := by
  obtain ⟨r, hr, hrB, hregular⟩ := exists_puncturedDisc_derivWronskian_ne_zero B
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨r, hr, hrB, fun c z _ ↦ by simp [basisCombination], fun f _ hfeq ↦
      ⟨0, fun z hz ↦ by simpa [basisCombination] using hfeq z hz,
        basisCombination_analyticOn_disc B 0⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs.ne'
  have hconn : IsConnected (Metric.ball B.center r \ {B.center}) :=
    TauCeti.isConnected_ball_sdiff_singleton
      (by rw [Complex.rank_real_complex]; norm_num) B.center hr
  let U : TopologicalSpace.Opens ℂ :=
    ⟨Metric.ball B.center r \ {B.center}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hU_disc : (U : Set ℂ) ⊆ Metric.ball B.center B.radius := fun z hz ↦
    Metric.ball_subset_ball hrB hz.1
  have hdet : ∀ z ∈ U, derivWronskian B.basis z ≠ 0 := fun z hz ↦
    hregular z hz.1 (by simpa using hz.2)
  have ha : ∀ j, DifferentiableOn ℂ (monicCoefficient B.basis j) U := fun j z hz ↦
    (monicCoefficient_analyticAt_of_mem_disc_of_det_ne_zero B j (hU_disc hz)
      (hdet z hz)).differentiableAt.differentiableWithinAt
  let E : TauCeti.LinearEquation U (n + 1) :=
    ⟨hs, fun j ↦ TauCeti.HolomorphicFunctions.of U (monicCoefficient B.basis j) (ha j)⟩
  have hsol (y : ℂ → ℂ) : E.IsSolution y ↔ AnalyticOnNhd ℂ y U ∧ ∀ z ∈ U,
      iteratedDeriv (n + 1) y z +
        ∑ j, monicCoefficient B.basis j z * iteratedDeriv (j : ℕ) y z = 0 := by
    rw [TauCeti.LinearEquation.isSolution_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
    simp only [E, TauCeti.HolomorphicFunctions.extend_of (ha _) hz]
  have hB (i : Fin (n + 1)) : E.IsSolution (B.basis i) := (hsol _).2
    ⟨fun z hz ↦ B.analyticOn_disc i z (hU_disc hz),
      fun z hz ↦ basis_satisfies_monicEquation_of_det_ne_zero B z (hdet z hz) i⟩
  have hcomb_eq (c : Fin (n + 1) → ℂ) : basisCombination B c = ∑ i, c i • B.basis i := by
    funext z
    simp [basisCombination, Finset.sum_apply]
  have hcomb (c : Fin (n + 1) → ℂ) : E.IsSolution (basisCombination B c) := by
    rw [hcomb_eq]
    exact Finset.sum_induction _ E.IsSolution (fun _ _ hf hg ↦ hf.add hg)
      E.isSolution_zero fun i _ ↦ (hB i).const_smul (c i)
  refine ⟨r, hr, hrB, fun c ↦ ((hsol _).1 (hcomb c)).2, fun f hf hfeq ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := hconn.nonempty
  obtain ⟨c, hc, -⟩ := TauCeti.LinearEquation.existsUnique_eqOn_sum_smul_of_derivWronskian_ne_zero
    hconn.isPreconnected hB hz₁ (hdet z₁ hz₁) ((hsol f).2 ⟨hf, hfeq⟩)
  exact ⟨c, by rwa [hcomb_eq], basisCombination_analyticOn_disc B c⟩

/-- The holomorphic extension of the regular-singularly normalized `j`th coefficient. -/
noncomputable def monicCoefficientExtension {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) (z : ℂ) : ℂ :=
  regularizedCramerNumerator B j z / (regularizedWronskianMatrix B z).det

theorem monicCoefficientExtension_analyticAt {s : ℕ} (B : AdaptedBasis s)
    (j : Fin s) : AnalyticAt ℂ (monicCoefficientExtension B j) B.center := by
  apply (regularizedCramerNumerator_analyticAt B j).div
    (det_regularizedWronskianMatrix_analyticAt B)
  exact det_regularizedWronskianMatrix_center_ne_zero B

/-- The centre values of the extended coefficients satisfy the regularized Cramer system. -/
theorem monicCoefficientExtension_center_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    ∑ j, regularizedWronskianMatrix B B.center i j *
        monicCoefficientExtension B j B.center =
      -regularizedDerivative B i s B.center := by
  let R := regularizedWronskianMatrix B B.center
  let b : Fin s → ℂ := fun r ↦ -regularizedDerivative B r s B.center
  have hdet : R.det ≠ 0 := det_regularizedWronskianMatrix_center_ne_zero B
  have hcramer := congrFun (Matrix.mulVec_cramer R b) i
  have hdiv : (∑ j, R i j * Matrix.cramer R b j) / R.det = b i := by
    apply (div_eq_iff hdet).2
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hcramer
  change (∑ j, R i j *
      (regularizedCramerNumerator B j B.center / R.det)) = b i
  rw [← hdiv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_div_assoc]
  rfl

/-- The centre coefficients annihilate the falling-factorial jet at every adapted order. -/
theorem monicCoefficientExtension_center_root_equation {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (B.order i).descFactorial s +
        ∑ j, monicCoefficientExtension B j B.center *
          (B.order i).descFactorial (j : ℕ) = 0 := by
  have hsystem := monicCoefficientExtension_center_equation B i
  rw [regularizedDerivative_apply_center] at hsystem
  simp_rw [regularizedWronskianMatrix_apply_center] at hsystem
  have hscaled : B.leadingCoefficient i *
      ((B.order i).descFactorial s +
        ∑ j, monicCoefficientExtension B j B.center *
          (B.order i).descFactorial (j : ℕ)) = 0 := by
    rw [mul_add, Finset.mul_sum]
    calc
      B.leadingCoefficient i * (B.order i).descFactorial s +
          ∑ j, B.leadingCoefficient i *
            (monicCoefficientExtension B j B.center *
              (B.order i).descFactorial (j : ℕ)) =
        (B.order i).descFactorial s * B.leadingCoefficient i +
          ∑ j, (fallingFactorialMatrix B.order i j * B.leadingCoefficient i) *
            monicCoefficientExtension B j B.center := by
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
noncomputable def coefficientIndicialPolynomial {s : ℕ} (B : AdaptedBasis s) : Polynomial ℂ :=
  descPochhammer ℂ s + ∑ j, Polynomial.C (monicCoefficientExtension B j B.center) *
    descPochhammer ℂ (j : ℕ)

theorem coefficientIndicialPolynomial_apply_order {s : ℕ} (B : AdaptedBasis s)
    (i : Fin s) :
    (coefficientIndicialPolynomial B).eval (B.order i : ℂ) = 0 := by
  rw [coefficientIndicialPolynomial, Polynomial.eval_add]
  change Polynomial.eval (B.order i : ℂ) (descPochhammer ℂ s) +
    (Polynomial.evalRingHom (B.order i : ℂ))
      (∑ j, Polynomial.C (monicCoefficientExtension B j B.center) *
        descPochhammer ℂ (j : ℕ)) = 0
  rw [map_sum]
  simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial]
  exact monicCoefficientExtension_center_root_equation B i

theorem coefficientIndicialPolynomial_monic {s : ℕ} (B : AdaptedBasis s) :
    (coefficientIndicialPolynomial B).Monic := by
  apply (monic_descPochhammer ℂ s).add_of_left
  rw [Polynomial.degree_eq_natDegree (monic_descPochhammer ℂ s).ne_zero,
    descPochhammer_natDegree]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 ?_
  intro j _
  calc
    (Polynomial.C (monicCoefficientExtension B j B.center) *
        descPochhammer ℂ (j : ℕ)).degree ≤
        (Polynomial.C (monicCoefficientExtension B j B.center)).degree +
          (descPochhammer ℂ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ (j : WithBot ℕ) := by
      simpa only [zero_add] using add_le_add Polynomial.degree_C_le
        (le_of_eq ((Polynomial.degree_eq_natDegree
          (monic_descPochhammer ℂ (j : ℕ)).ne_zero).trans
            (congrArg WithBot.some (descPochhammer_natDegree ℂ (j : ℕ)))))
    _ < (s : WithBot ℕ) := by
      change WithBot.some (j : ℕ) < WithBot.some s
      exact WithBot.coe_lt_coe.2 j.isLt

/-- The Cramer coefficient extensions recover exactly the product over the adapted orders. -/
theorem coefficientIndicialPolynomial_eq_indicialPolynomial {s : ℕ} (B : AdaptedBasis s) :
    coefficientIndicialPolynomial B = indicialPolynomial B.order := by
  have hinjective : Function.Injective (fun i : Fin s ↦ (B.order i : ℂ)) := by
    intro i j hij
    apply B.order_strictMono.injective
    exact Nat.cast_injective hij
  have hproductMonic : (indicialPolynomial B.order).Monic := by
    rw [indicialPolynomial]
    exact Polynomial.monic_prod_X_sub_C (fun i : Fin s ↦ (B.order i : ℂ)) Finset.univ
  have hdvd : indicialPolynomial B.order ∣ coefficientIndicialPolynomial B := by
    rw [indicialPolynomial]
    apply Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinjective)
    intro i
    rw [Polynomial.dvd_iff_isRoot]
    exact coefficientIndicialPolynomial_apply_order B i
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hproductMonic
    (coefficientIndicialPolynomial_monic B) hdvd
  rw [indicialPolynomial, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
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
      (z - B.center) ^ (s - (j : ℕ)) * monicCoefficient B.basis j z =
        monicCoefficientExtension B j z := by
  have hR : ∀ᶠ z in nhds B.center, (regularizedWronskianMatrix B z).det ≠ 0 :=
    (det_regularizedWronskianMatrix_analyticAt B).continuousAt.eventually_ne
      (det_regularizedWronskianMatrix_center_ne_zero B)
  filter_upwards [
    (eventually_cramerNumerator_factorization B j).filter_mono nhdsWithin_le_nhds,
    (eventually_derivWronskian_factorization B).filter_mono nhdsWithin_le_nhds,
    hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hw hRz hz
  have ht : z - B.center ≠ 0 := sub_ne_zero.mpr hz
  let T := ∑ k : Fin s, (k : ℕ)
  let S := ∑ i, B.order i
  let d := s - (j : ℕ)
  have hc' : (z - B.center) ^ T *
      ((z - B.center) ^ d * cramerNumerator B.basis j z) =
        (z - B.center) ^ S * regularizedCramerNumerator B j z := by
    rw [cramerColumnOrder_eq] at hc
    simpa only [T, S, d, pow_add, mul_assoc] using hc
  have hW : derivWronskian B.basis z ≠ 0 := by
    intro hzero
    have hright : (z - B.center) ^ S * (regularizedWronskianMatrix B z).det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ht) hRz
    apply hright
    rw [← hw, hzero, mul_zero]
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
  rw [monicCoefficient, monicCoefficientExtension]
  field_simp [hW, hRz]
  simpa only [d] using hcross.trans (mul_comm _ _)

/-- Every Cramer coefficient is meromorphic at the apparent singularity. -/
theorem monicCoefficient_meromorphicAt {s : ℕ} (B : AdaptedBasis s) (j : Fin s) :
    MeromorphicAt (monicCoefficient B.basis j) B.center := by
  have h := (cramerNumerator_analyticAt B j).meromorphicAt.div
    B.derivWronskian_analyticAt.meromorphicAt
  apply h.congr
  exact Filter.Eventually.of_forall fun z ↦ rfl

/-- A coefficient with nonnegative meromorphic order has zero regular-singular residue.
Only the punctured germ is used, so its assigned value at the centre is irrelevant. -/
theorem monicCoefficientExtension_center_eq_zero_of_order_nonneg {s : ℕ}
    (B : AdaptedBasis s) (j : Fin s)
    (h : 0 ≤ meromorphicOrderAt (monicCoefficient B.basis j) B.center) :
    monicCoefficientExtension B j B.center = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (monicCoefficient_meromorphicAt B j) h
  have hpos : 0 < s - (j : ℕ) := Nat.sub_pos_of_lt j.isLt
  have hpower : Filter.Tendsto (fun z : ℂ ↦ (z - B.center) ^ (s - (j : ℕ)))
      (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    have hcontinuous : ContinuousAt (fun z : ℂ ↦ (z - B.center) ^ (s - (j : ℕ)))
        B.center := (continuousAt_id.sub continuousAt_const).pow _
    simpa [hpos.ne'] using hcontinuous.tendsto.mono_left
      (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  have hlhs : Filter.Tendsto
      (fun z ↦ (z - B.center) ^ (s - (j : ℕ)) * monicCoefficient B.basis j z)
      (nhdsWithin B.center {B.center}ᶜ) (nhds 0) := by
    simpa only [zero_mul] using hpower.mul hc
  have hrhs := (monicCoefficientExtension_analyticAt B j).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := B.center) (s := {B.center}ᶜ))
  exact (tendsto_nhds_unique_of_eventuallyEq hlhs hrhs
    (eventually_pow_mul_monicCoefficient_eq_extension B j)).symm

/-- Strictly increasing orders all below `s` are forced to be `0, 1, …, s - 1`. -/
theorem AdaptedBasis.order_eq_index_of_forall_lt {s : ℕ} (B : AdaptedBasis s)
    (hlt : ∀ i, B.order i < s) (i : Fin s) : B.order i = i := by
  let g : Fin s → Fin s := fun j ↦ ⟨B.order j, hlt j⟩
  have hg : StrictMono g := fun _ _ hij ↦ B.order_strictMono hij
  exact congrArg Fin.val (congrFun hg.eq_id i)

private theorem orders_eq_indices_of_extension_center_zero {s : ℕ} (B : AdaptedBasis s)
    (hzero : ∀ j, monicCoefficientExtension B j B.center = 0) :
    ∀ i, B.order i = i := by
  have hcoefficient : coefficientIndicialPolynomial B = descPochhammer ℂ s := by
    rw [coefficientIndicialPolynomial]
    simp [hzero]
  have hpoly : descPochhammer ℂ s = indicialPolynomial B.order :=
    hcoefficient.symm.trans (coefficientIndicialPolynomial_eq_indicialPolynomial B)
  have hlt : ∀ i, B.order i < s := by
    intro i
    have heval := congrArg (Polynomial.eval (B.order i : ℂ)) hpoly
    rw [indicialPolynomial_apply_order] at heval
    rw [descPochhammer_eval_eq_descFactorial] at heval
    have hnat : (B.order i).descFactorial s = 0 := by exact_mod_cast heval
    exact Nat.descFactorial_eq_zero_iff_lt.mp hnat
  exact B.order_eq_index_of_forall_lt hlt

theorem AdaptedBasis.order_lt_of_derivWronskian_center_ne_zero {s : ℕ} (B : AdaptedBasis s)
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
      B.order_eq_index_of_forall_lt (B.order_lt_of_derivWronskian_center_ne_zero hdet)
  · intro horder
    have htri : (wronskianMatrix B.basis B.center).IsUpperTriangular := by
      intro i k hki
      apply B.lowerJet_eq_zero
      simpa [horder i] using hki
    rw [← det_wronskianMatrix, htri.det_ne_zero_iff]
    intro i
    change iteratedDeriv i (B.basis i) B.center ≠ 0
    simpa [horder i] using B.leadingJet_ne_zero i

/-- Pointwise analyticity of all ordinary coefficients is equivalent to consecutive orders. -/
theorem all_monicCoefficient_analyticAt_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, AnalyticAt ℂ (monicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, monicCoefficientExtension B j B.center = 0 :=
      fun j ↦ monicCoefficientExtension_center_eq_zero_of_order_nonneg B j
        (hall j).meromorphicOrderAt_nonneg
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    have hdet : derivWronskian B.basis B.center ≠ 0 :=
      B.derivWronskian_center_ne_zero_iff.mpr horder
    exact (cramerNumerator_analyticAt B j).div B.derivWronskian_analyticAt hdet

/-- A nonconsecutive adapted order sequence prevents pointwise coefficient analyticity. -/
theorem exists_monicCoefficient_not_analyticAt_of_nonconsecutive {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, ¬AnalyticAt ℂ (monicCoefficient B.basis j) B.center := by
  by_contra h
  have hall : ∀ j, AnalyticAt ℂ (monicCoefficient B.basis j) B.center := by
    intro j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := horder
  exact hi ((all_monicCoefficient_analyticAt_iff B).mp hall i)

/-- All coefficient germs have nonnegative order exactly for consecutive adapted orders. -/
theorem all_monicCoefficient_order_nonneg_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, 0 ≤ meromorphicOrderAt (monicCoefficient B.basis j) B.center) ↔
      ∀ i, B.order i = i := by
  constructor
  · intro hall
    have hzero : ∀ j, monicCoefficientExtension B j B.center = 0 :=
      fun j ↦ monicCoefficientExtension_center_eq_zero_of_order_nonneg B j (hall j)
    exact orders_eq_indices_of_extension_center_zero B hzero
  · intro horder j
    exact ((all_monicCoefficient_analyticAt_iff B).mpr horder j).meromorphicOrderAt_nonneg

/-- Removability means an analytic extension of each coefficient's punctured germ. -/
theorem all_monicCoefficient_removable_iff {s : ℕ} (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      ∀ i, B.order i = i := by
  rw [← all_monicCoefficient_order_nonneg_iff B]
  exact forall_congr' fun j ↦
    (monicCoefficient_meromorphicAt B j).meromorphicOrderAt_nonneg_iff.symm

/-- A nonconsecutive adapted order sequence produces an actual nonremovable meromorphic pole. -/
theorem exists_monicCoefficient_pole_of_nonconsecutive {s : ℕ}
    (B : AdaptedBasis s) (horder : ∃ i, B.order i ≠ i) :
    ∃ j, MeromorphicAt (monicCoefficient B.basis j) B.center ∧
      meromorphicOrderAt (monicCoefficient B.basis j) B.center < 0 := by
  have h : ¬∀ j, 0 ≤ meromorphicOrderAt (monicCoefficient B.basis j) B.center := by
    intro hall
    obtain ⟨i, hi⟩ := horder
    exact hi ((all_monicCoefficient_order_nonneg_iff B).mp hall i)
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact ⟨j, monicCoefficient_meromorphicAt B j, hj⟩

/-- Removability is equivalently nonvanishing of the ordinary Wronskian at the centre, that is,
invertibility of the initial-jet evaluation map there. -/
theorem all_monicCoefficient_removable_iff_derivWronskian_ne_zero {s : ℕ}
    (B : AdaptedBasis s) :
    (∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
      monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) ↔
      derivWronskian B.basis B.center ≠ 0 :=
  (all_monicCoefficient_removable_iff B).trans B.derivWronskian_center_ne_zero_iff.symm

/-- Exact finite jet data used by the determinant and coefficient computations. -/
noncomputable def jetMatrix {s N : ℕ} (f : Fin s → ℂ → ℂ) (z₀ : ℂ) :
    Matrix (Fin s) (Fin (N + 1)) ℂ :=
  fun i n ↦ iteratedDeriv n (f i) z₀ / (n : ℕ).factorial

/-- A finite Taylor bound determined solely by the displayed adapted orders.  The extra `s`
allows the same finite table to retain the order-`s` derivatives used by the scalar equation. -/
def finiteJetBound {s : ℕ} (ν : Fin s → ℕ) : ℕ :=
  (∑ i, ν i) + s

theorem order_le_finiteJetBound {s : ℕ} (ν : Fin s → ℕ) (i : Fin s) :
    ν i ≤ finiteJetBound ν := by
  have hi : ν i ≤ ∑ k, ν k := by
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans (Nat.le_add_right _ _)

/-- The leading determinant computed from a finite Taylor table. -/
noncomputable def finiteJetLeadingDet {s : ℕ} (ν : Fin s → ℕ)
    (J : Matrix (Fin s) (Fin (finiteJetBound ν + 1)) ℂ) : ℂ :=
  (∏ i, J i ⟨ν i, Nat.lt_succ_of_le (order_le_finiteJetBound ν i)⟩) *
    (fallingFactorialMatrix ν).det

/-- The complete exact output needed for the indicial and removability decisions is finite:
the order list, its leading determinant, and its indicial product. -/
structure FiniteJetOutput (s : ℕ) where
  /-- The strictly increasing leading Taylor orders of the adapted basis. -/
  order : Fin s → ℕ
  /-- The determinant of the leading coefficient matrix recovered from the finite jet table. -/
  leadingDet : ℂ
  /-- The indicial polynomial whose roots are the displayed leading orders. -/
  indicial : Polynomial ℂ
  /-- Whether the leading orders are consecutive, equivalently whether the singularity removes. -/
  removable : Prop

/-- Read the exact singularity data from a displayed order list and its bounded Taylor table. -/
noncomputable def finiteJetOutput {s : ℕ} (ν : Fin s → ℕ)
    (J : Matrix (Fin s) (Fin (finiteJetBound ν + 1)) ℂ) : FiniteJetOutput s where
  order := ν
  leadingDet := finiteJetLeadingDet ν J
  indicial := indicialPolynomial ν
  removable := ∀ i, ν i = i

theorem AdaptedBasis.finiteJetLeadingDet_eq {s : ℕ} (B : AdaptedBasis s) :
    finiteJetLeadingDet B.order
        (jetMatrix (N := finiteJetBound B.order) B.basis B.center) =
      (regularizedWronskianMatrix B B.center).det := by
  rw [det_regularizedWronskianMatrix_center]
  congr 1

/-- The bounded Taylor table recovers the exact leading determinant, indicial polynomial, and
removability decision.  In particular this is an exact procedure, not a numerical rank test. -/
theorem AdaptedBasis.finiteJetOutput_spec {s : ℕ} (B : AdaptedBasis s) :
    let out := finiteJetOutput B.order
      (jetMatrix (N := finiteJetBound B.order) B.basis B.center)
    out.leadingDet = (regularizedWronskianMatrix B B.center).det ∧
      out.indicial = coefficientIndicialPolynomial B ∧
      (out.removable ↔ ∀ j, ∃ g : ℂ → ℂ, AnalyticAt ℂ g B.center ∧
        monicCoefficient B.basis j =ᶠ[nhdsWithin B.center {B.center}ᶜ] g) := by
  dsimp only [finiteJetOutput]
  refine ⟨B.finiteJetLeadingDet_eq, ?_, ?_⟩
  · exact (coefficientIndicialPolynomial_eq_indicialPolynomial B).symm
  · exact (all_monicCoefficient_removable_iff B).symm

theorem AdaptedBasis.index_le_order {s : ℕ} (B : AdaptedBasis s) (i : Fin s) :
    (i : ℕ) ≤ B.order i := by
  induction h : i.val generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      let j : Fin s := ⟨n, by omega⟩
      have hji : j < i := by
        change n < i.val
        omega
      have hprev : n ≤ B.order j := by
        simpa [j] using ih j rfl
      have hlt := B.order_strictMono hji
      omega

theorem AdaptedBasis.sum_index_le_sum_order {s : ℕ} (B : AdaptedBasis s) :
    (∑ i : Fin s, (i : ℕ)) ≤ ∑ i, B.order i :=
  Finset.sum_le_sum fun i _ ↦ B.index_le_order i

/-- The exact order predicted for the Wronskian of an adapted basis. -/
def wronskianOrder {s : ℕ} (ν : Fin s → ℕ) : ℕ :=
  (∑ i, ν i) - s * (s - 1) / 2

/-- The exact Wronskian order is the adapted-order sum minus the universal derivative shift. -/
theorem AdaptedBasis.wronskian_order_eq {s : ℕ} (B : AdaptedBasis s) :
    analyticOrderAt (derivWronskian B.basis) B.center =
      wronskianOrder B.order := by
  let T := ∑ i : Fin s, (i : ℕ)
  let S := ∑ i, B.order i
  have hle : T ≤ S := B.sum_index_le_sum_order
  have hnat : T + (S - T) = S := Nat.add_sub_of_le hle
  have hcast : (T : ℕ∞) + (S - T : ℕ∞) = (S : ℕ∞) := by
    exact_mod_cast hnat
  rw [wronskianOrder, ← Finset.sum_range_id s,
    ← (Fin.sum_univ_eq_sum_range (fun i ↦ i) s)]
  change analyticOrderAt (derivWronskian B.basis) B.center =
    (S - T : ℕ∞)
  exact (ENat.addLECancellable_natCast T).inj_right.mp
    (B.wronskian_order_add_index_sum.trans hcast.symm)

end
end ApparentSingularity
end ModularForm
