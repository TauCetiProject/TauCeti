/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Modular covariant differential equations

Changing-weight Serre iterates define modular Wronskians and their cofactor differential
operators.  The Wronskian transforms by the determinant character and is not identically zero
for a linearly independent analytic family.

This implements the headline targets in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`.
-/

public section
noncomputable section

open scoped BigOperators

namespace TauCeti.ModularCovariantDifferentialEquations

private lemma quotientCombination_isConstant
    {n : ℕ} (U : Set ℂ)
    (F : Fin (n + 1) → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (z0 : ℂ) (r : ℝ)
    (hballU : Metric.ball z0 r ⊆ U)
    (hpivot : ∀ z ∈ Metric.ball z0 r, F 0 z ≠ 0)
    (c : Fin n → ℂ)
    (hc : ∑ i, c i • (fun z : Metric.ball z0 r => deriv (F i.succ / F 0) z) = 0) :
    ∃ a : ℂ, (Metric.ball z0 r).EqOn
      (fun z => ∑ i, c i * (F i.succ / F 0) z) (fun _ => a) := by
  let B : Set ℂ := Metric.ball z0 r
  let q : Fin n → ℂ → ℂ := fun i => F i.succ / F 0
  have hq : ∀ i, DifferentiableOn ℂ (q i) B := by
    intro i
    exact ((hF i.succ).mono hballU).div ((hF 0).mono hballU) hpivot
  let Q : ℂ → ℂ := fun z => ∑ i, c i * q i z
  have hQdiff : DifferentiableOn ℂ Q B := by
    intro z hz
    exact (DifferentiableAt.fun_sum fun i _ =>
      differentiableAt_const (c i) |>.mul ((hq i z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have hQderiv : B.EqOn (deriv Q) 0 := by
    intro z hz
    have hdiff : ∀ i ∈ Finset.univ, DifferentiableAt ℂ (fun w => c i * q i w) z := by
      intro i _
      exact differentiableAt_const (c i) |>.mul
        ((hq i z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    rw [show deriv Q z = ∑ i, deriv (fun w => c i * q i w) z by
      simpa [Q] using deriv_fun_sum hdiff]
    simp_rw [deriv_const_mul_field]
    have hzrel := congrFun hc ⟨z, hz⟩
    simpa [q, Pi.smul_apply, smul_eq_mul] using hzrel
  obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z0 r).isPreconnected hQdiff hQderiv
  exact ⟨a, fun z hz => by simpa [B, Q, q] using ha z hz⟩

private lemma quotientCombination_eqOn
    {n : ℕ} (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (F : Fin (n + 1) → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (z0 : ℂ) (r : ℝ) (hr : 0 < r)
    (hballU : Metric.ball z0 r ⊆ U)
    (hpivot : ∀ z ∈ Metric.ball z0 r, F 0 z ≠ 0)
    (c : Fin n → ℂ) (a : ℂ)
    (ha : (Metric.ball z0 r).EqOn
      (fun z => ∑ i, c i * (F i.succ / F 0) z) (fun _ => a)) :
    U.EqOn (fun z => ∑ i, c i * F i.succ z) (fun z => a * F 0 z) := by
  let q : Fin n → ℂ → ℂ := fun i => F i.succ / F 0
  let L : ℂ → ℂ := fun z => ∑ i, c i * F i.succ z
  let R : ℂ → ℂ := fun z => a * F 0 z
  have hlocal : L =ᶠ[nhds z0] R := by
    filter_upwards [Metric.ball_mem_nhds z0 hr] with z hz
    have hz0 := hpivot z hz
    have hQa := ha hz
    change (∑ i, c i * F i.succ z) = a * F 0 z
    calc
      (∑ i, c i * F i.succ z) = (∑ i, c i * q i z) * F 0 z := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [q]
        field_simp
      _ = a * F 0 z := by rw [show (∑ i, c i * q i z) = a by simpa [q] using hQa]
  have hLdiff : DifferentiableOn ℂ L U := by
    intro z hz
    exact (DifferentiableAt.fun_sum fun i _ =>
      differentiableAt_const (c i) |>.mul
        ((hF i.succ z hz).differentiableAt (hUopen.mem_nhds hz))).differentiableWithinAt
  have hRdiff : DifferentiableOn ℂ R U :=
    (differentiableOn_const a).mul (hF 0)
  exact (hLdiff.analyticOnNhd hUopen).eqOn_of_preconnected_of_eventuallyEq
    (hRdiff.analyticOnNhd hUopen) hUconn (hballU (Metric.mem_ball_self hr)) hlocal

/-- The analytic quotient-independence step in the finite Wronskian induction. -/
private lemma quotientDerivs_linearIndependent
    {n : ℕ} (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (F : Fin (n + 1) → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hli : LinearIndependent ℂ (fun i => fun z : U => F i z))
    (z0 : ℂ) (r : ℝ) (hr : 0 < r)
    (hballU : Metric.ball z0 r ⊆ U)
    (hpivot : ∀ z ∈ Metric.ball z0 r, F 0 z ≠ 0) :
    LinearIndependent ℂ
      (fun i : Fin n => fun z : Metric.ball z0 r =>
        deriv (F i.succ / F 0) z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨a, ha⟩ := quotientCombination_isConstant U F hF z0 r
    hballU hpivot c hc
  have hglobal := quotientCombination_eqOn U hUopen hUconn F hF z0 r hr hballU
    hpivot c a ha
  have hrel : ∑ j : Fin (n + 1), ((Fin.cons (-a) c : Fin (n + 1) → ℂ) j) •
      (fun z : U => F j z) = 0 := by
    funext z
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change -a * F 0 z + ∑ i, c i * F i.succ z = 0
    have hz := hglobal z.property
    linear_combination hz
  have hcoeff := Fintype.linearIndependent_iff.mp hli (Fin.cons (-a) c) hrel
  intro i
  simpa using hcoeff i.succ

/-- The ordinary Wronskian, with rows indexed by functions and columns by
successive complex derivatives. -/
private def ordinaryWronskian {s : ℕ} (F : Fin s → ℂ → ℂ) : ℂ → ℂ :=
  fun z => Matrix.det (fun i j : Fin s => iteratedDeriv j.val (F i) z)

private lemma deriv_const_add_sum_eq {n : ℕ} (B : Set ℂ) (hBopen : IsOpen B)
    (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (c : Fin (n + 1) → ℂ) :
    deriv (fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w) =ᶠ[nhds z]
      fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w := by
  filter_upwards [hBopen.mem_nhds hzB] with w hw
  let K : ℂ → ℂ := fun x => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) x
  change deriv K w = _
  have hdiff : ∀ (i : Fin n), i ∈ Finset.univ →
      DifferentiableAt ℂ (fun x => c i.succ * (F i.succ / F 0) x) w := by
    intro i _
    exact differentiableAt_const (c i.succ) |>.mul
      ((hqdiff i w hw).differentiableAt (hBopen.mem_nhds hw))
  rw [show deriv K w = ∑ i : Fin n,
      deriv (fun x => c i.succ * (F i.succ / F 0) x) w by
    simpa [K] using deriv_fun_sum hdiff]
  simp only [deriv_const_mul_field]

private lemma wronskianQuotient_deriv_order {n : ℕ} (B : Set ℂ) (hBopen : IsOpen B)
    (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hFanalytic : ∀ i : Fin (n + 1), AnalyticAt ℂ (F i) z)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (hpivot : ∀ w ∈ B, F 0 w ≠ 0) (c : Fin (n + 1) → ℂ)
    (hc : ∑ i, c i • (fun j : Fin (n + 1) => iteratedDeriv j.val (F i) z) = 0) :
    (n : ℕ∞) ≤ analyticOrderAt
        (deriv (fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w)) z ∧
      deriv (fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w) =ᶠ[nhds z]
        fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w := by
  let H : ℂ → ℂ := fun w => ∑ i, c i * F i w
  have hqanalytic : ∀ i : Fin n, AnalyticAt ℂ (F i.succ / F 0) z :=
    fun i => ((hqdiff i).analyticOnNhd hBopen) z hzB
  have hHanalytic : AnalyticAt ℂ H z :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hFanalytic i)
  have hHjet : ∀ j < n + 1, iteratedDeriv j H z = 0 := by
    intro j hj
    rw [show iteratedDeriv j H z = ∑ i, c i * iteratedDeriv j (F i) z by
      simpa [H] using iteratedDeriv_fun_sum
        (I := Finset.univ) (f := fun i w => c i * F i w)
        (fun i _ => (analyticAt_const.mul (hFanalytic i)).contDiffAt)]
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨j, hj⟩
  let K : ℂ → ℂ := fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w
  have hKanalytic : AnalyticAt ℂ K z := analyticAt_const.add
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hqanalytic i))
  have hHK : H =ᶠ[nhds z] fun w => F 0 w * K w := by
    filter_upwards [hBopen.mem_nhds hzB] with w hw
    dsimp [H, K]
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum, mul_comm (F 0 w) (c 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hw0 := hpivot w hw
    field_simp
  have hHorder : (n + 1 : ℕ∞) ≤ analyticOrderAt H z :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hHanalytic).2 hHjet
  have hKorder : (n + 1 : ℕ∞) ≤ analyticOrderAt K z := by
    rw [analyticOrderAt_congr hHK] at hHorder
    change (n + 1 : ℕ∞) ≤ analyticOrderAt (F 0 * K) z at hHorder
    rw [analyticOrderAt_mul (hFanalytic 0) hKanalytic,
      analyticOrderAt_eq_zero.mpr (.inr (hpivot z hzB)), zero_add] at hHorder
    exact hHorder
  have hKzero : K z = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hKanalytic).1 hKorder 0
      (Nat.zero_lt_succ n)
  exact ⟨(analyticOrderAt_deriv_ge_iff hKanalytic hKzero).2 hKorder,
    deriv_const_add_sum_eq B hBopen F z hzB hqdiff c⟩

private lemma ordinaryWronskian_tail_coefficients_zero {n : ℕ} (B : Set ℂ)
    (hBopen : IsOpen B) (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hFanalytic : ∀ i : Fin (n + 1), AnalyticAt ℂ (F i) z)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (hpivot : ∀ w ∈ B, F 0 w ≠ 0)
    (hGW : Matrix.det (fun i j : Fin n =>
      iteratedDeriv j.val (deriv (F i.succ / F 0)) z) ≠ 0)
    (c : Fin (n + 1) → ℂ)
    (hc : ∑ i, c i • (fun j : Fin (n + 1) => iteratedDeriv j.val (F i) z) = 0) :
    ∀ i : Fin n, c i.succ = 0 := by
  obtain ⟨horder, hderiv⟩ := wronskianQuotient_deriv_order B hBopen F z hzB
    hFanalytic hqdiff hpivot c hc
  let d : Fin n → ℂ := fun i => c i.succ
  let K : ℂ → ℂ := fun w => c 0 + ∑ i : Fin n, c i.succ * (F i.succ / F 0) w
  have hqanalytic : ∀ i : Fin n, AnalyticAt ℂ (F i.succ / F 0) z :=
    fun i => ((hqdiff i).analyticOnNhd hBopen) z hzB
  have hGanalytic : ∀ i : Fin n, AnalyticAt ℂ (deriv (F i.succ / F 0)) z :=
    fun i => (hqanalytic i).deriv
  have hKanalytic : AnalyticAt ℂ K z := analyticAt_const.add
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hqanalytic i))
  have horder' : (n : ℕ∞) ≤ analyticOrderAt (deriv K) z := by simpa [K] using horder
  have hderiv' : deriv K =ᶠ[nhds z]
      fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w := by
    simpa [K] using hderiv
  have hdrel : ∑ i, d i • (fun j : Fin n =>
      iteratedDeriv j.val (deriv (F i.succ / F 0)) z) = 0 := by
    funext j
    have hjzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      hKanalytic.deriv).1 horder' j.val j.isLt
    rw [hderiv'.iteratedDeriv_eq j.val] at hjzero
    rw [show iteratedDeriv j.val
        (fun w => ∑ i : Fin n, c i.succ * deriv (F i.succ / F 0) w) z =
        ∑ i : Fin n, c i.succ * iteratedDeriv j.val (deriv (F i.succ / F 0)) z by
      simpa using iteratedDeriv_fun_sum
        (I := Finset.univ)
        (f := fun (i : Fin n) w => c i.succ * deriv (F i.succ / F 0) w)
        (fun i _ => (analyticAt_const.mul (hGanalytic i)).contDiffAt)] at hjzero
    simpa [d, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hjzero
  have hrowsG := Matrix.linearIndependent_rows_of_det_ne_zero hGW
  exact Fintype.linearIndependent_iff.mp hrowsG d hdrel

private lemma ordinaryWronskian_rows_linearIndependent {n : ℕ} (B : Set ℂ)
    (hBopen : IsOpen B) (F : Fin (n + 1) → ℂ → ℂ) (z : ℂ) (hzB : z ∈ B)
    (hFanalytic : ∀ i : Fin (n + 1), AnalyticAt ℂ (F i) z)
    (hqdiff : ∀ i : Fin n, DifferentiableOn ℂ (F i.succ / F 0) B)
    (hpivot : ∀ w ∈ B, F 0 w ≠ 0)
    (hGW : Matrix.det (fun i j : Fin n =>
      iteratedDeriv j.val (deriv (F i.succ / F 0)) z) ≠ 0) :
    LinearIndependent ℂ (Matrix.row fun i j : Fin (n + 1) => iteratedDeriv j.val (F i) z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have htail := ordinaryWronskian_tail_coefficients_zero B hBopen F z hzB hFanalytic
    hqdiff hpivot hGW c hc
  intro i
  refine Fin.cases ?_ (fun j => htail j) i
  let H : ℂ → ℂ := fun w => ∑ i, c i * F i w
  have hzero0 : iteratedDeriv 0 H z = 0 := by
    rw [show iteratedDeriv 0 H z = ∑ i, c i * iteratedDeriv 0 (F i) z by simp [H]]
    simpa [Matrix.row, Pi.smul_apply, smul_eq_mul, iteratedDeriv_zero] using
      congrFun hc (0 : Fin (n + 1))
  simp only [H, iteratedDeriv_zero] at hzero0
  rw [Fin.sum_univ_succ] at hzero0
  simp only [htail, zero_mul, Finset.sum_const_zero, add_zero] at hzero0
  exact (mul_eq_zero.mp hzero0).resolve_right (hpivot z hzB)

private lemma ordinaryWronskian_succ_step {n : ℕ}
    (ih : ∀ (U : Set ℂ), IsOpen U → IsPreconnected U → U.Nonempty →
      ∀ (F : Fin n → ℂ → ℂ), (∀ i, DifferentiableOn ℂ (F i) U) →
        LinearIndependent ℂ (fun i => fun z : U => F i z) →
        ∃ z ∈ U, ordinaryWronskian F z ≠ 0)
    (U : Set ℂ) (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    (F : Fin (n + 1) → ℂ → ℂ) (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hli : LinearIndependent ℂ (fun i => fun z : U => F i z)) :
    ∃ z ∈ U, ordinaryWronskian F z ≠ 0 := by
      have hF0ne : (fun z : U => F 0 z) ≠ 0 := hli.ne_zero 0
      obtain ⟨z0, hz0⟩ := Function.ne_iff.mp hF0ne
      have hz0ne : F 0 z0 ≠ 0 := by simpa using hz0
      let O : Set ℂ := U ∩ (F 0) ⁻¹' ({0}ᶜ : Set ℂ)
      have hOopen : IsOpen O :=
        (hF 0).continuousOn.isOpen_inter_preimage hUopen isOpen_compl_singleton
      have hz0O : (z0 : ℂ) ∈ O := ⟨z0.property, by simpa using hz0ne⟩
      rw [Metric.isOpen_iff] at hOopen
      obtain ⟨r, hr, hball⟩ := hOopen z0 hz0O
      let B : Set ℂ := Metric.ball (z0 : ℂ) r
      have hBopen : IsOpen B := Metric.isOpen_ball
      have hBconn : IsPreconnected B := (convex_ball (z0 : ℂ) r).isPreconnected
      have hballU : B ⊆ U := hball.trans Set.inter_subset_left
      have hpivot : ∀ z ∈ B, F 0 z ≠ 0 := by
        intro z hz
        simpa using (hball hz).2
      let q : Fin n → ℂ → ℂ := fun i => F i.succ / F 0
      let G : Fin n → ℂ → ℂ := fun i => deriv (q i)
      have hGli : LinearIndependent ℂ (fun i => fun z : B => G i z) := by
        simpa [B, q, G] using quotientDerivs_linearIndependent U hUopen hUconn F hF hli
          z0 r hr hballU hpivot
      have hqdiff : ∀ i, DifferentiableOn ℂ (q i) B := by
        intro i
        exact ((hF i.succ).mono hballU).div ((hF 0).mono hballU) hpivot
      have hGdiff : ∀ i, DifferentiableOn ℂ (G i) B := by
        intro i
        exact ((hqdiff i).analyticOnNhd hBopen).deriv.differentiableOn
      obtain ⟨z, hzB, hGW⟩ := ih B hBopen hBconn ⟨z0, Metric.mem_ball_self hr⟩ G hGdiff hGli
      have hzU : z ∈ U := hballU hzB
      have hFanalytic : ∀ i, AnalyticAt ℂ (F i) z :=
        fun i => ((hF i).analyticOnNhd hUopen) z hzU
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        fun i j => iteratedDeriv j.val (F i) z
      have hMrows : LinearIndependent ℂ M.row := by
        simpa [M, q, G] using ordinaryWronskian_rows_linearIndependent B hBopen F z hzB
          hFanalytic (by simpa [q] using hqdiff) hpivot hGW
      have hMunit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hMrows
      have hMdet : Matrix.det M ≠ 0 := (M.isUnit_iff_isUnit_det.mp hMunit).ne_zero
      exact ⟨z, hzU, by simpa [ordinaryWronskian, M] using hMdet⟩

private theorem exists_ordinaryWronskian_ne_zero :
    ∀ s : ℕ, ∀ (U : Set ℂ), IsOpen U → IsPreconnected U → U.Nonempty →
      ∀ (F : Fin s → ℂ → ℂ), (∀ i, DifferentiableOn ℂ (F i) U) →
        LinearIndependent ℂ (fun i => fun z : U => F i z) →
        ∃ z ∈ U, ordinaryWronskian F z ≠ 0 := by
  intro s
  induction s with
  | zero =>
      intro U _ _ hUne F _ _
      obtain ⟨z, hz⟩ := hUne
      refine ⟨z, hz, ?_⟩
      have h : ordinaryWronskian F z = 1 := Matrix.det_isEmpty
      simp [h]
  | succ n ih =>
      intro U hUopen hUconn _ F hF hli
      exact ordinaryWronskian_succ_step ih U hUopen hUconn F hF hli

private theorem ordinaryWronskian_ne_zero {s : ℕ} (U : Set ℂ) (hUopen : IsOpen U)
    (hUconn : IsPreconnected U) (hUne : U.Nonempty) (F : Fin s → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    (hli : LinearIndependent ℂ (fun i => fun z : U => F i z)) :
    ordinaryWronskian F ≠ 0 := by
  obtain ⟨z, _, hW⟩ := exists_ordinaryWronskian_ne_zero s U hUopen hUconn hUne F hF hli
  intro h
  exact hW (congrFun h z)

end TauCeti.ModularCovariantDifferentialEquations


noncomputable section

open UpperHalfPlane Derivative
open scoped MatrixGroups Manifold ModularForm BigOperators

namespace TauCeti.ModularCovariantDifferentialEquations

section Algebraic

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private def monicDifferentialIter (δ : Derivation R A A) (a : ℕ → A) : ℕ → A → A
  | 0, x => x
  | n + 1, x => δ (monicDifferentialIter δ a n x) + a n * monicDifferentialIter δ a n x

private def monicDifferentialCoeff (δ : Derivation R A A) (a : ℕ → A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => δ (monicDifferentialCoeff δ a n 0) +
      a n * monicDifferentialCoeff δ a n 0
  | n + 1, i + 1 => δ (monicDifferentialCoeff δ a n (i + 1)) +
      a n * monicDifferentialCoeff δ a n (i + 1) + monicDifferentialCoeff δ a n i

private lemma monicDifferentialCoeff_of_lt (δ : Derivation R A A) (a : ℕ → A)
    {n i : ℕ} (h : n < i) : monicDifferentialCoeff δ a n i = 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp_all [monicDifferentialCoeff]
  | succ n ih =>
      cases i with
      | zero => omega
      | succ i =>
          simp only [monicDifferentialCoeff]
          rw [ih (by omega), map_zero, mul_zero, zero_add, ih (by omega), add_zero]

private lemma monicDifferentialCoeff_diag (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) :
    monicDifferentialCoeff δ a n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [monicDifferentialCoeff]
      rw [monicDifferentialCoeff_of_lt δ a (Nat.lt_succ_self n), map_zero, mul_zero]
      simpa using ih

private lemma sum_shift_identity (c d y : ℕ → A) (n : ℕ) (hd : d (n + 1) = 0) :
    (∑ i ∈ Finset.range (n + 1), d i * y i) +
        ∑ i ∈ Finset.range (n + 1), c i * y (i + 1) =
      d 0 * y 0 + ∑ i ∈ Finset.range (n + 1), (d (i + 1) + c i) * y (i + 1) := by
  rw [Finset.sum_range_succ' (f := fun i => d i * y i)]
  rw [Finset.sum_range_succ (f := fun i => c i * y (i + 1))]
  rw [Finset.sum_range_succ (f := fun i => (d (i + 1) + c i) * y (i + 1))]
  simp only [hd, zero_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma monicDifferentialIter_eq_sum (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) (x : A) :
    monicDifferentialIter δ a n x =
      ∑ i ∈ Finset.range (n + 1), monicDifferentialCoeff δ a n i * (δ^[i]) x := by
  induction n with
  | zero => simp [monicDifferentialIter, monicDifferentialCoeff]
  | succ n ih =>
      rw [monicDifferentialIter, ih]
      let c : ℕ → A := fun i => monicDifferentialCoeff δ a n i
      let d : ℕ → A := fun i => δ (c i) + a n * c i
      let y : ℕ → A := fun i => (δ^[i]) x
      calc
        δ (∑ i ∈ Finset.range (n + 1), c i * y i) +
            a n * (∑ i ∈ Finset.range (n + 1), c i * y i) =
          (∑ i ∈ Finset.range (n + 1), d i * y i) +
            ∑ i ∈ Finset.range (n + 1), c i * y (i + 1) := by
              simp only [map_sum, Derivation.leibniz, Finset.sum_add_distrib,
                Finset.mul_sum, c, d, y, Function.iterate_succ_apply']
              simp only [smul_eq_mul, add_mul, Finset.sum_add_distrib]
              have hcomm :
                  (∑ i ∈ Finset.range (n + 1), (δ^[i]) x *
                    δ (monicDifferentialCoeff δ a n i)) =
                    ∑ i ∈ Finset.range (n + 1),
                      δ (monicDifferentialCoeff δ a n i) * (δ^[i]) x := by
                exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
              have hassoc :
                  (∑ i ∈ Finset.range (n + 1),
                    a n * (monicDifferentialCoeff δ a n i * (δ^[i]) x)) =
                    ∑ i ∈ Finset.range (n + 1),
                      (a n * monicDifferentialCoeff δ a n i) * (δ^[i]) x := by
                exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
              rw [hcomm, hassoc]
              abel
        _ = d 0 * y 0 + ∑ i ∈ Finset.range (n + 1),
              (d (i + 1) + c i) * y (i + 1) := by
              apply sum_shift_identity c d y n
              simp [d, c, monicDifferentialCoeff_of_lt]
        _ = ∑ i ∈ Finset.range (n + 2),
              monicDifferentialCoeff δ a (n + 1) i * (δ^[i]) x := by
              rw [Finset.sum_range_succ' (n := n + 1)]
              simp only [monicDifferentialCoeff, c, d, y,
                Function.iterate_zero_apply, Function.iterate_succ_apply']
              rw [add_comm]

private lemma monicDifferentialCoeff_upper (δ : Derivation R A A) (a : ℕ → A) (s : ℕ) :
    Matrix.IsUpperTriangular
      (fun i j : Fin s => monicDifferentialCoeff δ a j.val i.val) := by
  intro i j hij
  exact monicDifferentialCoeff_of_lt δ a hij

private lemma monicDifferentialCoeff_det (δ : Derivation R A A) (a : ℕ → A) (s : ℕ) :
    Matrix.det (fun i j : Fin s => monicDifferentialCoeff δ a j.val i.val) = 1 := by
  rw [Matrix.det_of_isUpperTriangular (monicDifferentialCoeff_upper δ a s)]
  simp [monicDifferentialCoeff_diag]

private theorem monicDifferentialIter_det (δ : Derivation R A A) (a : ℕ → A)
    (s : ℕ) (x : Fin s → A) :
    Matrix.det (fun i j : Fin s => monicDifferentialIter δ a j.val (x i)) =
      Matrix.det (fun i j : Fin s => (δ^[j.val]) (x i)) := by
  let B : Matrix (Fin s) (Fin s) A := fun i j => (δ^[j.val]) (x i)
  let U : Matrix (Fin s) (Fin s) A :=
    fun i j => monicDifferentialCoeff δ a j.val i.val
  have hmatrix : (fun i j : Fin s => monicDifferentialIter δ a j.val (x i)) = B * U := by
    ext i j
    rw [monicDifferentialIter_eq_sum]
    let g : ℕ → A := fun q => (δ^[q]) (x i) * monicDifferentialCoeff δ a j.val q
    change (∑ q ∈ Finset.range (j.val + 1),
        monicDifferentialCoeff δ a j.val q * (δ^[q]) (x i)) =
      ∑ q : Fin s, g q.val
    rw [Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_iff.mpr j.isLt))]
    · exact Finset.sum_congr rfl (fun q _ =>
        mul_comm (monicDifferentialCoeff δ a j.val q) ((δ^[q]) (x i)))
    · intro q hqs hq
      rw [Finset.mem_range] at hqs
      simp only [Finset.mem_range] at hq
      rw [monicDifferentialCoeff_of_lt δ a (by omega), zero_mul]
  rw [hmatrix, Matrix.det_mul, monicDifferentialCoeff_det, mul_one]

end Algebraic

end TauCeti.ModularCovariantDifferentialEquations


namespace TauCeti.ModularCovariantDifferentialEquations

/-! Concrete application to MDifferentiable functions on the upper half-plane. -/

private def mdiffFunctions : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  algebraMap_mem' c := by
    change MDiff (fun _ : ℍ => c)
    exact mdifferentiable_const

private def normalizedDerivation : Derivation ℂ mdiffFunctions mdiffFunctions where
  toLinearMap :=
    { toFun := fun f => ⟨D (f : ℍ → ℂ),
        normalizedDerivOfComplex_mdifferentiable f.property⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact normalizedDerivOfComplex_add f g f.property g.property
      map_smul' := by
        intro c f
        apply Subtype.ext
        exact normalizedDerivOfComplex_smul c f f.property }
  map_one_eq_zero' := by
    apply Subtype.ext
    exact normalizedDerivOfComplex_const 1
  leibniz' := by
    intro f g
    apply Subtype.ext
    change D ((f : ℍ → ℂ) * (g : ℍ → ℂ)) =
      (f : ℍ → ℂ) * D (g : ℍ → ℂ) + (g : ℍ → ℂ) * D (f : ℍ → ℂ)
    rw [normalizedDerivOfComplex_mul f g f.property g.property]
    ring

private def mdiffE2 : mdiffFunctions :=
  ⟨EisensteinSeries.E2, E2_mdifferentiable⟩

private def serreStepCoeff (k : ℤ) (n : ℕ) : mdiffFunctions :=
  -algebraMap ℂ mdiffFunctions (((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * mdiffE2

/-- The native scalar Serre derivative iterated with changing integral weight. -/
def serreIter (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | j + 1, f =>
      Derivative.serreDerivative ((k + 2 * (j : ℤ) : ℤ) : ℂ) (serreIter k j f)

private lemma serreIter_mdifferentiable (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    MDiff (serreIter k n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact serreDerivative_mdifferentiable ((k + 2 * (n : ℤ) : ℤ) : ℂ) ih

private lemma serreIter_eq_monic (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    (⟨serreIter k n f, serreIter_mdifferentiable k n hf⟩ : mdiffFunctions) =
      monicDifferentialIter normalizedDerivation (serreStepCoeff k) n ⟨f, hf⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [monicDifferentialIter, ← ih]
      apply Subtype.ext
      ext τ
      simp only [serreIter, Derivative.serreDerivative_apply]
      change D (serreIter k n f) τ -
          ((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ *
            serreIter k n f τ =
        D (serreIter k n f) τ +
          (-(((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * EisensteinSeries.E2 τ) *
            serreIter k n f τ
      ring

/-- Universal all-order expansion: the coefficient of the top normalized
derivative is one, and every other term has strictly lower order. -/
private theorem serreIter_eq_normalized_sum (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    (⟨serreIter k n f, serreIter_mdifferentiable k n hf⟩ : mdiffFunctions) =
      ∑ i ∈ Finset.range (n + 1),
        monicDifferentialCoeff normalizedDerivation (serreStepCoeff k) n i *
          (normalizedDerivation^[i]) ⟨f, hf⟩ := by
  rw [serreIter_eq_monic]
  exact monicDifferentialIter_eq_sum normalizedDerivation (serreStepCoeff k) n ⟨f, hf⟩

/-- The coefficient matrix changing normalized ordinary derivative columns to
changing-weight Serre columns is upper triangular with diagonal one. -/
private theorem serreCoefficientMatrix_upperUnitriangular (k : ℤ) (s : ℕ) :
    let U : Matrix (Fin s) (Fin s) mdiffFunctions :=
      fun i j => monicDifferentialCoeff normalizedDerivation (serreStepCoeff k) j.val i.val
    U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧ Matrix.det U = 1 := by
  dsimp
  exact ⟨monicDifferentialCoeff_upper normalizedDerivation (serreStepCoeff k) s,
    fun i => monicDifferentialCoeff_diag normalizedDerivation (serreStepCoeff k) i.val,
    monicDifferentialCoeff_det normalizedDerivation (serreStepCoeff k) s⟩

/-- Arbitrary-size determinant transfer from changing-weight Serre columns to
normalized ordinary derivative columns. -/
private theorem serreIter_det_eq_normalizedIter_det {s : ℕ} (k : ℤ)
    (F : Fin s → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) :
    Matrix.det (fun i j : Fin s =>
      (⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩ :
        mdiffFunctions)) =
    Matrix.det (fun i j : Fin s => (normalizedDerivation^[j.val]) ⟨F i, hF i⟩) := by
  let X : Fin s → mdiffFunctions := fun i => ⟨F i, hF i⟩
  calc
    Matrix.det (fun i j : Fin s =>
      (⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩ :
        mdiffFunctions)) =
      Matrix.det (fun i j : Fin s =>
        monicDifferentialIter normalizedDerivation (serreStepCoeff k) j.val (X i)) := by
          apply congrArg Matrix.det
          funext i j
          exact serreIter_eq_monic k j.val (hF i)
    _ = Matrix.det (fun i j : Fin s => (normalizedDerivation^[j.val]) (X i)) :=
      monicDifferentialIter_det normalizedDerivation (serreStepCoeff k) s X
    _ = Matrix.det (fun i j : Fin s =>
      (normalizedDerivation^[j.val]) ⟨F i, hF i⟩) := rfl

private def mdiffEval (τ : ℍ) : mdiffFunctions →+* ℂ where
  toFun f := f.val τ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Point evaluation of the determinant transfer, in the exact scalar matrix
shape consumed by the Wronskian proof. -/
private theorem serreIter_det_apply_eq_normalizedIter_det_apply {s : ℕ} (k : ℤ)
    (F : Fin s → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) (τ : ℍ) :
    Matrix.det (fun i j : Fin s => serreIter k j.val (F i) τ) =
      Matrix.det (fun i j : Fin s =>
        ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val τ) := by
  let L : Matrix (Fin s) (Fin s) mdiffFunctions := fun i j =>
    ⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩
  let R : Matrix (Fin s) (Fin s) mdiffFunctions := fun i j =>
    (normalizedDerivation^[j.val]) ⟨F i, hF i⟩
  have hLR : Matrix.det L = Matrix.det R := by
    exact serreIter_det_eq_normalizedIter_det k F hF
  calc
    Matrix.det (fun i j : Fin s => serreIter k j.val (F i) τ) =
        Matrix.det ((mdiffEval τ).mapMatrix L) := by rfl
    _ = mdiffEval τ (Matrix.det L) := ((mdiffEval τ).map_det L).symm
    _ = mdiffEval τ (Matrix.det R) := congrArg (mdiffEval τ) hLR
    _ = Matrix.det ((mdiffEval τ).mapMatrix R) := (mdiffEval τ).map_det R
    _ = Matrix.det (fun i j : Fin s =>
        ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val τ) := by rfl

end TauCeti.ModularCovariantDifferentialEquations



namespace TauCeti.ModularCovariantDifferentialEquations

/-- The determinant of changing-weight Serre iterates of a finite family. -/
def wronskian {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) : ℍ → ℂ :=
  fun τ => Matrix.det (fun i j : Fin s => serreIter k j.val (F i) τ)

private lemma normalizedDerivation_iterate_apply (f : ℍ → ℂ) (hf : MDiff f) :
    ∀ n (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet),
      ((normalizedDerivation^[n]) ⟨f, hf⟩).val ⟨w, hw⟩ =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ n *
          iteratedDeriv n (f ∘ UpperHalfPlane.ofComplex) w := by
  intro n
  induction n with
  | zero =>
      intro w hw
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply']
      change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv
          (((normalizedDerivation^[n]) ⟨f, hf⟩).val ∘ UpperHalfPlane.ofComplex) w = _
      have heq : (((normalizedDerivation^[n]) ⟨f, hf⟩).val ∘
          UpperHalfPlane.ofComplex) =ᶠ[nhds w]
          fun x => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ n *
            iteratedDeriv n (f ∘ UpperHalfPlane.ofComplex) x := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
        simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx] using ih x hx
      rw [heq.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ]
      ring

private lemma normalizedIter_det_ne_zero {s : ℕ} (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDiff (F i)) (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hOW : ordinaryWronskian (fun i => F i ∘ UpperHalfPlane.ofComplex) z ≠ 0) :
    Matrix.det (fun i j : Fin s =>
      ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val ⟨z, hz⟩) ≠ 0 := by
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hc : c ≠ 0 := by simp [c]
  let O : Matrix (Fin s) (Fin s) ℂ := fun i j =>
    iteratedDeriv j.val (F i ∘ UpperHalfPlane.ofComplex) z
  let N : Matrix (Fin s) (Fin s) ℂ := fun i j =>
    ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val ⟨z, hz⟩
  have hNO : N = O * Matrix.diagonal (fun j : Fin s => c ^ j.val) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rw [show N i j = c ^ j.val * O i j by
      simpa [N, O, c] using normalizedDerivation_iterate_apply (F i) (hF i) j.val z hz]
    ring
  have hdetO : Matrix.det O ≠ 0 := by simpa [ordinaryWronskian, O] using hOW
  have hdetN : Matrix.det N ≠ 0 := by
    rw [hNO, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hdetO (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hc))
  simpa only [N] using hdetN

/-- A linearly independent analytic family has a Wronskian that is not identically zero. -/
theorem wronskian_ne_zero {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) : wronskian k F ≠ 0 := by
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  let Fc : Fin s → ℂ → ℂ := fun i => F i ∘ UpperHalfPlane.ofComplex
  have hUopen : IsOpen U := by
    simpa [U] using UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hUconn : IsPreconnected U := by
    simpa [U] using (convex_halfSpace_im_gt 0).isPreconnected
  have hUne : U.Nonempty := by
    refine ⟨Complex.I, ?_⟩
    simp [U, UpperHalfPlane.upperHalfPlaneSet]
  have hFc : ∀ i, DifferentiableOn ℂ (Fc i) U := by
    intro i
    simpa [Fc, U] using UpperHalfPlane.mdifferentiable_iff.mp (hF i)
  have hliC : LinearIndependent ℂ (fun i => fun z : U => Fc i z) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli c
    funext τ
    have hh := congrFun hc ⟨(τ : ℂ), τ.im_pos⟩
    simpa [Fc, U, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hh
  obtain ⟨z, hzU, hOW⟩ :=
    exists_ordinaryWronskian_ne_zero s U hUopen hUconn hUne Fc hFc hliC
  let τ : ℍ := ⟨z, hzU⟩
  let N : Matrix (Fin s) (Fin s) ℂ :=
    fun i j => ((normalizedDerivation^[j.val]) ⟨F i, hF i⟩).val τ
  have hdetN : Matrix.det N ≠ 0 := by
    simpa [N, τ, U, Fc] using normalizedIter_det_ne_zero F hF z hzU hOW
  have htransfer := serreIter_det_apply_eq_normalizedIter_det_apply k F hF τ
  intro hW
  have hτ := congrFun hW τ
  change Matrix.det (fun i j : Fin s => serreIter k j.val (F i) τ) = 0 at hτ
  rw [htransfer] at hτ
  exact hdetN (by simpa [N] using hτ)

end TauCeti.ModularCovariantDifferentialEquations

namespace TauCeti.ModularCovariantDifferentialEquations

/-- Component rows followed by the test-function row, with all covariant columns. -/
def cofactorMatrix {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) (τ : ℍ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  fun i j => Fin.lastCases (serreIter k j.val y τ)
    (fun r : Fin s => serreIter k j.val (F r) τ) i

/-- The last-row determinant differential operator. -/
def cofactorOperator {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => Matrix.det (cofactorMatrix k F y τ)

/-- The last-row cofactor of a column, independent of the test function. -/
def cofactorCoeff {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (j : Fin (s + 1)) : ℍ → ℂ :=
  fun τ => (-1 : ℂ) ^ (s + j.val) *
    Matrix.det (fun i t : Fin s => serreIter k (Fin.succAbove j t).val (F i) τ)

/-- Laplace expansion of the cofactor operator along its last row. -/
theorem cofactorOperator_eq_sum {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (y : ℍ → ℂ) :
    cofactorOperator k F y =
      fun τ => ∑ j : Fin (s + 1), cofactorCoeff k F j τ * serreIter k j.val y τ := by
  funext τ
  rw [cofactorOperator, Matrix.det_succ_row _ (Fin.last s)]
  apply Finset.sum_congr rfl
  intro j _
  have hminor :
      (cofactorMatrix k F y τ).submatrix (Fin.last s).succAbove j.succAbove =
        fun i t : Fin s => serreIter k (j.succAbove t).val (F i) τ := by
    ext i t
    simp [cofactorMatrix]
  rw [hminor]
  simp only [cofactorMatrix, Fin.val_last, Fin.lastCases_last, cofactorCoeff]
  ring

/-- The last cofactor is exactly the modular Wronskian. -/
theorem cofactorCoeff_last {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ) :
    cofactorCoeff k F (Fin.last s) = wronskian k F := by
  funext τ
  simp only [cofactorCoeff, Fin.val_last, Fin.succAbove_last, Fin.val_castSucc,
    wronskian]
  rw [show s + s = 2 * s by omega, pow_mul]
  norm_num

/-- Every component row is annihilated by its cofactor operator. -/
theorem cofactorOperator_component {s : ℕ} (k : ℤ) (F : Fin s → ℍ → ℂ)
    (i : Fin s) : cofactorOperator k F (F i) = 0 := by
  funext τ
  unfold cofactorOperator
  apply Matrix.det_zero_of_row_eq (i := Fin.last s) (j := i.castSucc)
    (Fin.castSucc_ne_last i).symm
  funext j
  simp [cofactorMatrix]

private lemma slash_serreIter_mdifferentiable {k : ℤ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (serreIter k n f) := by
  induction n with
  | zero => simpa [serreIter] using hf
  | succ n ih =>
      simpa [serreIter] using
        Derivative.serreDerivative_mdifferentiable
          ((k + 2 * (n : ℤ) : ℤ) : ℂ) ih

private lemma serreDerivative_fin_sum {s : ℕ} (w : ℂ) (c : Fin s → ℂ)
    (G : Fin s → ℍ → ℂ)
    (hG : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G i)) :
    Derivative.serreDerivative w (fun z => ∑ i, c i * G i z) =
      fun z => ∑ i, c i * Derivative.serreDerivative w (G i) z := by
  let H : Fin s → ℍ → ℂ := fun i => c i • G i
  have hH (i : Fin s) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (H i) :=
    (hG i).const_smul (c i)
  have hsum (t : Finset (Fin s)) :
      Derivative.serreDerivative w (∑ i ∈ t, H i) =
        ∑ i ∈ t, Derivative.serreDerivative w (H i) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have hz : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
          change Derivative.normalizedDerivOfComplex (fun _ => (0 : ℂ)) = 0
          exact Derivative.normalizedDerivOfComplex_const 0
        simp [hz]
        rfl
    | @insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          Derivative.serreDerivative_add]
        · rw [ih]
        · exact hH i
        · exact MDifferentiable.sum fun j _ => hH j
  classical
  have hlhs : (fun z => ∑ i, c i * G i z) = ∑ i, H i := by
    ext z
    simp [H, Pi.smul_apply, smul_eq_mul]
  have hrhs :
      (fun z => ∑ i, c i * Derivative.serreDerivative w (G i) z) =
        ∑ i, c i • Derivative.serreDerivative w (G i) := by
    ext z
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hrhs, hsum]
  apply Finset.sum_congr rfl
  intro i _
  exact Derivative.serreDerivative_smul w (c i) (hG i)

private lemma serreIter_fin_sum {s : ℕ} (k : ℤ) (n : ℕ) (c : Fin s → ℂ)
    (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) :
    serreIter k n (fun z => ∑ i, c i * F i z) =
      fun z => ∑ i, c i * serreIter k n (F i) z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [serreIter]
      rw [ih]
      exact serreDerivative_fin_sum _ c (fun i => serreIter k n (F i))
        (fun i => slash_serreIter_mdifferentiable (hF i) n)

private lemma serreIter_slash {k : ℤ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (n : ℕ) (g : SL(2, ℤ)) :
    (serreIter k n f) ∣[k + 2 * (n : ℤ)] g = serreIter k n (f ∣[k] g) := by
  induction n with
  | zero => simp [serreIter]
  | succ n ih =>
      rw [show k + 2 * ((n + 1 : ℕ) : ℤ) = (k + 2 * (n : ℤ)) + 2 by push_cast; ring]
      simp only [serreIter]
      rw [Derivative.serreDerivative_slash_equivariant
        (slash_serreIter_mdifferentiable hf n), ih]

private lemma det_slash_columns {s : ℕ} (w : Fin s → ℤ)
    (A : Fin s → Fin s → ℍ → ℂ) (g : SL(2, ℤ)) :
    (fun z => Matrix.det ((fun i j => A i j z) : Matrix (Fin s) (Fin s) ℂ))
        ∣[∑ j, w j] g =
      fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix (Fin s) (Fin s) ℂ) := by
  classical
  have hleft :
      (fun z => Matrix.det ((fun i j => A i j z) : Matrix (Fin s) (Fin s) ℂ)) =
        ∑ σ : Equiv.Perm (Fin s), (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (fun z => ∏ i, A (σ i) i z) := by
    funext z
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => A i j z) : Matrix (Fin s) (Fin s) ℂ))
  have hright :
      (fun z => Matrix.det
        ((fun i j => (A i j ∣[w j] g) z) : Matrix (Fin s) (Fin s) ℂ)) =
        ∑ σ : Equiv.Perm (Fin s), (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (∏ i, A (σ i) i ∣[w i] g) := by
    funext z
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => (A i j ∣[w j] g) z) : Matrix (Fin s) (Fin s) ℂ))
  rw [hleft, hright, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ModularForm.SL_smul_slash]
  congr 1
  rw [show (fun z => ∏ i, A (σ i) i z) = ∏ i, A (σ i) i by
    funext z
    simp]
  simpa [ModularForm.SL_slash] using
    (ModularForm.prod_slash_sum_weights
      (k := w) (f := fun j => A (σ j) j) (s := Finset.univ)
      (g := (g : GL (Fin 2) ℝ)))

private lemma sum_column_weights (s : ℕ) (k : ℤ) :
    (∑ j : Fin s, (k + 2 * (j.val : ℤ))) = (s : ℤ) * (k + (s : ℤ) - 1) := by
  calc
    (∑ j : Fin s, (k + 2 * (j.val : ℤ))) =
        ∑ j ∈ Finset.range s, (k + 2 * (j : ℤ)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => k + 2 * (j : ℤ)) s
    _ = (s : ℤ) * (k + (s : ℤ) - 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have h := congrArg (fun n : ℕ => (n : ℤ))
        (Finset.sum_range_id_mul_two s)
      simp only [Nat.cast_mul, Nat.cast_sum] at h
      have hmul : (∑ i ∈ Finset.range s, 2 * (i : ℤ)) =
          (∑ i ∈ Finset.range s, (i : ℤ)) * 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hmul]
      cases s with
      | zero => simp
      | succ s =>
          norm_num at h ⊢
          linear_combination h

private lemma sum_succAbove_column_weights (s : ℕ) (k : ℤ) (l : Fin (s + 1)) :
    (∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ))) =
      (s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ) := by
  have hall := sum_column_weights (s + 1) k
  have hsplit :
      (∑ j : Fin (s + 1), (k + 2 * (j.val : ℤ))) =
        (k + 2 * (l.val : ℤ)) +
          ∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ)) :=
    Fin.sum_univ_succAbove
      (fun j : Fin (s + 1) => k + 2 * (j.val : ℤ)) l
  calc
    (∑ t : Fin s, (k + 2 * ((Fin.succAbove l t).val : ℤ))) =
        (∑ j : Fin (s + 1), (k + 2 * (j.val : ℤ))) -
          (k + 2 * (l.val : ℤ)) := by omega
    _ = (s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ) := by
      rw [hall]
      push_cast
      ring

/-- The modular Wronskian transforms with its total weight and determinant character. -/
theorem wronskian_slash {s : ℕ} (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Γ →* GL (Fin s) ℂ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ (γ : Γ) i,
      (F i) ∣[k] (γ : SL(2, ℤ)) =
        fun τ => ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j * F j τ)
    (γ : Γ) :
    (wronskian k F) ∣[(s : ℤ) * (k + (s : ℤ) - 1)] (γ : SL(2, ℤ)) =
      fun τ => Matrix.det (ρ γ : Matrix (Fin s) (Fin s) ℂ) * wronskian k F τ := by
  change
    (fun z => Matrix.det
      ((fun (i j : Fin s) => serreIter k j.val (F i) z) : Matrix (Fin s) (Fin s) ℂ))
        ∣[(s : ℤ) * (k + (s : ℤ) - 1)] (γ : SL(2, ℤ)) = _
  rw [← sum_column_weights s k]
  rw [det_slash_columns (fun j : Fin s => k + 2 * (j.val : ℤ))
    (fun i j => serreIter k j.val (F i))]
  funext τ
  have hentry (i j : Fin s) :
      ((serreIter k j.val (F i)) ∣[k + 2 * (j.val : ℤ)] (γ : SL(2, ℤ))) =
        fun z => ∑ r, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r *
          serreIter k j.val (F r) z := by
    rw [serreIter_slash (hF i), hρ]
    exact serreIter_fin_sum k j.val
      (fun r => (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r) F hF
  simp_rw [hentry]
  let B : Matrix (Fin s) (Fin s) ℂ :=
    fun i j => serreIter k j.val (F i) τ
  change Matrix.det ((ρ γ : Matrix (Fin s) (Fin s) ℂ) * B) = _
  rw [Matrix.det_mul]
  rfl

/-- A cofactor coefficient transforms with the weight of its retained columns. -/
theorem cofactorCoeff_slash {s : ℕ} (k : ℤ) (Γ : Subgroup SL(2, ℤ))
    (ρ : Γ →* GL (Fin s) ℂ) (F : Fin s → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ (γ : Γ) i,
      (F i) ∣[k] (γ : SL(2, ℤ)) =
        fun τ => ∑ j, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i j * F j τ)
    (l : Fin (s + 1)) (γ : Γ) :
    (cofactorCoeff k F l) ∣[(s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ)]
      (γ : SL(2, ℤ)) =
      fun τ => Matrix.det (ρ γ : Matrix (Fin s) (Fin s) ℂ) *
        cofactorCoeff k F l τ := by
  change
    ((((-1 : ℂ) ^ (s + l.val)) •
      (fun z => Matrix.det
        ((fun (i t : Fin s) =>
          serreIter k (Fin.succAbove l t).val (F i) z) :
            Matrix (Fin s) (Fin s) ℂ)))
      ∣[(s : ℤ) * (k + (s : ℤ) + 1) - 2 * (l.val : ℤ)]
        (γ : SL(2, ℤ))) = _
  rw [← sum_succAbove_column_weights s k l]
  rw [ModularForm.SL_smul_slash]
  rw [det_slash_columns
    (fun t : Fin s => k + 2 * ((Fin.succAbove l t).val : ℤ))
    (fun i t => serreIter k (Fin.succAbove l t).val (F i))]
  funext τ
  have hentry (i t : Fin s) :
      ((serreIter k (Fin.succAbove l t).val (F i))
          ∣[k + 2 * ((Fin.succAbove l t).val : ℤ)] (γ : SL(2, ℤ))) =
        fun z => ∑ r, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r *
          serreIter k (Fin.succAbove l t).val (F r) z := by
    rw [serreIter_slash (hF i), hρ]
    exact serreIter_fin_sum k (Fin.succAbove l t).val
      (fun r => (ρ γ : Matrix (Fin s) (Fin s) ℂ) i r) F hF
  simp_rw [hentry]
  let B : Matrix (Fin s) (Fin s) ℂ :=
    fun i t => serreIter k (Fin.succAbove l t).val (F i) τ
  change (-1 : ℂ) ^ (s + l.val) *
      Matrix.det ((ρ γ : Matrix (Fin s) (Fin s) ℂ) * B) = _
  rw [Matrix.det_mul]
  simp [cofactorCoeff, B]
  ring

end TauCeti.ModularCovariantDifferentialEquations
