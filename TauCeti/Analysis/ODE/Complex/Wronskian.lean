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

/-!
# Wronskians of holomorphic functions

A linearly independent finite family of holomorphic functions on a nonempty connected open
subset of the complex plane has a Wronskian which is nonzero at some point.
-/

public section
noncomputable section

open scoped BigOperators

namespace TauCeti.Analysis.ODE.Complex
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
@[expose] public def ordinaryWronskian {s : ℕ} (F : Fin s → ℂ → ℂ) : ℂ → ℂ :=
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
/-- A linearly independent holomorphic family has a Wronskian nonzero at some point. -/
theorem exists_ordinaryWronskian_ne_zero :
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

end TauCeti.Analysis.ODE.Complex
