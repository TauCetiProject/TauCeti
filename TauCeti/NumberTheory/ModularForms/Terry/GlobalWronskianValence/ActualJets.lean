/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Actual changing-weight Serre jets

This is the analytic first stage of the global Wronskian divisor construction from
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in Roadmap PR #5007
(accepted-files packet SHA-256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`).

The entries below are functions on the upper half-plane.  In particular, the determinant is not
a formal jet matrix or a fitted Fourier prefix.  Its transformation law, cusp descent and global
divisor are proved in the subsequent stages of `GlobalWronskianValence`.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

namespace TauCeti.GlobalWronskianValence

/-- The weight of the determinant of the first `r` changing-weight Serre derivatives of
weight-`k` functions. -/
@[expose] public def totalWeight (r : ℕ) (k : ℤ) : ℤ :=
  (r : ℤ) * (k + (r : ℤ) - 1)

/-! We reproduce the analytic Wronskian induction from the frozen input here because the
upstream source is not yet available at the task's public base revision. -/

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
/-- A linearly independent holomorphic family has a Wronskian nonzero at some point. -/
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


/-! The next private algebraic stage is the determinant-preserving triangular change from
monic differential iterates to ordinary iterates.  It is kept here rather than importing the
unlanded roadmap implementation. -/

private def monicIter {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : ℕ → A) : ℕ → A → A
  | 0, x => x
  | n + 1, x => δ (monicIter δ a n x) + a n * monicIter δ a n x

private def monicCoeff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : ℕ → A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => δ (monicCoeff δ a n 0) + a n * monicCoeff δ a n 0
  | n + 1, i + 1 => δ (monicCoeff δ a n (i + 1)) +
      a n * monicCoeff δ a n (i + 1) + monicCoeff δ a n i

private lemma monicCoeff_of_lt {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : ℕ → A) {n i : ℕ} (h : n < i) :
    monicCoeff δ a n i = 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp_all [monicCoeff]
  | succ n ih =>
      cases i with
      | zero => omega
      | succ i =>
          simp only [monicCoeff]
          rw [ih (by omega), map_zero, mul_zero, zero_add, ih (by omega), add_zero]

private lemma monicCoeff_diag {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) : monicCoeff δ a n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [monicCoeff]
      rw [monicCoeff_of_lt δ a (Nat.lt_succ_self n), map_zero, mul_zero]
      simpa using ih

private lemma sum_shift_identity {A : Type*} [CommRing A]
    (c d y : ℕ → A) (n : ℕ) (hd : d (n + 1) = 0) :
    (∑ i ∈ Finset.range (n + 1), d i * y i) +
        ∑ i ∈ Finset.range (n + 1), c i * y (i + 1) =
      d 0 * y 0 + ∑ i ∈ Finset.range (n + 1), (d (i + 1) + c i) * y (i + 1) := by
  rw [Finset.sum_range_succ' (f := fun i => d i * y i)]
  rw [Finset.sum_range_succ (f := fun i => c i * y (i + 1))]
  rw [Finset.sum_range_succ (f := fun i => (d (i + 1) + c i) * y (i + 1))]
  simp only [hd, zero_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma monicIter_eq_sum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) (x : A) :
    monicIter δ a n x =
      ∑ i ∈ Finset.range (n + 1), monicCoeff δ a n i * (δ^[i]) x := by
  induction n with
  | zero => simp [monicIter, monicCoeff]
  | succ n ih =>
      rw [monicIter, ih]
      let c : ℕ → A := fun i => monicCoeff δ a n i
      let d : ℕ → A := fun i => δ (c i) + a n * c i
      let y : ℕ → A := fun i => (δ^[i]) x
      calc
        δ (∑ i ∈ Finset.range (n + 1), c i * y i) +
            a n * (∑ i ∈ Finset.range (n + 1), c i * y i) =
          (∑ i ∈ Finset.range (n + 1), d i * y i) +
            ∑ i ∈ Finset.range (n + 1), c i * y (i + 1) := by
              simp only [map_sum, Derivation.leibniz, Finset.sum_add_distrib,
                Finset.mul_sum, c, d, y, Function.iterate_succ_apply', smul_eq_mul,
                add_mul]
              rw [show (∑ i ∈ Finset.range (n + 1), (δ^[i]) x *
                  δ (monicCoeff δ a n i)) =
                  ∑ i ∈ Finset.range (n + 1),
                    δ (monicCoeff δ a n i) * (δ^[i]) x by
                exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
              rw [show (∑ i ∈ Finset.range (n + 1),
                  a n * (monicCoeff δ a n i * (δ^[i]) x)) =
                  ∑ i ∈ Finset.range (n + 1),
                    (a n * monicCoeff δ a n i) * (δ^[i]) x by
                exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)]
              abel
        _ = d 0 * y 0 + ∑ i ∈ Finset.range (n + 1),
              (d (i + 1) + c i) * y (i + 1) := by
              apply sum_shift_identity c d y n
              simp [d, c, monicCoeff_of_lt]
        _ = ∑ i ∈ Finset.range (n + 2),
              monicCoeff δ a (n + 1) i * (δ^[i]) x := by
              rw [Finset.sum_range_succ' (n := n + 1)]
              simp only [monicCoeff, c, d, y, Function.iterate_zero_apply,
                Function.iterate_succ_apply']
              rw [add_comm]

private lemma monicIter_det {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) (a : ℕ → A) (r : ℕ) (x : Fin r → A) :
    Matrix.det (fun i j : Fin r => monicIter δ a j.val (x i)) =
      Matrix.det (fun i j : Fin r => (δ^[j.val]) (x i)) := by
  let B : Matrix (Fin r) (Fin r) A := fun i j => (δ^[j.val]) (x i)
  let U : Matrix (Fin r) (Fin r) A := fun i j => monicCoeff δ a j.val i.val
  have hU : Matrix.IsUpperTriangular U := fun i j hij => monicCoeff_of_lt δ a hij
  have hdetU : Matrix.det U = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [U, monicCoeff_diag]
  have hmatrix : (fun i j : Fin r => monicIter δ a j.val (x i)) = B * U := by
    ext i j
    rw [monicIter_eq_sum]
    let g : ℕ → A := fun q => (δ^[q]) (x i) * monicCoeff δ a j.val q
    change (∑ q ∈ Finset.range (j.val + 1),
        monicCoeff δ a j.val q * (δ^[q]) (x i)) = ∑ q : Fin r, g q.val
    rw [Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_iff.mpr j.isLt))]
    · exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)
    · intro q hqr hq
      rw [Finset.mem_range] at hqr
      simp only [Finset.mem_range] at hq
      rw [monicCoeff_of_lt δ a (by omega), zero_mul]
  rw [hmatrix, Matrix.det_mul, hdetU, mul_one]

/-- Iteration of the native Serre derivative, increasing the weight by two at each step. -/
@[expose] public def serreIter (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, f => f
  | n + 1, f =>
      Derivative.serreDerivative
        ((k + 2 * (n : ℤ) : ℤ) : ℂ) (serreIter k n f)

@[simp] theorem serreIter_zero (k : ℤ) (f : ℍ → ℂ) : serreIter k 0 f = f := rfl

@[simp] theorem serreIter_succ (k : ℤ) (n : ℕ) (f : ℍ → ℂ) :
    serreIter k (n + 1) f =
      Derivative.serreDerivative
        ((k + 2 * (n : ℤ) : ℤ) : ℂ) (serreIter k n f) := rfl

/-- Every entry of the actual Serre jet remains holomorphic. -/
theorem serreIter_mdifferentiable (k : ℤ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (serreIter k n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      exact Derivative.serreDerivative_mdifferentiable
        ((k + 2 * (n : ℤ) : ℤ) : ℂ) ih

private lemma norm_normalizedDeriv_le_on_unit_circle {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {z : ℍ} (hz : 1 < z.im) {M : ℝ}
    (hM : ∀ w ∈ Metric.sphere (z : ℂ) 1, ‖(f ∘ UpperHalfPlane.ofComplex) w‖ ≤ M) :
    ‖Derivative.normalizedDerivOfComplex f z‖ ≤
      ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * M := by
  have him : ∀ w ∈ Metric.closedBall (z : ℂ) 1, 0 < w.im := by
    intro w hw
    have h := (Complex.abs_im_le_norm (w - (z : ℂ))).trans
      (mem_closedBall_iff_norm.mp hw)
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at h
    linarith [h.1]
  have hd : ‖deriv (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)‖ ≤ M := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1)
      ((UpperHalfPlane.mdifferentiable_iff.mp hf).diffContOnCl_ball
        fun w hw => him w hw) hM
  calc
    ‖Derivative.normalizedDerivOfComplex f z‖ =
        ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          ‖deriv (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)‖ := by
      simp [Derivative.normalizedDerivOfComplex]
    _ ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * M := by gcongr

/-- A normalized derivative of a holomorphic function of finite exponential growth again has
finite exponential growth.  The doubled rate is convenient for iteration and avoids any
boundedness hypothesis. -/
theorem normalizedDeriv_isBigO_exp {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im)) :
    Derivative.normalizedDerivOfComplex f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((2 * C) * z.im) := by
  rw [Asymptotics.isBigO_iff] at hgrowth ⊢
  obtain ⟨c, hc⟩ := hgrowth
  have hcmem : {z : ℍ | ‖f z‖ ≤ c * ‖Real.exp (C * z.im)‖} ∈
      UpperHalfPlane.atImInfty := hc
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hcmem
  refine ⟨‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * |c|, ?_⟩
  apply (UpperHalfPlane.atImInfty_mem _).mpr
  refine ⟨max (A + 1) 2, fun z hz => ?_⟩
  have hzA : A + 1 ≤ z.im := (le_max_left _ _).trans hz
  have hz2 : 2 ≤ z.im := (le_max_right _ _).trans hz
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere (z : ℂ) 1) :
      ‖(f ∘ UpperHalfPlane.ofComplex) w‖ ≤ |c| * Real.exp ((2 * C) * z.im) := by
    have hwabs := Complex.abs_im_le_norm (w - (z : ℂ))
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    rw [hw] at hwabs
    rw [Complex.sub_im, UpperHalfPlane.coe_im, abs_le] at hwabs
    have hwA : A ≤ w.im := by linarith [hwabs.1]
    have hwpos : 0 < w.im := by linarith [hwabs.1, hz2]
    have hbound := hA ⟨w, hwpos⟩ hwA
    change ‖f ⟨w, hwpos⟩‖ ≤ c * ‖Real.exp (C * w.im)‖ at hbound
    simp only [Real.norm_eq_abs, Real.abs_exp] at hbound
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwpos]
    calc
      ‖f ⟨w, hwpos⟩‖ ≤ c * Real.exp (C * w.im) := hbound
      _ ≤ |c| * Real.exp (C * w.im) := by
        gcongr
        exact le_abs_self c
      _ ≤ |c| * Real.exp ((2 * C) * z.im) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg c)
        have hwim : w.im ≤ 2 * z.im := by linarith [hwabs.2, hz2]
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_left hwim hC)
  have hzstrict : 1 < z.im := by linarith
  refine (norm_normalizedDeriv_le_on_unit_circle hf hzstrict hcircle).trans ?_
  simp only [Real.norm_eq_abs, Real.abs_exp]
  ring_nf
  exact le_rfl

private theorem isBigO_exp_mono {f : ℍ → ℂ} {C C' : ℝ} (hCC' : C ≤ C')
    (hf : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C' * z.im) :=
  hf.trans (Asymptotics.isBigO_of_le _ fun z => by
    simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hCC' z.im_pos.le)

/-- The Serre derivative preserves finite exponential growth, with a harmless doubling of a
nonnegative rate. -/
theorem serreDerivative_isBigO_exp (w : ℂ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    Derivative.serreDerivative w f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((2 * C) * z.im) := by
  have hD := normalizedDeriv_isBigO_exp hf hC hgrowth
  have hEf : (fun z => (w * 12⁻¹) * EisensteinSeries.E2 z * f z) =O[
      UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im) := by
    have hw : (fun _ : ℍ => w * 12⁻¹) =O[UpperHalfPlane.atImInfty]
        fun _ => (1 : ℝ) := Filter.const_boundedAtFilter _ _
    have hE : EisensteinSeries.E2 =O[UpperHalfPlane.atImInfty]
        fun _ => (1 : ℝ) := EisensteinSeries.isBoundedAtImInfty_E2
    simpa only [one_mul] using
      (hw.mul hE).mul hgrowth
  exact hD.sub (isBigO_exp_mono (by linarith) hEf)

/-- Every actual changing-weight Serre iterate has finite exponential growth, derived from the
growth of the original function. -/
theorem serreIter_isBigO_exp (k : ℤ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    serreIter k n f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (((2 : ℝ) ^ n * C) * z.im) := by
  induction n with
  | zero => simpa using hgrowth
  | succ n ih =>
      have hrate : 0 ≤ (2 : ℝ) ^ n * C := mul_nonneg (by positivity) hC
      have h := serreDerivative_isBigO_exp
        (((k + 2 * (n : ℤ) : ℤ) : ℂ))
        (serreIter_mdifferentiable k n hf) hrate ih
      simpa only [serreIter_succ, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

private def mdiffFunctions : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  algebraMap_mem' c := by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (fun _ : ℍ => c)
    exact mdifferentiable_const

private def normalizedDerivation : Derivation ℂ mdiffFunctions mdiffFunctions where
  toLinearMap :=
    { toFun := fun f => ⟨Derivative.normalizedDerivOfComplex (f : ℍ → ℂ),
        Derivative.normalizedDerivOfComplex_mdifferentiable f.property⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact Derivative.normalizedDerivOfComplex_add f g f.property g.property
      map_smul' := by
        intro c f
        apply Subtype.ext
        exact Derivative.normalizedDerivOfComplex_smul c f f.property }
  map_one_eq_zero' := by
    apply Subtype.ext
    exact Derivative.normalizedDerivOfComplex_const 1
  leibniz' := by
    intro f g
    apply Subtype.ext
    change Derivative.normalizedDerivOfComplex ((f : ℍ → ℂ) * (g : ℍ → ℂ)) =
      (f : ℍ → ℂ) * Derivative.normalizedDerivOfComplex (g : ℍ → ℂ) +
        (g : ℍ → ℂ) * Derivative.normalizedDerivOfComplex (f : ℍ → ℂ)
    rw [Derivative.normalizedDerivOfComplex_mul f g f.property g.property]
    ring

private def mdiffE2 : mdiffFunctions :=
  ⟨EisensteinSeries.E2, E2_mdifferentiable⟩

private def serreStepCoeff (k : ℤ) (n : ℕ) : mdiffFunctions :=
  -algebraMap ℂ mdiffFunctions (((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * mdiffE2

private lemma serreIter_eq_monic (k : ℤ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) :
    (⟨serreIter k n f, serreIter_mdifferentiable k n hf⟩ : mdiffFunctions) =
      monicIter normalizedDerivation (serreStepCoeff k) n ⟨f, hf⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [monicIter, ← ih]
      apply Subtype.ext
      ext τ
      simp only [serreIter_succ, Derivative.serreDerivative_apply]
      change Derivative.normalizedDerivOfComplex (serreIter k n f) τ -
          ((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ *
            serreIter k n f τ =
        Derivative.normalizedDerivOfComplex (serreIter k n f) τ +
          (-(((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * EisensteinSeries.E2 τ) *
            serreIter k n f τ
      ring

private lemma normalizedDerivation_iterate_val (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) :
    ∀ n, ((normalizedDerivation^[n]) ⟨f, hf⟩).val =
      (Derivative.normalizedDerivOfComplex^[n]) f := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change Derivative.normalizedDerivOfComplex
          (((normalizedDerivation^[n]) ⟨f, hf⟩).val) =
        Derivative.normalizedDerivOfComplex
          ((Derivative.normalizedDerivOfComplex^[n]) f)
      rw [ih]

private theorem serreDerivative_fin_sum {r : ℕ} (w : ℂ) (c : Fin r → ℂ)
    (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) :
    Derivative.serreDerivative w (fun τ => ∑ i, c i * F i τ) =
      fun τ => ∑ i, c i * Derivative.serreDerivative w (F i) τ := by
  let G : Fin r → ℍ → ℂ := fun i => c i • F i
  have hG (i : Fin r) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (G i) :=
    (hF i).const_smul (c i)
  have hsum (t : Finset (Fin r)) :
      Derivative.serreDerivative w (∑ i ∈ t, G i) =
        ∑ i ∈ t, Derivative.serreDerivative w (G i) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have hz : Derivative.normalizedDerivOfComplex (0 : ℍ → ℂ) = 0 := by
          change Derivative.normalizedDerivOfComplex (fun _ => (0 : ℂ)) = 0
          exact Derivative.normalizedDerivOfComplex_const 0
        ext τ
        simp [Derivative.serreDerivative_apply, hz]
    | @insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          Derivative.serreDerivative_add]
        · rw [ih]
        · exact hG i
        · exact MDifferentiable.sum fun j _ => hG j
  classical
  have hlhs : (fun τ => ∑ i, c i * F i τ) = ∑ i, G i := by
    ext τ
    simp [G, Pi.smul_apply, smul_eq_mul]
  have hrhs :
      (fun τ => ∑ i, c i * Derivative.serreDerivative w (F i) τ) =
        ∑ i, c i • Derivative.serreDerivative w (F i) := by
    ext τ
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hrhs, hsum]
  apply Finset.sum_congr rfl
  intro i _
  exact Derivative.serreDerivative_smul w (c i) (hF i)

/-- Changing-weight Serre iteration commutes with finite complex linear combinations. -/
theorem serreIter_sum {r : ℕ} (k : ℤ) (n : ℕ) (c : Fin r → ℂ)
    (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) :
    serreIter k n (fun τ => ∑ i, c i * F i τ) =
      fun τ => ∑ i, c i * serreIter k n (F i) τ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [serreIter_succ]
      rw [ih]
      exact serreDerivative_fin_sum _ c (fun i => serreIter k n (F i))
        (fun i => serreIter_mdifferentiable k n (hF i))

/-- Changing-weight Serre iteration is equivariant for the modular slash action. -/
theorem serreIter_slash {k : ℤ} {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (n : ℕ) (γ : SL(2, ℤ)) :
    (serreIter k n f) ∣[k + 2 * (n : ℤ)] γ = serreIter k n (f ∣[k] γ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show k + 2 * ((n + 1 : ℕ) : ℤ) = (k + 2 * (n : ℤ)) + 2 by
        push_cast
        ring]
      simp only [serreIter_succ]
      rw [Derivative.serreDerivative_slash_equivariant
        (serreIter_mdifferentiable k n hf), ih]

/-- The actual changing-weight Serre jet matrix of a finite component family. -/
@[expose] public def serreJetMatrix {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) (τ : ℍ) :
    Matrix (Fin r) (Fin r) ℂ :=
  fun i j => serreIter k j.val (F i) τ

/-- The actual changing-weight Serre Wronskian. -/
@[expose] public def wronskian {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) : ℍ → ℂ :=
  fun τ => Matrix.det (serreJetMatrix k F τ)

@[simp] theorem wronskian_apply {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ) (τ : ℍ) :
    wronskian k F τ = Matrix.det (serreJetMatrix k F τ) := rfl

private def mdiffEval (τ : ℍ) : mdiffFunctions →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp mdiffFunctions.val.toRingHom

/-- The actual Serre determinant equals the determinant of normalized ordinary derivatives. -/
theorem wronskian_eq_det_normalizedDeriv {r : ℕ} (k : ℤ)
    (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) (τ : ℍ) :
    wronskian k F τ = Matrix.det (fun i j : Fin r =>
      (Derivative.normalizedDerivOfComplex^[j.val]) (F i) τ) := by
  let X : Fin r → mdiffFunctions := fun i => ⟨F i, hF i⟩
  let L : Matrix (Fin r) (Fin r) mdiffFunctions := fun i j =>
    ⟨serreIter k j.val (F i), serreIter_mdifferentiable k j.val (hF i)⟩
  let R : Matrix (Fin r) (Fin r) mdiffFunctions := fun i j =>
    (normalizedDerivation^[j.val]) (X i)
  have hLR : Matrix.det L = Matrix.det R := by
    calc
      Matrix.det L = Matrix.det (fun i j : Fin r =>
          monicIter normalizedDerivation (serreStepCoeff k) j.val (X i)) := by
        apply congrArg Matrix.det
        funext i j
        exact serreIter_eq_monic k j.val (hF i)
      _ = Matrix.det R := monicIter_det normalizedDerivation (serreStepCoeff k) r X
  calc
    wronskian k F τ = Matrix.det ((mdiffEval τ).mapMatrix L) := by
      apply congrArg Matrix.det
      ext i j
      rfl
    _ = mdiffEval τ (Matrix.det L) := ((mdiffEval τ).map_det L).symm
    _ = mdiffEval τ (Matrix.det R) := congrArg (mdiffEval τ) hLR
    _ = Matrix.det ((mdiffEval τ).mapMatrix R) := (mdiffEval τ).map_det R
    _ = Matrix.det (fun i j : Fin r =>
        (Derivative.normalizedDerivOfComplex^[j.val]) (F i) τ) := by
      apply congrArg Matrix.det
      ext i j
      exact congrFun (normalizedDerivation_iterate_val (F i) (hF i) j.val) τ

private lemma normalizedDeriv_iterate_apply (f : ℍ → ℂ) :
    ∀ n (w : ℂ) (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet),
      (Derivative.normalizedDerivOfComplex^[n]) f ⟨w, hw⟩ =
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
          (((Derivative.normalizedDerivOfComplex^[n]) f) ∘
            UpperHalfPlane.ofComplex) w = _
      have heq : (((Derivative.normalizedDerivOfComplex^[n]) f) ∘
          UpperHalfPlane.ofComplex) =ᶠ[nhds w]
          fun x => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ n *
            iteratedDeriv n (f ∘ UpperHalfPlane.ofComplex) x := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
        simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx] using ih x hx
      rw [heq.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ]
      ring

private lemma normalizedIter_det_ne_zero {r : ℕ} (F : Fin r → ℍ → ℂ)
    (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hOW : ordinaryWronskian (fun i => F i ∘ UpperHalfPlane.ofComplex) z ≠ 0) :
    Matrix.det (fun i j : Fin r =>
      (Derivative.normalizedDerivOfComplex^[j.val]) (F i) ⟨z, hz⟩) ≠ 0 := by
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hc : c ≠ 0 := by simp [c]
  let O : Matrix (Fin r) (Fin r) ℂ := fun i j =>
    iteratedDeriv j.val (F i ∘ UpperHalfPlane.ofComplex) z
  let N : Matrix (Fin r) (Fin r) ℂ := fun i j =>
    (Derivative.normalizedDerivOfComplex^[j.val]) (F i) ⟨z, hz⟩
  have hNO : N = O * Matrix.diagonal (fun j : Fin r => c ^ j.val) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rw [show N i j = c ^ j.val * O i j by
      simpa [N, O, c] using normalizedDeriv_iterate_apply (F i) j.val z hz]
    ring
  have hdetO : Matrix.det O ≠ 0 := by simpa [ordinaryWronskian, O] using hOW
  change Matrix.det N ≠ 0
  rw [hNO, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero hdetO (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hc))

/-- A linearly independent analytic family has an actual Serre Wronskian that is not
identically zero. -/
theorem wronskian_ne_zero {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hli : LinearIndependent ℂ F) : wronskian k F ≠ 0 := by
  let U : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  let Fc : Fin r → ℂ → ℂ := fun i => F i ∘ UpperHalfPlane.ofComplex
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
    exists_ordinaryWronskian_ne_zero r U hUopen hUconn hUne Fc hFc hliC
  let τ : ℍ := ⟨z, hzU⟩
  have hdetN : Matrix.det (fun i j : Fin r =>
      (Derivative.normalizedDerivOfComplex^[j.val]) (F i) τ) ≠ 0 := by
    simpa [τ, U, Fc] using normalizedIter_det_ne_zero F z hzU hOW
  intro hW
  have hτ := congrFun hW τ
  change wronskian k F τ = 0 at hτ
  rw [wronskian_eq_det_normalizedDeriv k F hF τ] at hτ
  exact hdetN hτ

/-- The determinant of actual holomorphic Serre jets is holomorphic. -/
theorem wronskian_mdifferentiable {r : ℕ} (k : ℤ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (wronskian k F) := by
  classical
  rw [show wronskian k F = ∑ σ : Equiv.Perm (Fin r),
      (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
        (fun τ => ∏ i, serreIter k i.val (F (σ i)) τ) by
    funext τ
    simpa [wronskian, serreJetMatrix, Finset.sum_apply, Finset.prod_apply,
      Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply' (serreJetMatrix k F τ))]
  apply MDifferentiable.sum
  intro σ _
  apply MDifferentiable.const_smul
  rw [show (fun τ => ∏ i, serreIter k i.val (F (σ i)) τ) =
      ∏ i : Fin r, serreIter k i.val (F (σ i)) by
    funext τ
    simp]
  apply MDifferentiable.prod
  intro i _
  exact serreIter_mdifferentiable k i.val (hF (σ i))

private theorem det_slash_columns {r : ℕ} (w : Fin r → ℤ)
    (A : Fin r → Fin r → ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun τ => Matrix.det ((fun i j => A i j τ) : Matrix (Fin r) (Fin r) ℂ))
        ∣[∑ j, w j] γ =
      fun τ => Matrix.det
        ((fun i j => (A i j ∣[w j] γ) τ) : Matrix (Fin r) (Fin r) ℂ) := by
  classical
  have hleft :
      (fun τ => Matrix.det ((fun i j => A i j τ) : Matrix (Fin r) (Fin r) ℂ)) =
        ∑ σ : Equiv.Perm (Fin r), (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (fun τ => ∏ i, A (σ i) i τ) := by
    funext τ
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply' ((fun i j => A i j τ) : Matrix (Fin r) (Fin r) ℂ))
  have hright :
      (fun τ => Matrix.det
        ((fun i j => (A i j ∣[w j] γ) τ) : Matrix (Fin r) (Fin r) ℂ)) =
        ∑ σ : Equiv.Perm (Fin r), (((Equiv.Perm.sign σ : ℤ) : ℂ)) •
          (∏ i, A (σ i) i ∣[w i] γ) := by
    funext τ
    simpa only [Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul] using
      (Matrix.det_apply'
        ((fun i j => (A i j ∣[w j] γ) τ) : Matrix (Fin r) (Fin r) ℂ))
  rw [hleft, hright, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ModularForm.SL_smul_slash]
  congr 1
  rw [show (fun τ => ∏ i, A (σ i) i τ) = ∏ i, A (σ i) i by
    funext τ
    simp]
  simpa [ModularForm.SL_slash] using
    (ModularForm.prod_slash_sum_weights
      (k := w) (f := fun j => A (σ j) j) (s := Finset.univ)
      (g := (γ : GL (Fin 2) ℝ)))

private lemma sum_column_weights (r : ℕ) (k : ℤ) :
    (∑ j : Fin r, (k + 2 * (j.val : ℤ))) = totalWeight r k := by
  rw [show (∑ j : Fin r, (k + 2 * (j.val : ℤ))) =
      ∑ j ∈ Finset.range r, (k + 2 * (j : ℤ)) by
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => k + 2 * (j : ℤ)) r]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Finset.sum_range_id_mul_two r)
  simp only [Nat.cast_mul, Nat.cast_sum] at h
  have hmul : (∑ i ∈ Finset.range r, 2 * (i : ℤ)) =
      (∑ i ∈ Finset.range r, (i : ℤ)) * 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hmul]
  cases r with
  | zero => simp [totalWeight]
  | succ r =>
      norm_num [totalWeight] at h ⊢
      linear_combination h

/-- The actual modular Wronskian transforms with its total weight and determinant multiplier. -/
theorem wronskian_slash {r : ℕ} (k : ℤ)
    (ρ : SL(2, ℤ) →* GL (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i))
    (hρ : ∀ γ i, (F i) ∣[k] γ =
      fun τ => ∑ j, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i j * F j τ)
    (γ : SL(2, ℤ)) :
    (wronskian k F) ∣[totalWeight r k] γ =
      fun τ => Matrix.det (ρ γ : Matrix (Fin r) (Fin r) ℂ) * wronskian k F τ := by
  rw [← sum_column_weights r k]
  unfold wronskian serreJetMatrix
  rw [det_slash_columns (fun j : Fin r => k + 2 * (j.val : ℤ))
    (fun i j => serreIter k j.val (F i))]
  funext τ
  have hentry (i j : Fin r) :
      (serreIter k j.val (F i)) ∣[k + 2 * (j.val : ℤ)] γ =
        fun z => ∑ u, (ρ γ : Matrix (Fin r) (Fin r) ℂ) i u *
          serreIter k j.val (F u) z := by
    rw [serreIter_slash (hF i), hρ]
    exact serreIter_sum k j.val
      (fun u => (ρ γ : Matrix (Fin r) (Fin r) ℂ) i u) F hF
  simp_rw [hentry]
  let B : Matrix (Fin r) (Fin r) ℂ := fun i j => serreIter k j.val (F i) τ
  change Matrix.det ((ρ γ : Matrix (Fin r) (Fin r) ℂ) * B) = _
  rw [Matrix.det_mul]

/-- A constant change of the ordered component family multiplies the actual Wronskian by the
determinant of the change-of-basis matrix. -/
theorem wronskian_linear_change {r : ℕ} (k : ℤ)
    (A : Matrix (Fin r) (Fin r) ℂ) (F : Fin r → ℍ → ℂ)
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) (F i)) :
    wronskian k (fun i τ => ∑ j, A i j * F j τ) =
      fun τ => Matrix.det A * wronskian k F τ := by
  funext τ
  unfold wronskian serreJetMatrix
  have hentry (i j : Fin r) :
      serreIter k j.val (fun z => ∑ u, A i u * F u z) τ =
        ∑ u, A i u * serreIter k j.val (F u) τ := by
    exact congrFun (serreIter_sum k j.val (fun u => A i u) F hF) τ
  simp_rw [hentry]
  let B : Matrix (Fin r) (Fin r) ℂ := fun i j => serreIter k j.val (F i) τ
  change Matrix.det (A * B) = Matrix.det A * Matrix.det B
  exact Matrix.det_mul A B

/-- The empty actual family has determinant one and total weight zero. -/
theorem wronskian_zero_rank (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    wronskian k F = 1 := by
  funext τ
  simp [wronskian]

/-- In rank one, the actual changing-weight Wronskian is the sole component itself. -/
@[simp] theorem wronskian_one_rank (k : ℤ) (F : Fin 1 → ℍ → ℂ) :
    wronskian k F = F 0 := by
  funext τ
  rw [wronskian, Matrix.det_fin_one]
  simp [serreJetMatrix]

@[simp] theorem totalWeight_zero (k : ℤ) : totalWeight 0 k = 0 := by
  simp [totalWeight]

@[simp] theorem totalWeight_one (k : ℤ) : totalWeight 1 k = k := by
  simp [totalWeight]

end TauCeti.GlobalWronskianValence
