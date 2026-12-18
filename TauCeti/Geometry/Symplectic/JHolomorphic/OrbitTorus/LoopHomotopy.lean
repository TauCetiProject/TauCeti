/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Loops realizing a homotopy of symplectic paths

Let `γ` be a closed orbit of the suspension flow of a surface diffeomorphism. In a unitary
trivialization of the normal bundle of its orbit torus, the normal operator of the torus is
governed by a loop `S` of symmetric real-linear maps of `ℂ`, of period `d`, through the linear
equation `w' = i S(t) w` (`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.TwistSign`). Its
propagator `Ψ(t)`, the left Dyson series of `t ↦ i S(t)`, is a path of determinant-one maps from
`1`, and the twisted determinant signs of the torus are read off the return map `Ψ(d)`. The
Conley–Zehnder classification joins two nondegenerate paths of the same index by a continuous
homotopy `F(s, t)` of paths from `1` whose endpoints stay nondegenerate
(`TauCeti.GLSymplectic.exists_homotopy_of_conleyZehnderIndex_eq`). To propagate the twisted signs
along such a homotopy, it has to be realized by loops: a continuous family of smooth periodic
symmetric loops whose return maps are the endpoints `F(s, 1)`.

This file constructs that family
(`TauCeti.exists_continuous_loops_dysonSeriesLeft_eq_of_continuous`). Let `X` be a compact
pseudometric space and `F : X × [0, 1] → (ℂ →L[ℝ] ℂ)` continuous, with `det F(s, t) = 1` and
`F(s, 0) = 1`. For every period `d > 0` and every `ε > 0` there is a loop `S s` for each `s ∈ X`,
jointly continuous in `(s, t)`, smooth and `d`-periodic in `t`, with symmetric values, such that
the propagator `Ψ_s` of `w' = i S_s(t) w` has return map exactly `Ψ_s(d) = F(s, 1)` and stays
within `ε` of the reparametrized path, `‖Ψ_s(t) - F(s, t / d)‖ < ε` for `0 ≤ t ≤ d`.

The construction, for a fine mesh `t_r = r d / N` of `[0, d]`:

* **Smoothing.** Interpolate between the mesh values `F(s, r / N)` by a smooth step that is
  constant near the ends of each mesh interval. The result `Γ_s(t)` is smooth in `t`, jointly
  continuous with its `t`-derivative, equal to `1` for `t ≤ 0` and to `F(s, 1)` for `t ≥ d`, and
  constant near every mesh point. On the mesh interval `[t_r, t_(r + 1)]` it lies on the segment
  from `F(s, r / N)` to `F(s, (r + 1) / N)`, so it stays close to the compact set of values of `F`
  by uniform continuity.
* **Normalization.** Near the values of `F` the determinant is positive, and
  `G_s = (det Γ_s)^(-1/2) Γ_s` has determinant one and stays close to `Γ_s`. By Jacobi's formula
  (`ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one`) it solves `G' = Y G` for the trace-free
  part `Y = Γ' Γ⁻¹ - (1 / 2) tr(Γ⁻¹ Γ') 1` of the logarithmic derivative, so `G_s` is the left
  Dyson series of `Y_s` (`TauCeti.eq_dysonSeriesLeft_mul`).
* **Periodization.** `Y_s` vanishes near `t ≤ 0` and `t ≥ d`, so its periodization by `round`
  (`TauCeti.contDiff_comp_sub_round`) is a smooth `d`-periodic loop agreeing with `Y_s` on
  `[0, d]`. The loop `S_s = -i Y_s` has `i S_s = Y_s`, and it is symmetric for the real inner
  product of `ℂ` because `Y_s` is trace-free: a real-linear map `S` of `ℂ` is symmetric exactly
  when `i S` has trace zero (`TauCeti.isSymmetric_iff_trace_I_smul_comp_eq_zero`).

The family does not start at a prescribed loop: its members at the ends of `X` are smoothings of
the paths `F(s, ·)`. Joining an actual orbit-torus loop to the smoothing of its own propagator,
through loops with the same return map, is a separate step.

## Main results

* `TauCeti.isSymmetric_iff_trace_I_smul_comp_eq_zero`: `S` is symmetric exactly when `i S` is
  trace-free.
* `TauCeti.exists_continuous_loops_dysonSeriesLeft_eq_of_continuous`: a continuous homotopy of
  determinant-one paths from `1` is realized by a continuous family of smooth periodic symmetric
  loops, with the endpoints of the paths as return maps and propagators uniformly close to the
  paths.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Complex Filter Function Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

/-! ### The smooth step -/

/-- A smooth step from `0` to `1`, constant `0` on `y ≤ 1 / 3` and constant `1` on `y ≥ 2 / 3`. -/
private def loopStep (y : ℝ) : ℝ :=
  Real.smoothTransition (3 * y - 1)

private theorem contDiff_loopStep : ContDiff ℝ ∞ loopStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem loopStep_of_le {y : ℝ} (hy : y ≤ 1 / 3) : loopStep y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem loopStep_of_ge {y : ℝ} (hy : 2 / 3 ≤ y) : loopStep y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem loopStep_nonneg (y : ℝ) : 0 ≤ loopStep y :=
  Real.smoothTransition.nonneg _

private theorem loopStep_le_one (y : ℝ) : loopStep y ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem deriv_loopStep_of_lt {y : ℝ} (hy : y < 1 / 3) : deriv loopStep y = 0 := by
  have h : loopStep =ᶠ[𝓝 y] fun _ ↦ 0 :=
    (eventually_lt_nhds hy).mono fun z hz ↦ loopStep_of_le hz.le
  rw [h.deriv_eq, deriv_const]

private theorem deriv_loopStep_of_gt {y : ℝ} (hy : 2 / 3 < y) : deriv loopStep y = 0 := by
  have h : loopStep =ᶠ[𝓝 y] fun _ ↦ 1 :=
    (eventually_gt_nhds hy).mono fun z hz ↦ loopStep_of_ge hz.le
  rw [h.deriv_eq, deriv_const]

private theorem contDiff_deriv_loopStep : ContDiff ℝ ∞ (deriv loopStep) :=
  contDiff_loopStep.iterate_deriv 1

/-! ### The smoothed mesh path -/

section Mesh

variable {X : Type*} (F : X × unitInterval → ℂ →L[ℝ] ℂ) (N : ℕ) (d : ℝ)

/-- The mesh point `r / N` of the unit interval, clamped to `[0, 1]`. -/
private def meshPoint (r : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one (r / N)

/-- The increment of `F` over the `r`-th mesh interval. -/
private def meshIncr (s : X) (r : ℕ) : ℂ →L[ℝ] ℂ :=
  F (s, meshPoint N (r + 1)) - F (s, meshPoint N r)

/-- The smoothed interpolation of `F (s, ·)` through its values at the mesh points, in the time
`t ∈ [0, d]`: on the `r`-th mesh interval it moves from `F (s, r / N)` to `F (s, (r + 1) / N)`
along a smooth step. -/
private def meshPath (s : X) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  F (s, 0) + ∑ r ∈ Finset.range N, loopStep (N * t / d - r) • meshIncr F N s r

/-- The time derivative of `meshPath`. -/
private def meshPathDeriv (s : X) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  ∑ r ∈ Finset.range N, (deriv loopStep (N * t / d - r) * (N / d)) • meshIncr F N s r

private theorem meshPoint_zero : meshPoint N 0 = 0 := by
  simp [meshPoint]

private theorem meshPoint_self (hN : 0 < N) : meshPoint N N = 1 := by
  have : (N : ℝ) / N = 1 := div_self (by exact_mod_cast hN.ne')
  simp [meshPoint, this]

private theorem hasDerivAt_meshPath (s : X) (t : ℝ) :
    HasDerivAt (meshPath F N d s) (meshPathDeriv F N d s t) t := by
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun r _ ↦ ?_)
  have ha : HasDerivAt (fun t : ℝ ↦ N * t / d - r) (N / d) t := by
    simpa using (((hasDerivAt_id t).const_mul (N : ℝ)).div_const d).sub_const (r : ℝ)
  have hs : HasDerivAt (fun t : ℝ ↦ loopStep (N * t / d - r))
      (deriv loopStep (N * t / d - r) * (N / d)) t :=
    (contDiff_loopStep.differentiable (by simp)).differentiableAt.hasDerivAt.comp t ha
  exact hs.smul_const (meshIncr F N s r)

private theorem sum_range_meshIncr (s : X) (j : ℕ) :
    ∑ r ∈ Finset.range j, meshIncr F N s r = F (s, meshPoint N j) - F (s, 0) := by
  simp only [meshIncr]
  rw [Finset.sum_range_sub (fun r ↦ F (s, meshPoint N r)), meshPoint_zero]

/-- On the `j`-th mesh interval, `meshPath` moves along the segment from `F (s, j / N)` to
`F (s, (j + 1) / N)`. -/
private theorem meshPath_eq_of_mem {s : X} {t : ℝ} {j : ℕ} (hj : j < N)
    (hx : N * t / d ∈ Icc (j : ℝ) (j + 1)) :
    meshPath F N d s t = F (s, meshPoint N j) + loopStep (N * t / d - j) • meshIncr F N s j := by
  have hterm : ∀ r ∈ Finset.range N, loopStep (N * t / d - r) • meshIncr F N s r =
      (if r < j then meshIncr F N s r else 0) +
        if j = r then loopStep (N * t / d - j) • meshIncr F N s j else 0 := by
    intro r _
    rcases lt_trichotomy r j with h | rfl | h
    · have hr : (r : ℝ) + 1 ≤ j := by exact_mod_cast h
      simp [h, h.ne', loopStep_of_ge (show (2 : ℝ) / 3 ≤ N * t / d - r by linarith [hx.1])]
    · simp
    · have hr : (j : ℝ) + 1 ≤ r := by exact_mod_cast h
      simp only [h.ne, not_lt.2 h.le, ite_false, add_zero,
        loopStep_of_le (show N * t / d - r ≤ 1 / 3 by linarith [hx.2])]
      exact zero_smul ℝ (meshIncr F N s r)
  rw [meshPath, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq,
    ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_range.2 hj) h, ← Finset.sum_filter,
    show (Finset.range N).filter (· < j) = Finset.range j by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    sum_range_meshIncr]
  abel

/-- Before the first mesh interval, `meshPath` is `F (s, 0)`. -/
private theorem meshPath_of_le {s : X} {t : ℝ} (hx : N * t / d ≤ 1 / 3) :
    meshPath F N d s t = F (s, 0) := by
  rw [meshPath, Finset.sum_eq_zero fun r _ ↦ ?_, add_zero]
  rw [loopStep_of_le (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])]
  exact zero_smul ℝ (meshIncr F N s r)

/-- After the last mesh interval, `meshPath` is `F (s, 1)`. -/
private theorem meshPath_of_ge (hN : 0 < N) {s : X} {t : ℝ} (hx : N - 1 / 3 ≤ N * t / d) :
    meshPath F N d s t = F (s, 1) := by
  rw [meshPath, Finset.sum_congr rfl fun r hr ↦ ?_, sum_range_meshIncr, meshPoint_self N hN]
  · abel
  have hr : (r : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hr
  rw [loopStep_of_ge (by linarith)]
  exact one_smul ℝ (meshIncr F N s r)

private theorem meshPathDeriv_of_le {s : X} {t : ℝ} (hx : N * t / d ≤ 1 / 4) :
    meshPathDeriv F N d s t = 0 := by
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [deriv_loopStep_of_lt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]), zero_mul]
  exact zero_smul ℝ (meshIncr F N s r)

private theorem meshPathDeriv_of_ge {s : X} {t : ℝ} (hx : N - 1 / 4 ≤ N * t / d) :
    meshPathDeriv F N d s t = 0 := by
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr : (r : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hr
  rw [deriv_loopStep_of_gt (by linarith), zero_mul]
  exact zero_smul ℝ (meshIncr F N s r)

/-- The time derivative of `meshPath` vanishes within `d / (4 N)` of the ends of `[0, d]` and
beyond them. -/
private theorem meshPathDeriv_eq_zero (hN : 0 < N) (hd : 0 < d) {s : X} {t : ℝ}
    (ht : t ≤ d / (4 * N) ∨ d - d / (4 * N) ≤ t) : meshPathDeriv F N d s t = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases ht with ht | ht
  · refine meshPathDeriv_of_le F N d ?_
    rw [div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left ht hN'.le, show (N : ℝ) * (d / (4 * N)) = d / 4 by
      field_simp]
  · refine meshPathDeriv_of_ge F N d ?_
    rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left ht hN'.le, show (N : ℝ) * (d / (4 * N)) = d / 4 by
      field_simp]

private theorem contDiff_meshPath (s : X) : ContDiff ℝ ∞ (meshPath F N d s) :=
  contDiff_const.add <| ContDiff.sum fun _ _ ↦
    (contDiff_loopStep.comp (((contDiff_const.mul contDiff_id).div_const d).sub
      contDiff_const)).smul contDiff_const

private theorem contDiff_meshPathDeriv (s : X) : ContDiff ℝ ∞ (meshPathDeriv F N d s) :=
  ContDiff.sum fun _ _ ↦ ((contDiff_deriv_loopStep.comp (((contDiff_const.mul contDiff_id).div_const
    d).sub contDiff_const)).mul contDiff_const).smul contDiff_const

/-- `meshPath` stays within one mesh increment of a mesh value of `F`, at a mesh point within
`1 / N` of the reparametrized time `t / d` when `0 ≤ t ≤ d`. -/
private theorem exists_norm_meshPath_sub_le (hN : 0 < N) (hd : 0 < d) (s : X) (t : ℝ) :
    ∃ j < N, ‖meshPath F N d s t - F (s, meshPoint N j)‖ ≤ ‖meshIncr F N s j‖ ∧
      (t ∈ Icc 0 d → |t / d - j / N| ≤ 1 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have htd : t / d = N * t / d / N := by field_simp
  rcases le_or_gt (N * t / d) 0 with hx | hx
  · refine ⟨0, hN, ?_, fun ht ↦ ?_⟩
    · rw [meshPath_of_le F N d (by linarith), meshPoint_zero, sub_self, norm_zero]
      exact norm_nonneg _
    · have h₁ : t / d ≤ 0 := by
        rw [htd]
        exact div_nonpos_of_nonpos_of_nonneg hx hN'.le
      have : t / d = 0 := le_antisymm h₁ (div_nonneg ht.1 hd.le)
      simp [this]
  rcases le_or_gt (N : ℝ) (N * t / d) with hx' | hx'
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero hN.ne'
    refine ⟨n, Nat.lt_succ_self n, ?_, fun ht ↦ ?_⟩
    · rw [meshPath_of_ge F _ d hN (by linarith), meshIncr, ← meshPoint_self _ hN]
    · have h₁ : 1 ≤ t / d := by
        rw [htd, le_div_iff₀ hN']
        linarith
      have : t / d = 1 := le_antisymm ((div_le_one hd).2 ht.2) h₁
      rw [this]
      push_cast
      rw [abs_le]
      constructor <;> field_simp <;> linarith
  · set x := N * t / d
    have hj : ⌊x⌋₊ < N := (Nat.floor_lt hx.le).2 hx'
    have hmem : x ∈ Icc (⌊x⌋₊ : ℝ) (⌊x⌋₊ + 1) := ⟨Nat.floor_le hx.le, (Nat.lt_floor_add_one x).le⟩
    refine ⟨⌊x⌋₊, hj, ?_, fun _ ↦ ?_⟩
    · rw [meshPath_eq_of_mem F N d hj hmem, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (loopStep_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (loopStep_le_one _)
    · rw [htd, ← sub_div, abs_div, abs_of_pos hN', div_le_div_iff_of_pos_right hN', abs_le]
      constructor <;> linarith [hmem.1, hmem.2]

variable [TopologicalSpace X] {F}

private theorem continuous_meshIncr (hF : Continuous F) (r : ℕ) :
    Continuous fun s : X ↦ meshIncr F N s r :=
  (hF.comp (continuous_id.prodMk continuous_const)).sub
    (hF.comp (continuous_id.prodMk continuous_const))

private theorem continuous_meshPath (hF : Continuous F) :
    Continuous fun p : X × ℝ ↦ meshPath F N d p.1 p.2 :=
  (hF.comp (continuous_fst.prodMk continuous_const)).add <| continuous_finsetSum _ fun r _ ↦
    (contDiff_loopStep.continuous.comp (((continuous_const.mul continuous_snd).div_const d).sub
      continuous_const)).smul ((continuous_meshIncr N hF r).comp continuous_fst)

private theorem continuous_meshPathDeriv (hF : Continuous F) :
    Continuous fun p : X × ℝ ↦ meshPathDeriv F N d p.1 p.2 :=
  continuous_finsetSum _ fun r _ ↦
    ((contDiff_deriv_loopStep.continuous.comp (((continuous_const.mul continuous_snd).div_const
      d).sub continuous_const)).mul continuous_const).smul
      ((continuous_meshIncr N hF r).comp continuous_fst)

end Mesh

/-! ### Symmetric loops and trace-free generators -/

/-- **A loop value is symmetric exactly when its generator is trace-free.** A real-linear map `S`
of `ℂ` is symmetric for the real inner product exactly when `i S`, the generator of the linear
equation `w' = i S w`, has trace zero. -/
theorem isSymmetric_iff_trace_I_smul_comp_eq_zero (S : ℂ →L[ℝ] ℂ) :
    (S : ℂ →ₗ[ℝ] ℂ).IsSymmetric ↔
      LinearMap.trace ℝ ℂ ((I • ContinuousLinearMap.id ℝ ℂ) ∘L S : ℂ →L[ℝ] ℂ) = 0 := by
  have htr : LinearMap.trace ℝ ℂ ((I • ContinuousLinearMap.id ℝ ℂ) ∘L S : ℂ →L[ℝ] ℂ) =
      (S I).re - (S 1).im := by
    rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.toLinearMap_smul, coe_basisOneI, Matrix.cons_val_zero,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, coe_basisOneI_repr, mul_re,
      I_re, zero_mul, I_im, one_mul, zero_sub, mul_im, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hS (z : ℂ) : S z = z.re • S 1 + z.im • S I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  rw [htr, sub_eq_zero]
  constructor
  · intro h
    simpa [Complex.inner] using (h 1 I).symm
  · intro h v w
    simp only [ContinuousLinearMap.coe_coe]
    rw [hS v, hS w]
    simp only [Complex.inner, Complex.real_smul, mul_re, mul_im, add_re, add_im, ofReal_re,
      ofReal_im, conj_re, conj_im]
    linear_combination (v.im * w.re - v.re * w.im) * h

/-! ### Normalization to determinant one and the trace-free logarithmic derivative -/

section Normalize

/-- The rescaling `(det A)^(-1/2) A` of `A`, of determinant one when `det A > 0`. -/
private def normalizeDet (A : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (√A.det)⁻¹ • A

private theorem normalizeDet_of_det_eq_one {A : ℂ →L[ℝ] ℂ} (h : A.det = 1) :
    normalizeDet A = A := by
  rw [normalizeDet, h, Real.sqrt_one, inv_one]
  exact one_smul ℝ A

private theorem continuousOn_normalizeDet : ContinuousOn normalizeDet {A | 0 < A.det} :=
  ((ContinuousLinearMap.continuous_det.continuousOn.sqrt).inv₀ fun _ hA ↦
    (Real.sqrt_pos.2 hA).ne').smul continuousOn_id

/-- The trace-free part `A' A⁻¹ - (1 / 2) tr (A⁻¹ A') 1` of the logarithmic derivative `A' A⁻¹`. -/
private def traceFreeLogDeriv (A A' : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  A' ∘L A.inverse - ((1 / 2 : ℝ) * traceCLM ℝ ℂ (A.inverse ∘L A')) • 1

private theorem trace_traceFreeLogDeriv (A A' : ℂ →L[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ (traceFreeLogDeriv A A' : ℂ →L[ℝ] ℂ) = 0 := by
  have h₁ : traceCLM ℝ ℂ (A' ∘L A.inverse) = traceCLM ℝ ℂ (A.inverse ∘L A') := by
    simp only [traceCLM_apply, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.trace_comp_comm' _ _
  have h₂ : traceCLM ℝ ℂ (1 : ℂ →L[ℝ] ℂ) = 2 := by
    rw [traceCLM_apply, ContinuousLinearMap.toLinearMap_one, LinearMap.trace_one,
      Complex.finrank_real_complex, Nat.cast_ofNat]
  rw [← traceCLM_apply, traceFreeLogDeriv, map_sub, map_smul, h₁, h₂, smul_eq_mul]
  ring

private theorem traceFreeLogDeriv_zero (A : ℂ →L[ℝ] ℂ) : traceFreeLogDeriv A 0 = 0 := by
  have h : ((1 / 2 : ℝ) * traceCLM ℝ ℂ (A.inverse ∘L 0)) • (1 : ℂ →L[ℝ] ℂ) = 0 := by
    rw [ContinuousLinearMap.comp_zero, map_zero, mul_zero]
    exact zero_smul ℝ (1 : ℂ →L[ℝ] ℂ)
  rw [traceFreeLogDeriv, h, ContinuousLinearMap.zero_comp, sub_zero]

/-- **Normalizing a path to determinant one.** Along a path `Γ` of positive determinant, the
normalized path `(det Γ)^(-1/2) Γ` solves the linear equation `G' = X G` for the trace-free part
`X` of the logarithmic derivative of `Γ`, by Jacobi's formula. -/
private theorem hasDerivAt_normalizeDet {Γ : ℝ → ℂ →L[ℝ] ℂ} {Γ' : ℂ →L[ℝ] ℂ} {t : ℝ}
    (hΓ : HasDerivAt Γ Γ' t) (hpos : 0 < (Γ t).det) :
    HasDerivAt (fun t ↦ normalizeDet (Γ t))
      (traceFreeLogDeriv (Γ t) Γ' * normalizeDet (Γ t)) t := by
  have hinv := ContinuousLinearMap.isInvertible_iff_det_ne_zero.2 hpos.ne'
  have hAB : Γ t ∘L (Γ t).inverse = 1 := hinv.self_comp_inverse
  have hD : HasDerivAt (fun t ↦ (Γ t).det) ((Γ t).det * traceCLM ℝ ℂ ((Γ t).inverse ∘L Γ')) t := by
    refine ((ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one hAB).comp_hasDerivAt t
      hΓ).congr_deriv ?_
    simp
  have h := ((hD.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul hΓ
  refine h.congr_deriv ?_
  have hs : √(Γ t).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : √(Γ t).det ^ 2 = (Γ t).det := Real.sq_sqrt hpos.le
  rw [traceFreeLogDeriv, normalizeDet, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.smul_comp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, Pi.inv_apply]
  match_scalars
  · ring
  · field_simp
    rw [hsq]
    ring

/-- The normalization of a path `Γ` from `1` of positive determinant is the propagator of the
trace-free part of its logarithmic derivative. -/
private theorem dysonSeriesLeft_traceFreeLogDeriv {Γ Γ' : ℝ → ℂ →L[ℝ] ℂ}
    (hΓ : ∀ t, HasDerivAt Γ (Γ' t) t) (hpos : ∀ t, 0 < (Γ t).det)
    (hc : Continuous fun t ↦ traceFreeLogDeriv (Γ t) (Γ' t)) (h₀ : Γ 0 = 1) (t : ℝ) :
    dysonSeriesLeft (fun t ↦ traceFreeLogDeriv (Γ t) (Γ' t)) t = normalizeDet (Γ t) := by
  rw [eq_dysonSeriesLeft_mul hc (fun u ↦ hasDerivAt_normalizeDet (hΓ u) (hpos u)) t, h₀,
    normalizeDet_of_det_eq_one (by rw [ContinuousLinearMap.one_def, ContinuousLinearMap.det_id]),
    mul_one]

end Normalize

/-! ### Periodization by `round` -/

section Periodize

variable {X W : Type*}

/-- The `d`-periodization `t ↦ Y (t - d round (t / d - 1 / 2))` of `Y`, which agrees with `Y` on
`[0, d)`. -/
private def periodize (d : ℝ) (Y : ℝ → W) (t : ℝ) : W :=
  Y (t - d * round (t / d - 1 / 2))

variable {d c : ℝ} {Y : X → ℝ → W}

private theorem periodic_periodize (hd : 0 < d) (Y : ℝ → W) : Periodic (periodize d Y) d :=
  fun t ↦ by
    have : (t + d) / d - 1 / 2 = t / d - 1 / 2 + 1 := by field_simp; ring
    simp only [periodize]
    rw [this, round_add_one, Int.cast_add, Int.cast_one]
    congr 1
    ring

/-- Near each `t₀`, the periodizations of a family of maps vanishing near the ends of `[0, d]`
are the translates by `d round (t₀ / d - 1 / 2)`, uniformly in the family. -/
private theorem periodize_eventuallyEq [Zero W] (hd : 0 < d) (hc : 0 < c)
    (hY : ∀ s u, u ≤ c ∨ d - c ≤ u → Y s u = 0) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, ∀ s, periodize d (Y s) t = Y s (t - d * round (t₀ / d - 1 / 2)) := by
  set g : ℝ → X → W := fun v s ↦ Y s (d * v + d / 2)
  have hg (v : ℝ) (hv : 1 / 2 - c / d ≤ |v|) : g v = 0 := by
    funext s
    refine hY s _ ?_
    rcases le_abs'.1 hv with hv | hv
    · left
      have := mul_le_mul_of_nonneg_left hv hd.le
      rw [mul_neg, mul_sub, mul_div_cancel₀ _ hd.ne'] at this
      linarith
    · right
      have := mul_le_mul_of_nonneg_left hv hd.le
      rw [mul_sub, mul_div_cancel₀ _ hd.ne'] at this
      linarith
  have hx : Continuous fun t : ℝ ↦ t / d - 1 / 2 := (continuous_id.div_const d).sub continuous_const
  filter_upwards [(hx.tendsto t₀).eventually
    (comp_sub_round_eventuallyEq (by linarith [div_pos hc hd]) hg (t₀ / d - 1 / 2))] with t ht s
  have h := congrFun ht s
  have e (x : ℝ) : d * (t / d - 1 / 2 - x) + d / 2 = t - d * x := by field_simp; ring
  simp only [g, e] at h
  exact h

private theorem continuous_uncurry_periodize [TopologicalSpace X] [Zero W] [TopologicalSpace W]
    (hd : 0 < d) (hc : 0 < c)
    (hY : ∀ s u, u ≤ c ∨ d - c ≤ u → Y s u = 0) (hYc : Continuous (uncurry Y)) :
    Continuous fun p : X × ℝ ↦ periodize d (Y p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have hev := (continuous_snd.tendsto p₀).eventually (periodize_eventuallyEq hd hc hY p₀.2)
  refine ContinuousAt.congr ?_ (hev.mono fun p hp ↦ (hp p.1).symm)
  exact (hYc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousAt

private theorem contDiff_periodize [NormedAddCommGroup W] [NormedSpace ℝ W] {n : WithTop ℕ∞}
    (hd : 0 < d) (hc : 0 < c) (hY : ∀ s u, u ≤ c ∨ d - c ≤ u → Y s u = 0) {s : X}
    (hYs : ContDiff ℝ n (Y s)) :
    ContDiff ℝ n (periodize d (Y s)) :=
  contDiff_iff_contDiffAt.2 fun t₀ ↦ (hYs.comp (contDiff_id.sub contDiff_const)).contDiffAt
    |>.congr_of_eventuallyEq ((periodize_eventuallyEq hd hc hY t₀).mono fun _ ht ↦ ht s)

private theorem periodize_eq_of_mem_Icc (hd : 0 < d) {Y : ℝ → W} (hYd : Y d = Y 0) {t : ℝ}
    (ht : t ∈ Icc 0 d) : periodize d Y t = Y t := by
  rcases eq_or_lt_of_le ht.2 with rfl | htd
  · have : t / t - 1 / 2 = 1 / 2 := by rw [div_self hd.ne']; norm_num
    rw [periodize, this, show round (1 / 2 : ℝ) = 1 by norm_num [round_eq], Int.cast_one,
      mul_one, sub_self, hYd]
  · have hround : round (t / d - 1 / 2) = 0 := by
      rw [round_eq_zero_iff]
      constructor
      · linarith [div_nonneg ht.1 hd.le]
      · linarith [(div_lt_one hd).2 htd]
    rw [periodize, hround, Int.cast_zero, mul_zero, sub_zero]

end Periodize

/-! ### The family of loops -/

section Loops

private theorem I_smul_id_comp_neg (A : ℂ →L[ℝ] ℂ) :
    (I • ContinuousLinearMap.id ℝ ℂ) ∘L (-((I • ContinuousLinearMap.id ℝ ℂ) ∘L A)) = A := by
  ext z
  simp [← mul_assoc]

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Near a compact set of determinant-one maps, the determinant is positive and the
normalization to determinant one moves by less than any prescribed `ε`. -/
private theorem exists_pos_forall_dist_lt {K : Set (ℂ →L[ℝ] ℂ)} (hK : IsCompact K)
    (hdet : ∀ A ∈ K, A.det = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A, ∀ B ∈ K, dist A B < δ → 0 < A.det ∧ ‖normalizeDet A - A‖ < ε := by
  set U : Set (ℂ →L[ℝ] ℂ) := {A | 0 < A.det} ∩ (fun A ↦ ‖normalizeDet A - A‖) ⁻¹' Iio ε
  have hUo : IsOpen U :=
    (continuousOn_normalizeDet.sub continuousOn_id).norm.isOpen_inter_preimage
      (isOpen_lt continuous_const ContinuousLinearMap.continuous_det) isOpen_Iio
  have hKU : K ⊆ U := fun A hA ↦
    ⟨by simp [hdet A hA], by simp [normalizeDet_of_det_eq_one (hdet A hA), hε]⟩
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hUo hKU
  exact ⟨δ, hδ, fun A B hB hAB ↦ hthick (Metric.mem_thickening_iff.2 ⟨B, hB, hAB⟩)⟩

/-- For a fine enough mesh, the smoothed mesh path of `F` has positive determinant, and its
normalization to determinant one stays within `ε` of the reparametrized path `F (s, t / d)` for
`0 ≤ t ≤ d`. -/
private theorem exists_meshPath_approx {F : X × unitInterval → ℂ →L[ℝ] ℂ} (hF : Continuous F)
    (hdet : ∀ z, (F z).det = 1) {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ s t, 0 < (meshPath F M d s t).det ∧ (t ∈ Icc 0 d →
      ‖normalizeDet (meshPath F M d s t) - F (s, projIcc 0 1 zero_le_one (t / d))‖ < ε) := by
  -- Near the compact set of values of `F` the determinant is positive and the normalization
  -- moves by less than `ε / 3`.
  obtain ⟨δ₁, hδ₁, hU⟩ := exists_pos_forall_dist_lt (isCompact_range hF)
    (by rintro _ ⟨z, rfl⟩; exact hdet z) (by positivity : 0 < ε / 3)
  -- A mesh `1 / (N + 1)` fine enough for the uniform continuity of `F` at scale `δ`.
  set δ := min δ₁ (ε / 3)
  obtain ⟨η, hη, hFη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hF) δ (lt_min hδ₁ (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have hdistF {s : X} {a b : unitInterval} (hab : dist a b ≤ 1 / ((N + 1 : ℕ) : ℝ)) :
      ‖F (s, a) - F (s, b)‖ < δ := by
    rw [← dist_eq_norm]
    refine hFη ?_
    rw [Prod.dist_eq, dist_self]
    exact (max_le (by positivity) hab).trans_lt (by simpa using hN)
  have hincr (s : X) (r : ℕ) : ‖meshIncr F (N + 1) s r‖ < δ := by
    rw [meshIncr, ← norm_neg, neg_sub]
    refine hdistF (((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans (le_of_eq ?_))
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, ← sub_div, Nat.cast_succ,
      add_sub_cancel_left, abs_of_pos (by positivity)]
  refine ⟨N + 1, N.succ_pos, fun s t ↦ ?_⟩
  obtain ⟨j, -, hj, hjt⟩ := exists_norm_meshPath_sub_le F (N + 1) d N.succ_pos hd s t
  have hj' : ‖meshPath F (N + 1) d s t - F (s, meshPoint (N + 1) j)‖ < δ :=
    hj.trans_lt (hincr s j)
  have hΓU := hU _ _ (mem_range_self (s, meshPoint (N + 1) j))
    (by rw [dist_eq_norm]; exact hj'.trans_le (min_le_left _ _))
  refine ⟨hΓU.1, fun ht ↦ ?_⟩
  have h₃ : ‖F (s, meshPoint (N + 1) j) - F (s, projIcc 0 1 zero_le_one (t / d))‖ < δ :=
    hdistF (((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans (by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]; exact hjt ht))
  calc ‖normalizeDet (meshPath F (N + 1) d s t) - F (s, projIcc 0 1 zero_le_one (t / d))‖
      = ‖(normalizeDet (meshPath F (N + 1) d s t) - meshPath F (N + 1) d s t) +
          (meshPath F (N + 1) d s t - F (s, meshPoint (N + 1) j)) +
          (F (s, meshPoint (N + 1) j) - F (s, projIcc 0 1 zero_le_one (t / d)))‖ := by
        congr 1; abel
    _ ≤ ‖normalizeDet (meshPath F (N + 1) d s t) - meshPath F (N + 1) d s t‖ +
          ‖meshPath F (N + 1) d s t - F (s, meshPoint (N + 1) j)‖ +
          ‖F (s, meshPoint (N + 1) j) - F (s, projIcc 0 1 zero_le_one (t / d))‖ :=
        norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact hΓU.2
        · exact hj'.trans_le (min_le_right _ _)
        · exact h₃.trans_le (min_le_right _ _)
    _ = ε := by ring

/-- **Realizing a homotopy of determinant-one paths by loops.** Let `X` be a compact pseudometric
space and `F : X × [0, 1] → (ℂ →L[ℝ] ℂ)` continuous, with `det F (s, t) = 1` and `F (s, 0) = 1`.
For every period `d > 0` and every `ε > 0` there is a family of loops `S s : ℝ → (ℂ →L[ℝ] ℂ)`,
jointly continuous in `(s, t)`, smooth and `d`-periodic in `t`, with values symmetric for the real
inner product of `ℂ`, such that the propagator of `w' = i S_s(t) w` has return map `F (s, 1)` at
time `d` and stays within `ε` of `F (s, t / d)` for `0 ≤ t ≤ d`. -/
theorem exists_continuous_loops_dysonSeriesLeft_eq_of_continuous
    {F : X × unitInterval → ℂ →L[ℝ] ℂ} (hF : Continuous F) (hdet : ∀ z, (F z).det = 1)
    (h0 : ∀ s, F (s, 0) = 1) {d : ℝ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : X → ℝ → ℂ →L[ℝ] ℂ, Continuous (uncurry S) ∧ (∀ s, ContDiff ℝ ∞ (S s)) ∧
      (∀ s, Periodic (S s) d) ∧ (∀ s t, (S s t : ℂ →ₗ[ℝ] ℂ).IsSymmetric) ∧
      (∀ s, dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s t) d = F (s, 1)) ∧
      ∀ s, ∀ t ∈ Icc 0 d, ‖dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S s t) t -
        F (s, projIcc 0 1 zero_le_one (t / d))‖ < ε := by
  obtain ⟨M, hM, hMF⟩ := exists_meshPath_approx hF hdet hd hε
  -- The generator `Y s` of the normalized mesh path, the trace-free part of its logarithmic
  -- derivative, vanishes near both ends of `[0, d]`.
  set Y : X → ℝ → ℂ →L[ℝ] ℂ := fun s t ↦
    traceFreeLogDeriv (meshPath F M d s t) (meshPathDeriv F M d s t) with hY
  have hinv (s : X) (t : ℝ) : (meshPath F M d s t).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_det_ne_zero.2 (hMF s t).1.ne'
  have hYc : Continuous (uncurry Y) := by
    have hic : Continuous fun p : X × ℝ ↦ (meshPath F M d p.1 p.2).inverse :=
      (continuous_meshPath M d hF).clm_inverse fun p ↦ hinv p.1 p.2
    exact ((continuous_meshPathDeriv M d hF).clm_comp hic).sub ((continuous_const.mul
      ((traceCLM ℝ ℂ).continuous.comp (hic.clm_comp (continuous_meshPathDeriv M d hF)))).smul
        continuous_const)
  have hYs (s : X) : ContDiff ℝ ∞ (Y s) := by
    have hi : ContDiff ℝ ∞ fun t ↦ (meshPath F M d s t).inverse :=
      (contDiff_meshPath F M d s).clm_inverse (hinv s)
    exact ((contDiff_meshPathDeriv F M d s).clm_comp hi).sub ((contDiff_const.mul
      ((traceCLM ℝ ℂ).contDiff.comp (hi.clm_comp (contDiff_meshPathDeriv F M d s)))).smul
        contDiff_const)
  have hc : 0 < d / (4 * M) := by positivity
  have hY0 (s : X) (u : ℝ) (hu : u ≤ d / (4 * M) ∨ d - d / (4 * M) ≤ u) : Y s u = 0 := by
    simp only [hY, meshPathDeriv_eq_zero F M d hM hd hu, traceFreeLogDeriv_zero]
  -- On `[0, d]` the propagator of the loop `i S_s`, the periodization of `Y s`, is the
  -- normalized mesh path.
  have hprop (s : X) {t : ℝ} (ht : t ∈ Icc 0 d) :
      dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
        (-((I • ContinuousLinearMap.id ℝ ℂ) ∘L periodize d (Y s) t))) t =
        normalizeDet (meshPath F M d s t) := by
    simp only [I_smul_id_comp_neg]
    rw [← dysonSeriesLeft_traceFreeLogDeriv (hasDerivAt_meshPath F M d s) (fun t ↦ (hMF s t).1)
      (hYs s).continuous (by rw [meshPath_of_le F M d (by simp), h0])]
    refine MulOpposite.op_injective ?_
    rw [op_dysonSeriesLeft, op_dysonSeriesLeft]
    refine dysonSeries_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht.1] at hu
    have hYd : Y s d = Y s 0 := by
      rw [hY0 s d (Or.inr (by linarith)), hY0 s 0 (Or.inl hc.le)]
    rw [periodize_eq_of_mem_Icc hd hYd ⟨hu.1, hu.2.trans ht.2⟩]
  refine ⟨fun s t ↦ -((I • ContinuousLinearMap.id ℝ ℂ) ∘L periodize d (Y s) t),
    (continuous_const.clm_comp (continuous_uncurry_periodize hd hc hY0 hYc)).neg,
    fun s ↦ (contDiff_const.clm_comp (contDiff_periodize hd hc hY0 (hYs s))).neg,
    fun s t ↦ by simp only [periodic_periodize hd (Y s) t],
    fun s t ↦ (isSymmetric_iff_trace_I_smul_comp_eq_zero _).2 ?_, fun s ↦ ?_,
    fun s t ht ↦ (hprop s ht).symm ▸ (hMF s t).2 ht⟩
  · rw [I_smul_id_comp_neg]
    exact trace_traceFreeLogDeriv _ _
  · rw [hprop s ⟨hd.le, le_rfl⟩, meshPath_of_ge F M d hM (by
      rw [mul_div_assoc, div_self hd.ne', mul_one]; linarith), normalizeDet_of_det_eq_one (hdet _)]

end Loops

end TauCeti
