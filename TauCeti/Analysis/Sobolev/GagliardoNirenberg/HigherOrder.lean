/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convex.Sequence.LogConvex

/-!
# The directional Gagliardo–Nirenberg inequality between `L^∞` and `L²`

Let `u : E → F` be a compactly supported `C^k` map from a finite-dimensional real normed space
with an additive Haar measure `μ` into a real inner product space `F`, and fix a family of
directions `v : ι → E`. If `M` bounds the `L²` norms of all derivatives of order `k` along `v`,
then every derivative of order `j ≤ k` along `v` satisfies

`‖∂^j u‖_{L^{q_j}} ≤ (2k)^{j(k - j)/2} ‖u‖_∞^{1 - j / k} M^{j / k}`,

where `q_j = TauCeti.gagliardoNirenbergExponent k 2 j` (`∞` for `j = 0`, `2` for `j = k > 0`,
and `2k / j` for `0 < j < k`). The constant `(2k)^{j(k - j)/2}` depends only on `k` and `j`,
and is independent of `E`, its dimension, `μ`, `F`, `ι`, `v`, `u` and `M`.

This complements `TauCeti.exists_eLpNorm_iteratedFDeriv_le` in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Basic.lean`, which bounds the full operator norm
of `iteratedFDeriv` for any `1 < p < ∞` with a constant depending on the ambient space and
measure (via maximal functions). Here the target is a real inner product space, `p = 2`, and the
argument applies the existing integration-by-parts estimate `ContDiff.eLpNorm_fderiv_apply_sq_le`
to the largest `L^{q_j}` norm `X j` of the derivatives of order `j` along `v`, yielding
`X j ^ 2 ≤ 2k X (j - 1) X (j + 1)`, and then concludes by the real-power log-convex sequence
bound `TauCeti.le_mul_rpow_mul_rpow_of_sq_le_mul`.

## Main statements

* `ContDiff.lpNorm_iteratedFDeriv_apply_le`: the directional interpolation inequality in
  `lpNorm`.
* `ContDiff.eLpNorm_iteratedFDeriv_apply_le`: the extended-real (`eLpNorm`) form.

## Provenance

Adapted from `maxDerivativeLpNorm_sq_le` and `exists_constant_lpNorm_iteratedPartialDeriv_le` of
PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Spaces/Sobolev/Inequalities/GagliardoNirenberg/Smooth.lean`, Apache-2.0. Here the
derivatives are Mathlib's `iteratedFDeriv` along an arbitrary family of directions, the target
is any real inner product space, the one-step and log-convex sequence estimates are reused from
`Basic.lean` and `LogConvex.lean`, and the bound has the explicit multiplicative constant
`(2k)^{j(k - j)/2}`.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3)
  13 (1959), Lecture II.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Ch. 2, §2.1.
-/

public section

open MeasureTheory Measure TauCeti
open scoped ENNReal

section HigherOrder

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace E]

/-- The largest `L^{2k/j}` norm of a derivative of order `j` along the directions `v`. -/
private noncomputable def maxNorm [Fintype ι] [Nonempty ι] (μ : Measure E) (v : ι → E) (k j : ℕ)
    (u : E → F) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : Fin j → ι ↦
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
      (gagliardoNirenbergExponent k 2 j) μ

private theorem le_maxNorm [Fintype ι] [Nonempty ι] {μ : Measure E} {u : E → F} {k j : ℕ}
    (v : ι → E) (w : Fin j → ι) :
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
        (gagliardoNirenbergExponent k 2 j) μ ≤ maxNorm μ v k j u :=
  Finset.le_sup' (fun w : Fin j → ι ↦
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
      (gagliardoNirenbergExponent k 2 j) μ)
    (Finset.mem_univ w)

private theorem maxNorm_nonneg [Fintype ι] [Nonempty ι] {μ : Measure E} {u : E → F} {k j : ℕ}
    (v : ι → E) : 0 ≤ maxNorm μ v k j u :=
  lpNorm_nonneg.trans (le_maxNorm (μ := μ) (k := k) (u := u) v (Classical.arbitrary _))

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem maxNorm_sq_le [Fintype ι] [Nonempty ι] {u : E → F} {k j : ℕ}
    (v : ι → E) (hu : ContDiff ℝ k u) (huc : HasCompactSupport u) (hjk : j + 1 < k) :
    maxNorm μ v k (j + 1) u ^ 2 ≤
      2 * k * maxNorm μ v k j u * maxNorm μ v k (j + 2) u := by
  have hk : 0 < k := by omega
  have hkp : 0 < (k : ℝ) * 2 := by positivity
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun w : Fin (j + 1) → ι ↦
    lpNorm (fun x ↦ iteratedFDeriv ℝ (j + 1) u x fun l ↦ v (w l))
      (gagliardoNirenbergExponent k 2 (j + 1)) μ
  let m : Fin j → E := fun l ↦ v (Fin.tail w l)
  let e : E := v (w 0)
  let U : E → F := fun x ↦ iteratedFDeriv ℝ j u x m
  have hU : ContDiff ℝ 2 U :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E) F m).contDiff.comp
      (hu.iteratedFDeriv_right (by exact_mod_cast (show 2 + j ≤ k by omega)))
  have hUc : HasCompactSupport U := huc.iteratedFDeriv_apply m
  have hcons {n : ℕ} (i : ι) (w' : Fin n → ι) :
      (Fin.cons (v i) (fun l ↦ v (w' l)) : Fin (n + 1) → E) =
        fun l ↦ v ((Fin.cons i w' : Fin (n + 1) → ι) l) :=
    (Fin.comp_cons v i w').symm
  have hd1 : (fun x ↦ fderiv ℝ U x e) = fun x ↦ iteratedFDeriv ℝ (j + 1) u x fun l ↦ v (w l) := by
    funext x
    rw [fderiv_iteratedFDeriv_apply
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast by omega) x) m e,
      hcons, Fin.cons_self_tail]
  have hd2 : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y e) x e) =
      fun x ↦ iteratedFDeriv ℝ (j + 2) u x
        fun l ↦ v ((Fin.cons (w 0) w : Fin (j + 2) → ι) l) := by
    funext x
    rw [hd1, fderiv_iteratedFDeriv_apply
      (hu.differentiable_iteratedFDeriv (by exact_mod_cast hjk) x) _ e, hcons]
  have hq : 2 ≤ (k : ℝ) * 2 / (j + 1 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [show ((j : ℝ) + 1 + 1) ≤ k by exact_mod_cast hjk]
  have := holderTriple_gagliardoNirenbergExponent hkp j
  have hest := hU.eLpNorm_fderiv_apply_sq_le (μ := μ)
    (a := gagliardoNirenbergExponent k 2 j) (b := gagliardoNirenbergExponent k 2 (j + 2)) hUc e hq
  rw [hd2, hd1, ← gagliardoNirenbergExponent_of_pos hkp (Nat.succ_pos j)] at hest
  have hfin {n : ℕ} (hn : n ≤ k) (m' : Fin n → E) :
      eLpNorm (fun x ↦ iteratedFDeriv ℝ n u x m') (gagliardoNirenbergExponent k 2 n) μ ≠ ∞ :=
    ((hu.continuous_iteratedFDeriv_apply (by exact_mod_cast hn) m').memLp_of_hasCompactSupport
      (huc.iteratedFDeriv_apply m')).eLpNorm_ne_top
  have hfin0 : eLpNorm U (gagliardoNirenbergExponent k 2 j) μ ≠ ∞ := hfin (by omega) m
  have hfin2 := hfin (by omega) (fun l ↦ v ((Fin.cons (w 0) w : Fin (j + 2) → ι) l))
  have hreal := ENNReal.toReal_mono (by finiteness) hest
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_eLpNorm,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (k : ℝ) * 2 / (j + 1 : ℕ) - 1)] at hreal
  have hcoeff : (k : ℝ) * 2 / (j + 1 : ℕ) - 1 ≤ 2 * k := by
    linarith [div_le_self (by positivity : 0 ≤ (k : ℝ) * 2) (by simp : (1 : ℝ) ≤ (j + 1 : ℕ))]
  rw [maxNorm, hw]
  exact hreal.trans (mul_le_mul (mul_le_mul hcoeff (le_maxNorm (μ := μ) v _) lpNorm_nonneg
    (by positivity)) (le_maxNorm (μ := μ) (j := j + 2) v _) lpNorm_nonneg
    (mul_nonneg (by positivity) (maxNorm_nonneg v)))

private theorem lpNorm_iteratedFDeriv_apply_le_of_finite [Finite ι] {u : E → F} {k j : ℕ}
    (v : ι → E) (hu : ContDiff ℝ k u) (huc : HasCompactSupport u) {M : ℝ}
    (hM : ∀ w : Fin k → ι, lpNorm (fun x ↦ iteratedFDeriv ℝ k u x fun l ↦ v (w l)) 2 μ ≤ M)
    (hj : j ≤ k) (w : Fin j → ι) :
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
        (gagliardoNirenbergExponent k 2 j) μ ≤
      (2 * k : ℝ) ^ (((j * (k - j) : ℕ) : ℝ) / 2) *
        lpNorm u ∞ μ ^ (1 - (j : ℝ) / k) * M ^ ((j : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [iteratedFDeriv_zero_apply]
  have : Nonempty ι := ⟨w ⟨0, hj0⟩⟩
  have := Fintype.ofFinite ι
  have hk : 0 < k := hj0.trans_le hj
  have hX := le_mul_rpow_mul_rpow_of_sq_le_mul (a := fun i ↦ maxNorm μ v k i u) (c := 2 * k)
    (by positivity) (maxNorm_nonneg v) (maxNorm_nonneg v)
    (fun i hi hik ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simpa using maxNorm_sq_le (μ := μ) v hu huc hik) hj
  have h0 : maxNorm μ v k 0 u ≤ lpNorm u ∞ μ :=
    Finset.sup'_le _ _ fun w _ ↦ by simp [iteratedFDeriv_zero_apply]
  have hMk : maxNorm μ v k k u ≤ M := Finset.sup'_le _ _ fun w _ ↦ by
    simpa [gagliardoNirenbergExponent_of_pos (by positivity : 0 < (k : ℝ) * 2) hk,
      show (k : ℝ) * 2 / k = 2 by field_simp] using hM w
  have hθ : (0 : ℝ) ≤ (j : ℝ) / k := by positivity
  have hθ1 : (0 : ℝ) ≤ 1 - (j : ℝ) / k :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity))
  calc _ ≤ maxNorm μ v k j u := le_maxNorm v w
    _ ≤ _ := hX
    _ ≤ _ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (maxNorm_nonneg v) h0 hθ1)
        (by positivity)) (Real.rpow_le_rpow (maxNorm_nonneg v) hMk hθ)
        (Real.rpow_nonneg (maxNorm_nonneg v) _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg lpNorm_nonneg _))

/-- **The directional Gagliardo–Nirenberg inequality between `L^∞` and `L²`.** Let `u : E → F`
be a compactly supported `C^k` map into a real inner product space `F`, let `v : ι → E` be a
family of directions, and let `M` bound the `L²` norms of all derivatives
`∂_{v w₁} ⋯ ∂_{v w_k} u` of order `k`. Then every derivative of order `j ≤ k` along `v`
satisfies

`‖∂_{v w₁} ⋯ ∂_{v w_j} u‖_{q_j} ≤ (2k)^{j(k - j)/2} ‖u‖_∞^{1 - j / k} M^{j / k}`,

where `q_j = TauCeti.gagliardoNirenbergExponent k 2 j` (`∞` for `j = 0`, `2` for `j = k > 0`,
and `2k / j` for `0 < j < k`). The constant `(2k)^{j(k - j)/2}` depends only on `k` and `j`,
not on `E`, its dimension, `μ`, `F`, `ι`, `v`, `u` or `M`. -/
theorem _root_.ContDiff.lpNorm_iteratedFDeriv_apply_le {u : E → F} {k j : ℕ}
    (hu : ContDiff ℝ k u) (huc : HasCompactSupport u) (v : ι → E) {M : ℝ}
    (hM : ∀ w : Fin k → ι, lpNorm (fun x ↦ iteratedFDeriv ℝ k u x fun l ↦ v (w l)) 2 μ ≤ M)
    (hj : j ≤ k) (w : Fin j → ι) :
    lpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
        (gagliardoNirenbergExponent k 2 j) μ ≤
      (2 * k : ℝ) ^ (((j * (k - j) : ℕ) : ℝ) / 2) *
        lpNorm u ∞ μ ^ (1 - (j : ℝ) / k) * M ^ ((j : ℝ) / k) := by
  have : Finite (Set.range w) := Set.finite_range w
  simpa using lpNorm_iteratedFDeriv_apply_le_of_finite (μ := μ)
    (fun i : Set.range w ↦ v i) hu huc (fun w' ↦ hM fun l ↦ w' l) hj fun l ↦ ⟨w l, l, rfl⟩

/-- The extended-real (`eLpNorm`) form of `ContDiff.lpNorm_iteratedFDeriv_apply_le`. -/
theorem _root_.ContDiff.eLpNorm_iteratedFDeriv_apply_le {u : E → F} {k j : ℕ}
    (hu : ContDiff ℝ k u) (huc : HasCompactSupport u) (v : ι → E) {M : ℝ≥0∞}
    (hM : ∀ w : Fin k → ι, eLpNorm (fun x ↦ iteratedFDeriv ℝ k u x fun l ↦ v (w l)) 2 μ ≤ M)
    (hj : j ≤ k) (w : Fin j → ι) :
    eLpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
        (gagliardoNirenbergExponent k 2 j) μ ≤
      ENNReal.ofReal ((2 * k : ℝ) ^ (((j * (k - j) : ℕ) : ℝ) / 2)) *
        eLpNorm u ∞ μ ^ (1 - (j : ℝ) / k) * M ^ ((j : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [iteratedFDeriv_zero_apply]
  have hk : 0 < k := hj0.trans_le hj
  rcases hj.eq_or_lt with rfl | _
  · have hkj : (j : ℝ) ≠ 0 := by positivity
    simpa [gagliardoNirenbergExponent_of_pos (by positivity : 0 < (j : ℝ) * 2) hj0,
      show (j : ℝ) * 2 / j = 2 by field_simp, div_self hkj] using hM w
  rcases eq_or_ne M ∞ with rfl | hMtop
  · rcases eq_or_ne (eLpNorm u ∞ μ) 0 with h0 | h0
    · have hu0 : u = 0 :=
        (Continuous.ae_eq_iff_eq μ hu.continuous continuous_zero).1
          ((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 h0)
      simp [hu0]
    · have hθ : 0 < (j : ℝ) / k := by positivity
      have hC : ENNReal.ofReal ((2 * k : ℝ) ^ (((j * (k - j) : ℕ) : ℝ) / 2)) ≠ 0 :=
        ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _) |>.ne'
      rw [ENNReal.top_rpow_of_pos hθ, ENNReal.mul_top (mul_ne_zero hC
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0)
          (hu.continuous.memLp_of_hasCompactSupport huc).eLpNorm_ne_top).ne')]
      exact le_top
  have hfin_lhs : eLpNorm (fun x ↦ iteratedFDeriv ℝ j u x fun l ↦ v (w l))
      (gagliardoNirenbergExponent k 2 j) μ ≠ ∞ :=
    ((hu.continuous_iteratedFDeriv_apply (by exact_mod_cast hj) _).memLp_of_hasCompactSupport
      (huc.iteratedFDeriv_apply _)).eLpNorm_ne_top
  have hfin_top : eLpNorm u ∞ μ ≠ ∞ :=
    (hu.continuous.memLp_of_hasCompactSupport huc).eLpNorm_ne_top
  have hθ : (0 : ℝ) ≤ (j : ℝ) / k := by positivity
  have hθ1 : (0 : ℝ) ≤ 1 - (j : ℝ) / k :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity))
  have hreal := hu.lpNorm_iteratedFDeriv_apply_le (μ := μ) huc v (M := M.toReal)
    (fun w' ↦ by
      rw [← toReal_eLpNorm]
      exact ENNReal.toReal_mono hMtop (hM w')) hj w
  have := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg lpNorm_nonneg _)),
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg hθ1,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ,
    ← toReal_eLpNorm, ← toReal_eLpNorm,
    ENNReal.ofReal_toReal hfin_lhs, ENNReal.ofReal_toReal hfin_top,
    ENNReal.ofReal_toReal hMtop] at this
  exact this

end HigherOrder
