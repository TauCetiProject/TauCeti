/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The angle function on a slit annulus

On a convex open set `Ω`, and on a bounded Lipschitz domain, the Hölder spaces `C^{k,α}(Ω)` of
`TauCeti.CkHolderSpaceOn` satisfy the continuous inclusion `C^{k+1,α}(Ω) ⊆ C^{k,α}(Ω)`
(`TauCeti.CkHolderSpaceOn.inclusionSuccL`) and the order-`k` Leibniz estimate
(`ContinuousLinearMap.compCkHolderOn₂`). This file shows that both fail on a general connected
open set: the inclusion already from `C^{1,α}(Ω)` to `C^{0,α}(Ω)`, and the Leibniz estimate
already at order `1`. The reason is that the seminorm of `C^{k,α}(Ω)` is global on `Ω`, while
derivatives only see `Ω` locally.

The example is the angle function `θ = Complex.arg` on the slit annulus
`Ω = slitPlane ∩ {1 < ‖z‖ < 2}`, which is connected
(`TauCeti.isConnected_slitPlane_inter_setOf_lt_norm_lt`). The gradient `v ↦ Im (v / z)` of `θ`
is the restriction of a field on `{1 < ‖z‖}` that is `1`-Lipschitz and bounded by `1`, so `θ`
lies in `C^{1,α}(Ω)` for every `α ≤ 1` (`TauCeti.exists_ckHolderSpaceOn_one_eq_arg`). But `θ`
jumps by `2π` across the slit, so it lies in no `C^{0,α}(Ω)` with `α > 0`
(`TauCeti.not_exists_ckHolderSpaceOn_zero_eq_arg`), and the gradient `2 θ ∇θ` of `θ²` jumps too,
so `θ²` lies in no `C^{1,α}(Ω)` with `α > 0`
(`TauCeti.not_exists_ckHolderSpaceOn_one_eq_arg_sq`), although it is the product of `θ` with
itself.

The one-dimensional analogue of the failure of the inclusion, on the disconnected set
`(-1, 0) ∪ (0, 1)`, is `TauCeti.not_exists_ckHolderSpaceOn_zero_eq_sign` together with
`TauCeti.exists_ckHolderSpaceOn_eq_sign`.
-/

public section

open Complex Set TopologicalSpace Filter Topology
open scoped NNReal Real

namespace TauCeti

/-- The real-linear form `v ↦ Im (v * c)` on `ℂ`. For `c = z⁻¹` it is the derivative of the
argument at `z ∈ slitPlane`. -/
private noncomputable def imMulCLM (c : ℂ) : ℂ →L[ℝ] ℝ :=
  imCLM ∘L (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ

private theorem imMulCLM_apply (c v : ℂ) : imMulCLM c v = (v * c).im := by
  simp [imMulCLM]

private theorem imMulCLM_sub (c d : ℂ) : imMulCLM c - imMulCLM d = imMulCLM (c - d) := by
  ext v
  simp [imMulCLM_apply, mul_sub]

private theorem norm_imMulCLM_le (c : ℂ) : ‖imMulCLM c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v ↦ by
    rw [imMulCLM_apply, Real.norm_eq_abs, mul_comm ‖c‖, ← norm_mul]
    exact abs_im_le_norm _

/-- The derivative of the argument at a point `z` of the slit plane is `v ↦ Im (v / z)`. -/
private theorem hasFDerivAt_arg {z : ℂ} (hz : z ∈ slitPlane) :
    HasFDerivAt arg (imMulCLM z⁻¹) z := by
  simpa [imMulCLM, one_div] using (hasDerivAt_id z).hasFDerivAt_arg hz

/-- The first iterated derivative of the argument at a point of the slit plane. -/
private theorem iteratedFDeriv_one_arg {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedFDeriv ℝ 1 arg z = (continuousMultilinearCurryFin1 ℝ ℂ ℝ).symm (imMulCLM z⁻¹) := by
  ext m
  simp [(hasFDerivAt_arg hz).fderiv]

/-- **The angle function is `C^{1,α}`.** For every `α ≤ 1` and every open set `Ω` of the slit
plane outside the closed unit disc, the argument lies in `C^{1,α}(Ω)`. Its gradient is the
restriction to `Ω` of the field `z ↦ (v ↦ Im (v / z))` on `{1 < ‖z‖}`, which is bounded by `1`
and `1`-Lipschitz, so its global Hölder seminorm on `Ω` is finite even across the slit. -/
theorem exists_ckHolderSpaceOn_one_eq_arg {Ω : Opens ℂ} {α : ℝ≥0} (hα : α ≤ 1)
    (hΩ : (Ω : Set ℂ) ⊆ slitPlane ∩ {z | 1 < ‖z‖}) :
    ∃ f : CkHolderSpaceOn 1 α Ω ℝ, ∀ z : Ω, f z = arg z := by
  have hinv : ∀ z : Ω, ‖(z : ℂ)⁻¹‖ ≤ 1 := fun z ↦ by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hΩ z.property).2.le
  have hD : ∀ z : Ω, iteratedFDeriv ℝ 1 arg z =
      (continuousMultilinearCurryFin1 ℝ ℂ ℝ).symm (imMulCLM (z : ℂ)⁻¹) := fun z ↦
    iteratedFDeriv_one_arg (hΩ z.property).1
  have hcont : ContDiffOn ℝ 1 arg Ω := fun z hz ↦
    (contDiffAt_arg (hΩ hz).1).contDiffWithinAt
  have hbdd : ∀ i ≤ 1, ∃ C, ∀ z : Ω, ‖iteratedFDeriv ℝ i arg z‖ ≤ C := by
    intro i hi
    interval_cases i
    · exact ⟨π, fun z ↦ by simpa using abs_arg_le_pi (z : ℂ)⟩
    · exact ⟨1, fun z ↦ by
        rw [hD, LinearIsometryEquiv.norm_map]
        exact (norm_imMulCLM_le _).trans (hinv z)⟩
  -- The gradient field is `1`-Lipschitz and takes values in the closed unit ball, so it is
  -- `α`-Hölder by interpolation.
  have hdist : ∀ z w : Ω, dist (iteratedFDeriv ℝ 1 arg z) (iteratedFDeriv ℝ 1 arg w) ≤
      ‖(z : ℂ)⁻¹ - (w : ℂ)⁻¹‖ := fun z w ↦ by
    rw [hD, hD, LinearIsometryEquiv.dist_map, dist_eq_norm, imMulCLM_sub]
    exact norm_imMulCLM_le _
  have hlip : HolderOnWith 1 1 (fun z : Ω ↦ iteratedFDeriv ℝ 1 arg z) univ := by
    refine holderOnWith_one.2 (LipschitzWith.of_dist_le_mul fun z w ↦ ?_).lipschitzOnWith
    have hz : (z : ℂ) ≠ 0 := norm_pos_iff.1 (one_pos.trans (hΩ z.property).2)
    have hw : (w : ℂ) ≠ 0 := norm_pos_iff.1 (one_pos.trans (hΩ w.property).2)
    refine (hdist z w).trans ?_
    rw [← dist_eq_norm, dist_inv_inv₀ hz hw, NNReal.coe_one, one_mul, Subtype.dist_eq]
    exact div_le_self dist_nonneg
      (one_le_mul_of_one_le_of_one_le (hΩ z.property).2.le (hΩ w.property).2.le)
  have hbound : HolderOnWith 2 0 (fun z : Ω ↦ iteratedFDeriv ℝ 1 arg z) univ := by
    intro z _ w _
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, ENNReal.coe_ofNat,
      ← ENNReal.ofReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ((hdist z w).trans ((norm_sub_le _ _).trans ?_))
    linarith [hinv z, hinv w]
  have hholder : MemHolder α fun z : Ω ↦ iteratedFDeriv ℝ 1 arg z := by
    have h := hlip.interpolate hbound (add_tsub_cancel_of_le hα)
    rw [one_mul, zero_mul, add_zero, holderOnWith_univ] at h
    exact h.memHolder
  exact ⟨CkHolderSpaceOn.ofContDiffOn arg hcont hbdd hholder,
    CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _⟩

/-! ### Two points on either side of the slit -/

section Slit

variable {Ω : Opens ℂ}

/-- For `t² < 1`, the point `-3/2 + t i` lies in the annulus `1 < ‖z‖ < 2`. -/
private theorem norm_mk_lt {t : ℝ} (ht : t ^ 2 < 1) :
    1 < ‖(⟨-3 / 2, t⟩ : ℂ)‖ ∧ ‖(⟨-3 / 2, t⟩ : ℂ)‖ < 2 := by
  have hsq : ‖(⟨-3 / 2, t⟩ : ℂ)‖ ^ 2 = 9 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, normSq_mk]
    ring
  constructor
  · nlinarith [norm_nonneg (⟨-3 / 2, t⟩ : ℂ)]
  · nlinarith [norm_nonneg (⟨-3 / 2, t⟩ : ℂ)]

/-- For `t ≠ 0`, the point `-3/2 + t i` lies in the slit plane. -/
private theorem mk_mem_slitPlane {t : ℝ} (ht : t ≠ 0) : (⟨-3 / 2, t⟩ : ℂ) ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr ht)

/-- For `0 < t < 1`, the points `-3/2 ± t i` lie in the slit annulus. -/
private theorem mk_mem (hΩ : (Ω : Set ℂ) = slitPlane ∩ {z | 1 < ‖z‖ ∧ ‖z‖ < 2}) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (⟨-3 / 2, t⟩ : ℂ) ∈ (Ω : Set ℂ) ∧ (⟨-3 / 2, -t⟩ : ℂ) ∈ (Ω : Set ℂ) := by
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  rw [hΩ]
  exact ⟨⟨mk_mem_slitPlane ht.1.ne', norm_mk_lt ht2⟩,
    ⟨mk_mem_slitPlane (neg_ne_zero.2 ht.1.ne'), norm_mk_lt (by rwa [neg_sq])⟩⟩

/-- The arguments on either side of the slit are opposite. -/
private theorem arg_mk_neg {t : ℝ} (ht : 0 < t) :
    arg (⟨-3 / 2, -t⟩ : ℂ) = -arg (⟨-3 / 2, t⟩ : ℂ) := by
  have hconj : (⟨-3 / 2, -t⟩ : ℂ) = (starRingEnd ℂ) ⟨-3 / 2, t⟩ := Complex.ext (by simp) (by simp)
  rw [hconj, arg_conj]
  split_ifs with h
  · exact absurd h (slitPlane_arg_ne_pi (mk_mem_slitPlane ht.ne'))
  · rfl

/-- Above the slit, the argument exceeds `π / 2`. -/
private theorem pi_div_two_lt_arg_mk {t : ℝ} (ht : 0 < t) : π / 2 < arg (⟨-3 / 2, t⟩ : ℂ) := by
  have h := (abs_arg_le_pi_div_two_iff (z := ⟨-3 / 2, t⟩)).not.2 (by norm_num)
  rw [not_le, abs_of_nonneg (arg_nonneg_iff.2 ht.le)] at h
  exact h

/-- The two points `-3/2 ± t i` are at distance `2 t`. -/
private theorem dist_mk {t : ℝ} (ht : 0 < t) :
    dist (⟨-3 / 2, t⟩ : ℂ) ⟨-3 / 2, -t⟩ = 2 * t := by
  rw [Complex.dist_of_re_eq (z := ⟨-3 / 2, t⟩) (w := ⟨-3 / 2, -t⟩) rfl, Real.dist_eq,
    sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]

/-- For every `K` and `c > 0`, there is `t ∈ (0, 1)` with `K (2 t)^α < c`. -/
private theorem exists_mul_rpow_lt {α : ℝ≥0} (hα : 0 < α) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ t ∈ Ioo (0 : ℝ) 1, K * (2 * t) ^ (α : ℝ) < c := by
  obtain ⟨t, ht, hKt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    (eventually_mul_rpow_lt_nhdsGT_zero (by exact_mod_cast hα) (K * 2 ^ (α : ℝ)) hc)).exists
  refine ⟨t, ht, ?_⟩
  rwa [Real.mul_rpow zero_le_two ht.1.le, ← mul_assoc]

/-- **The inclusion `C^{1,α} ⊆ C^{0,α}` fails on the slit annulus.** For `α > 0`, the argument is
not in `C^{0,α}(Ω)` on the connected open set `Ω = slitPlane ∩ {1 < ‖z‖ < 2}`, although it lies in
`C^{1,α}(Ω)` for `α ≤ 1` (`TauCeti.exists_ckHolderSpaceOn_one_eq_arg`): at the points `-3/2 ± t i`
its values differ by more than `π`, while their distance `2 t` tends to `0`. -/
theorem not_exists_ckHolderSpaceOn_zero_eq_arg {α : ℝ≥0} (hα : 0 < α)
    (hΩ : (Ω : Set ℂ) = slitPlane ∩ {z | 1 < ‖z‖ ∧ ‖z‖ < 2}) :
    ¬ ∃ f : CkHolderSpaceOn 0 α Ω ℝ, ∀ z : Ω, f z = arg z := by
  rintro ⟨f, hf⟩
  obtain ⟨t, ht, hKt⟩ := exists_mul_rpow_lt hα
    (nnHolderNorm α (f.iteratedFDeriv (Fin.last 0) : Ω → ℂ [×0]→L[ℝ] ℝ)) Real.pi_pos
  obtain ⟨hp, hm⟩ := mk_mem hΩ ht
  have hfp : f.extend ⟨-3 / 2, t⟩ = arg ⟨-3 / 2, t⟩ := (f.extend_apply_of_mem hp).trans (hf ⟨_, hp⟩)
  have hfm : f.extend ⟨-3 / 2, -t⟩ = arg ⟨-3 / 2, -t⟩ :=
    (f.extend_apply_of_mem hm).trans (hf ⟨_, hm⟩)
  have harg := pi_div_two_lt_arg_mk ht.1
  have h := f.holderOnWith_extend.dist_le hp hm
  rw [hfp, hfm, dist_mk ht.1, Real.dist_eq, arg_mk_neg ht.1, sub_neg_eq_add, ← two_mul,
    abs_of_pos (by linarith [Real.pi_pos])] at h
  linarith

/-- The derivative of `θ²` in the direction `i` at a point `z` of the slit plane is
`2 θ(z) Re z / |z|²`. -/
private theorem fderiv_arg_sq_apply_I {z : ℂ} (hz : z ∈ slitPlane) :
    fderiv ℝ (fun w ↦ arg w ^ 2) z I = 2 * arg z * (z.re / normSq z) := by
  have h := HasFDerivAt.pow (hasFDerivAt_arg hz) 2
  rw [h.fderiv]
  simp [imMulCLM_apply, inv_re]

/-- **The Leibniz estimate fails on the slit annulus.** For `α > 0`, the square of the argument is
not in `C^{1,α}(Ω)` on the connected open set `Ω = slitPlane ∩ {1 < ‖z‖ < 2}`, although the
argument itself lies in `C^{1,α}(Ω)` for `α ≤ 1` (`TauCeti.exists_ckHolderSpaceOn_one_eq_arg`):
the derivative `2 θ ∇θ` of `θ²` jumps across the slit, where `θ` does and `∇θ` does not. So for
`0 < α ≤ 1` pointwise multiplication does not map `C^{1,α}(Ω) × C^{1,α}(Ω)` to `C^{1,α}(Ω)`. -/
theorem not_exists_ckHolderSpaceOn_one_eq_arg_sq {α : ℝ≥0} (hα : 0 < α)
    (hΩ : (Ω : Set ℂ) = slitPlane ∩ {z | 1 < ‖z‖ ∧ ‖z‖ < 2}) :
    ¬ ∃ f : CkHolderSpaceOn 1 α Ω ℝ, ∀ z : Ω, f z = arg z ^ 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨t, ht, hKt⟩ := exists_mul_rpow_lt hα
    (nnHolderNorm α (f.iteratedFDeriv (Fin.last 1) : Ω → ℂ [×1]→L[ℝ] ℝ)) (c := 3 * π / 4)
    (by positivity)
  obtain ⟨hp, hm⟩ := mk_mem hΩ ht
  have h := (f.holderOnWith_iteratedFDeriv (g := fun w ↦ arg w ^ 2)
    fun z ↦ (hf z).symm).dist_le hp hm
  rw [dist_mk ht.1, dist_eq_norm] at h
  -- The difference of the first derivatives, evaluated in the direction `i`.
  set N : ℝ := -3 / 2 * (-3 / 2) + t * t with hN
  have hval : (iteratedFDeriv ℝ 1 (fun w ↦ arg w ^ 2) ⟨-3 / 2, t⟩ -
      iteratedFDeriv ℝ 1 (fun w ↦ arg w ^ 2) ⟨-3 / 2, -t⟩) (fun _ ↦ I) =
      -(6 * arg ⟨-3 / 2, t⟩ / N) := by
    rw [sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      fderiv_arg_sq_apply_I (mk_mem_slitPlane ht.1.ne'),
      fderiv_arg_sq_apply_I (mk_mem_slitPlane (neg_ne_zero.2 ht.1.ne')), arg_mk_neg ht.1,
      normSq_mk, normSq_mk, neg_mul_neg]
    ring
  have hle := (iteratedFDeriv ℝ 1 (fun w ↦ arg w ^ 2) ⟨-3 / 2, t⟩ -
    iteratedFDeriv ℝ 1 (fun w ↦ arg w ^ 2) ⟨-3 / 2, -t⟩).le_opNorm fun _ ↦ I
  rw [hval, norm_neg, Real.norm_eq_abs] at hle
  simp only [norm_I, Finset.prod_const_one, mul_one] at hle
  -- Since `θ > π / 2` above the slit and `N < 13 / 4`, the difference exceeds `3 π / 4`.
  have harg := pi_div_two_lt_arg_mk ht.1
  have htt : t * t < 1 := by nlinarith [ht.1, ht.2]
  have hNpos : 0 < N := by rw [hN]; nlinarith [mul_self_nonneg t]
  have hlow : 3 * π / 4 ≤ |6 * arg ⟨-3 / 2, t⟩ / N| := by
    rw [abs_of_pos (div_pos (by linarith [Real.pi_pos]) hNpos), le_div_iff₀ hNpos, hN]
    nlinarith [mul_lt_mul_of_pos_left htt Real.pi_pos]
  linarith [hlow.trans (hle.trans h)]

end Slit

end TauCeti
