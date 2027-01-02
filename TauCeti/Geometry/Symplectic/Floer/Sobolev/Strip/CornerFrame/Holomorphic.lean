/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContDiff.SmoothClamp
import TauCeti.Analysis.Matrix.DeterminantBound

/-!
# Holomorphic frames with corner asymptotics

Let `a j` be holomorphic functions on a strip `-ε < Im z < 1 + ε` with values in a complex vector
space `E`, as many as the dimension of `E`, which are comparable to a basis whose `j`-th member has
size `exp (α_j Re z)` for `Re z ≤ 0` and `exp (β_j Re z)` for `Re z ≥ 0`. This file shows that on
the closed strip `0 ≤ Im z ≤ 1` they agree with a corner frame on the plane, and transfers to them
the results of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Basic`: if all `α_j` lie
in `(0, π)` and all `β_j` in `(-π, 0) ∪ (0, π)`, the operator `∂s + i ∂t` on `W^{1,2}` sections of
the closed strip with boundary values in the real span of the `a j` is onto `L²`, and its kernel has
one dimension for each `j` with `β_j < 0`.

The derivatives of the `a j` obey the same bounds on a smaller strip, by Cauchy's estimate, and
composing with a smooth map of the line to a neighbourhood of `[0, 1]` extends the `a j` from the
closed strip to the plane with the same bounds.

## Main definitions

In the namespace `TauCeti.StripSobolev`:

* `IsHolomorphicCornerFrame a α β ε`: the family `a` is a holomorphic frame on the strip
  `-ε < Im z < 1 + ε` with rates `α` at `-∞` and `β` at `∞`.

## Main results

* `TauCeti.StripSobolev.isHolomorphicCornerFrame_of_det`: holomorphic functions with values in
  `ι → ℂ` form a corner frame when they are bounded by their weights and the product of the weights
  is bounded by their determinant.

In the namespace `TauCeti.StripSobolev.IsHolomorphicCornerFrame`:

* `mono`: the restriction to a narrower strip.
* `map`: the image under a complex linear equivalence.
* `exists_isCornerFrame`: the extension to the plane.
* `surjective_movingCauchyRiemann`: the operator `∂s + i ∂t` is onto.
* `finrank_ker_movingCauchyRiemann`: the dimension of its kernel.
* `exists_ker_movingCauchyRiemann_eq_span`: if one member of the frame has a rate in `(0, π)` at
  `-∞` and a rate in `(-π, 0)` at `∞`, and the others have rates in `(0, π)` at both ends, it spans
  the kernel.

## References

* V. de Silva, J. Robbin and D. Salamon, *Combinatorial Floer homology*, Mem. Amer. Math. Soc.
  **230** (2014), no. 1080 (the Fredholm operator of a strip in a surface).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A family `a` of functions with values in a complex vector space `E` is a **holomorphic corner
frame** on the strip `-ε < Im z < 1 + ε`, with rates `α` at `-∞` and `β` at `∞`, when the `a j`
are holomorphic there, have as many members as the dimension of `E`, which is therefore finite, and
are comparable, uniformly on this strip, to a basis whose `j`-th member has size `exp (α_j Re z)`
for `Re z ≤ 0` and `exp (β_j Re z)` for `Re z ≥ 0`. -/
structure IsHolomorphicCornerFrame (a : ι → ℂ → E) (α β : ι → ℝ) (ε : ℝ) : Prop where
  /-- The strip contains a neighbourhood of `0 ≤ Im z ≤ 1`. -/
  pos : 0 < ε
  /-- The members of the frame are holomorphic. -/
  differentiableOn (j : ι) : DifferentiableOn ℂ (a j) (Complex.im ⁻¹' Ioo (-ε) (1 + ε))
  /-- The frame has as many members as the complex dimension of the fibre, which is finite. -/
  rank_eq : Module.rank ℂ E = Fintype.card ι
  /-- The frame is comparable to a basis with the given exponential sizes. -/
  exists_bounds : ∃ c > 0, ∃ C : ℝ, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
    (∀ (x : ι → ℂ) (i : ι), c * rexp (cornerExponent (α i) (β i) z.re) * ‖x i‖ ≤
      ‖∑ j, x j • a j z‖) ∧
    ∀ j, ‖a j z‖ ≤ C * rexp (cornerExponent (α j) (β j) z.re)

/-- A holomorphic corner frame restricts to narrower strips. -/
theorem IsHolomorphicCornerFrame.mono {a : ι → ℂ → E} {α β : ι → ℝ} {ε ε' : ℝ}
    (h : IsHolomorphicCornerFrame a α β ε) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsHolomorphicCornerFrame a α β ε' := by
  have hsub : Complex.im ⁻¹' Ioo (-ε') (1 + ε') ⊆ Complex.im ⁻¹' Ioo (-ε) (1 + ε) :=
    preimage_mono (Ioo_subset_Ioo (by linarith) (by linarith))
  obtain ⟨c, hc, C, hb⟩ := h.exists_bounds
  exact ⟨hε', fun j ↦ (h.differentiableOn j).mono hsub, h.rank_eq, c, hc, C,
    fun z hz ↦ hb z (hsub hz)⟩

/-- A holomorphic corner frame is carried by a complex linear equivalence `e` to a holomorphic
corner frame with the same rates. -/
theorem IsHolomorphicCornerFrame.map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a : ι → ℂ → E} {α β : ι → ℝ} {ε : ℝ} (h : IsHolomorphicCornerFrame a α β ε)
    (e : E ≃L[ℂ] F) : IsHolomorphicCornerFrame (fun j z ↦ e (a j z)) α β ε := by
  obtain ⟨c, hc, C, hb⟩ := h.exists_bounds
  have hK : 0 < ‖(e.symm : F →L[ℂ] E)‖ + 1 := by positivity
  have hrank : Module.rank ℂ F = Fintype.card ι := by
    have h' := e.toLinearEquiv.lift_rank_eq
    rw [h.rank_eq, Cardinal.lift_natCast] at h'
    exact Cardinal.lift_eq_natCast_iff.1 h'.symm
  refine ⟨h.pos, fun j ↦ (e : E →L[ℂ] F).differentiable.comp_differentiableOn
    (h.differentiableOn j), hrank,
    c / (‖(e.symm : F →L[ℂ] E)‖ + 1), div_pos hc hK, ‖(e : E →L[ℂ] F)‖ * C,
    fun z hz ↦ ⟨fun x i ↦ ?_, fun j ↦ ?_⟩⟩
  · have hsum : ∑ j, x j • e (a j z) = e (∑ j, x j • a j z) := by simp [map_sum, map_smul]
    have hle : ‖∑ j, x j • a j z‖ ≤ (‖(e.symm : F →L[ℂ] E)‖ + 1) * ‖∑ j, x j • e (a j z)‖ := by
      rw [hsum]
      calc ‖∑ j, x j • a j z‖ = ‖(e.symm : F →L[ℂ] E) (e (∑ j, x j • a j z))‖ := by simp
        _ ≤ ‖(e.symm : F →L[ℂ] E)‖ * ‖e (∑ j, x j • a j z)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr; linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hK, mul_comm _ (_ + 1)]
    exact ((hb z hz).1 x i).trans hle
  · calc ‖e (a j z)‖ ≤ ‖(e : E →L[ℂ] F)‖ * ‖a j z‖ := (e : E →L[ℂ] F).le_opNorm (a j z)
      _ ≤ ‖(e : E →L[ℂ] F)‖ * (C * rexp (cornerExponent (α j) (β j) z.re)) := by
        gcongr; exact (hb z hz).2 j
      _ = _ := by ring

/-! ### A determinant criterion -/

/-- **A determinant criterion.** Let `ε > 0`. Holomorphic functions `a j` on the strip
`-ε < Im z < 1 + ε` with values in `ι → ℂ`, one for each `j : ι`, form a holomorphic corner frame
with rates `α` and `β` when each `a j` is at most a multiple of its weight
`exp (cornerExponent (α j) (β j) (Re z))`, and the product of the weights is at most a multiple of
the norm of the determinant of the `a j`. -/
theorem isHolomorphicCornerFrame_of_det [DecidableEq ι] {a : ι → ℂ → ι → ℂ} {α β : ι → ℝ}
    {ε C C' : ℝ} (hε : 0 < ε) (ha : ∀ j, DifferentiableOn ℂ (a j) (Complex.im ⁻¹' Ioo (-ε) (1 + ε)))
    (hC : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ∀ j,
      ‖a j z‖ ≤ C * rexp (cornerExponent (α j) (β j) z.re))
    (hdet : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
      ∏ j, rexp (cornerExponent (α j) (β j) z.re) ≤ C' * ‖(Matrix.of fun j ↦ a j z).det‖) :
    IsHolomorphicCornerFrame a α β ε := by
  set K := C' * ((Fintype.card ι).factorial * C ^ (Fintype.card ι - 1))
  refine ⟨hε, ha, rank_fun', (|K| + 1)⁻¹, by positivity, C, fun z hz ↦ ⟨fun x i ↦ ?_, hC z hz⟩⟩
  set e : ι → ℝ := fun j ↦ rexp (cornerExponent (α j) (β j) z.re)
  set A : Matrix ι ι ℂ := Matrix.of fun j ↦ a j z
  set P := ∏ j ∈ Finset.univ.erase i, e j
  have hP : 0 < P := Finset.prod_pos fun j _ ↦ exp_pos _
  have hC' : 0 ≤ C' := (pos_of_mul_pos_left
    ((Finset.prod_pos fun j _ ↦ exp_pos _).trans_le (hdet z hz)) (norm_nonneg _)).le
  -- Cramer's rule: `x i` times the determinant is the determinant with the sum as `i`-th row.
  have hcramer : ‖x i‖ * ‖A.det‖ ≤ (Fintype.card ι).factorial *
      (‖∑ j, x j • a j z‖ * (C ^ (Fintype.card ι - 1) * P)) := by
    rw [← norm_mul, ← smul_eq_mul, ← Matrix.det_updateRow_sum]
    refine (Matrix.norm_det_le_factorial_prod _ (b := fun k ↦ ‖A.updateRow i (∑ j, x j • A j) k‖)
      fun k j ↦ norm_le_pi_norm (A.updateRow i (∑ j, x j • A j) k) j).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateRow_self]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (Nat.cast_nonneg _)
    rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i), ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    gcongr with j hj
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    exact hC z hz j
  have h : e i * ‖x i‖ ≤ K * ‖∑ j, x j • a j z‖ := by
    refine le_of_mul_le_mul_right ?_ hP
    calc e i * ‖x i‖ * P = ‖x i‖ * ∏ j, e j := by
          rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
          ring
      _ ≤ ‖x i‖ * (C' * ‖A.det‖) := by gcongr; exact hdet z hz
      _ = C' * (‖x i‖ * ‖A.det‖) := by ring
      _ ≤ C' * _ := mul_le_mul_of_nonneg_left hcramer hC'
      _ = K * ‖∑ j, x j • a j z‖ * P := by ring
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  exact h.trans (by gcongr; linarith [le_abs_self K])

/-! ### The map from the plane to the strip -/

/-- The derivative of `(s, t) ↦ s + ψ(t) i`, in terms of the derivative `a` of `ψ`. -/
private def planeParamDeriv (a : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (a • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I

/-- `planeParamDeriv a` sends `(x, y)` to `x + a y i`. -/
private theorem planeParamDeriv_apply (a : ℝ) (v : ℝ × ℝ) :
    planeParamDeriv a v = v.1 + a * v.2 * Complex.I := by
  simp [planeParamDeriv]

/-- The derivative of `(s, t) ↦ s + ψ(t) i`. -/
private theorem hasFDerivAt_planeParam {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 + ψ z.2 * Complex.I : ℂ)) (planeParamDeriv (deriv ψ z.2))
      z := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))).add
    (((hψ z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd).smul_const Complex.I)
  simp only [Complex.real_smul] at h
  exact h

/-- The norm of the derivative of `(s, t) ↦ s + ψ(t) i` is at most `1 + |ψ'(t)|`. -/
private theorem norm_planeParamDeriv_le {a B : ℝ} (ha : ‖a‖ ≤ B) :
    ‖planeParamDeriv a‖ ≤ 1 + B := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  · rw [ContinuousLinearMap.norm_smulRight_apply, Complex.norm_I, mul_one, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ha

/-! ### The extension to the plane -/

/-- The composition of a holomorphic function with `(s, t) ↦ s + ψ(t) i`. -/
private theorem hasFDerivAt_comp_planeParam {f : ℂ → E} {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {z : ℝ × ℝ} (hf : DifferentiableAt ℂ f (z.1 + ψ z.2 * Complex.I)) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ f (z.1 + ψ z.2 * Complex.I))
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv f (z.1 + ψ z.2 * Complex.I))).restrictScalars ℝ).comp
          (planeParamDeriv (deriv ψ z.2))) z :=
  hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.comp z (hasFDerivAt_planeParam hψ z)

/-- An exponential bound on a holomorphic function on a strip bounds the derivative of its
composition with `(s, t) ↦ s + ψ(t) i`, for `ψ` with values in a smaller strip and bounded
derivative. -/
private theorem norm_fderiv_comp_planeParam_le {f : ℂ → E} {α β ε C B : ℝ}
    (hε : 0 < ε) (hf : DifferentiableOn ℂ f (Complex.im ⁻¹' Ioo (-ε) (1 + ε)))
    (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ‖f z‖ ≤ C * rexp (cornerExponent α β z.re))
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hψI : ∀ t, ψ t ∈ Icc (-(ε / 2)) (1 + ε / 2))
    (hB : ∀ t, ‖deriv ψ t‖ ≤ B) (z : ℝ × ℝ) :
    ‖fderiv ℝ (fun z : ℝ × ℝ ↦ f (z.1 + ψ z.2 * Complex.I)) z‖ ≤
      C * rexp ((|α| + |β|) * (ε / 4)) / (ε / 4) * (1 + B) *
        rexp (cornerExponent α β z.1) := by
  have him : (z.1 + ψ z.2 * Complex.I : ℂ).im = ψ z.2 := by simp
  have hre : (z.1 + ψ z.2 * Complex.I : ℂ).re = z.1 := by simp
  have hmem : (z.1 + ψ z.2 * Complex.I : ℂ) ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := by
    rw [mem_preimage, him]
    constructor <;> linarith [(hψI z.2).1, (hψI z.2).2]
  rw [(hasFDerivAt_comp_planeParam hψ
    (hf.differentiableAt ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hmem))).fderiv]
  have hL := norm_planeParamDeriv_le (hB z.2)
  have hball : Metric.closedBall (z.1 + ψ z.2 * Complex.I : ℂ) (ε / 4) ⊆
      Complex.im ⁻¹' Ioo (-ε) (1 + ε) := fun ζ hζ ↦ by
    have h := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hζ)
    rw [Complex.sub_im, him, abs_le] at h
    constructor <;> linarith [(hψI z.2).1, (hψI z.2).2, h.1, h.2]
  have hd := norm_deriv_le_mul_exp_cornerExponent (by positivity : 0 < ε / 4)
    (DifferentiableOn.diffContOnCl_ball hf hball)
    fun ζ hζ ↦ hup ζ (hball (Metric.sphere_subset_closedBall hζ))
  rw [hre] at hd
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
  exact (mul_le_mul hd hL (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq (by ring)

namespace IsHolomorphicCornerFrame

variable {a : ι → ℂ → E} {α β : ι → ℝ} {ε : ℝ}
  (h : IsHolomorphicCornerFrame a α β ε)
include h

/-- The fibre of a holomorphic corner frame is finite-dimensional. -/
theorem finiteDimensional : FiniteDimensional ℂ E := Module.finite_of_rank_eq_nat h.rank_eq

/-- **Extension to the plane.** On the closed strip `0 ≤ Im z ≤ 1`, a holomorphic corner frame
agrees with a corner frame on the plane with the same rates. -/
theorem exists_isCornerFrame : ∃ b : ι → ℝ × ℝ → E, IsCornerFrame b α β ∧
    ∀ j s, ∀ t ∈ Icc (0 : ℝ) 1, b j (s, t) = a j (s + t * Complex.I) := by
  have := h.finiteDimensional
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨c, hc, C, hbd⟩ := h.exists_bounds
  obtain ⟨ψ, hψ', hψid, hψI, B, hB⟩ :=
    exists_contDiff_eventuallyEq_id_and_mem_Icc zero_le_one (half_pos h.pos)
  rw [zero_sub] at hψI
  have hψ : ContDiff ℝ 2 ψ := hψ'.of_le (by norm_cast)
  have hψd := hψ.differentiable two_ne_zero
  have hψ1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ t = t ∧ deriv ψ t = 1 :=
    ⟨(hψid t ht).eq_of_nhds, by rw [(hψid t ht).deriv_eq, deriv_id]⟩
  have hre (z : ℝ × ℝ) : (z.1 + ψ z.2 * Complex.I : ℂ).re = z.1 := by simp
  have hmem (z : ℝ × ℝ) : (z.1 + ψ z.2 * Complex.I : ℂ) ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := by
    have him : (z.1 + ψ z.2 * Complex.I : ℂ).im = ψ z.2 := by simp
    rw [mem_preimage, him]
    constructor <;> linarith [(hψI z.2).1, (hψI z.2).2, h.pos]
  have hd (j : ι) (z : ℝ × ℝ) := (h.differentiableOn j).differentiableAt
    ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds (hmem z))
  obtain ⟨C', hC'⟩ := Finite.exists_le fun j ↦
    C * rexp ((|α j| + |β j|) * (ε / 4)) / (ε / 4) * (1 + B)
  refine ⟨fun j z ↦ a j (z.1 + ψ z.2 * Complex.I), ⟨fun j ↦ ?_, fun j ↦ ?_, h.rank_eq,
    c, hc, max C C', fun z ↦ ⟨fun x i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩⟩, fun j s t ht ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    have hP : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ (z.1 + ψ z.2 * Complex.I : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp (hψ.comp contDiff_snd)).mul contDiff_const)
    have hU : IsOpen (Complex.im ⁻¹' Ioo (-ε) (1 + ε)) := isOpen_Ioo.preimage Complex.continuous_im
    exact ((((h.differentiableOn j).contDiffOn hU).contDiffAt
      (hU.mem_nhds (hmem z))).restrict_scalars ℝ).comp z hP.contDiffAt
  · filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    rw [(hasFDerivAt_comp_planeParam hψd (hd j z)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, planeParamDeriv_apply, (hψ1 z.2 hz.2).2,
      Complex.ofReal_one, Complex.ofReal_zero, smul_smul, ← add_smul]
    convert zero_smul ℂ _ using 2
    linear_combination Complex.I_mul_I
  · simpa only [hre] using (hbd _ (hmem z)).1 x i
  · refine ((hbd _ (hmem z)).2 j).trans ?_
    rw [hre]
    gcongr
    exact le_max_left _ _
  · refine (norm_fderiv_comp_planeParam_le h.pos (h.differentiableOn j)
      (fun z hz ↦ (hbd z hz).2 j) hψd hψI hB z).trans ?_
    gcongr
    exact (hC' j).trans (le_max_right _ _)
  · simp only [(hψ1 t ht).1]

omit [Fintype ι] h in
/-- The boundary subspaces of an extension of `a` are those of `a`. -/
private theorem span_boundary_eq {b : ι → ℝ × ℝ → E}
    (hb : ∀ j s, ∀ t ∈ Icc (0 : ℝ) 1, b j (s, t) = a j (s + t * Complex.I)) :
    ((fun s : ℝ ↦ Submodule.span ℝ (range fun j ↦ b j (s, 0))) =
        fun s : ℝ ↦ Submodule.span ℝ (range fun j ↦ a j s)) ∧
      (fun s : ℝ ↦ Submodule.span ℝ (range fun j ↦ b j (s, 1))) =
        fun s : ℝ ↦ Submodule.span ℝ (range fun j ↦ a j (s + Complex.I)) := by
  constructor <;> funext s
  · simp [hb _ s 0]
  · simp [hb _ s 1]

variable [FiniteDimensional ℂ E]

/-- **Regularity in a holomorphic corner frame.** If every member of the frame has a rate
`α_j ∈ (0, π)` at `-∞` and a rate `β_j ∈ (-π, 0) ∪ (0, π)` at `∞`, the operator `∂s + i ∂t` on
`W^{1,2}` sections of `0 ≤ Im z ≤ 1` with boundary values in the real span of the frame is onto
`L²`. -/
theorem surjective_movingCauchyRiemann (hα : ∀ j, α j ∈ Ioo 0 π)
    (hβ : ∀ j, β j ∈ Ioo (-π) 0 ∨ β j ∈ Ioo 0 π) :
    Surjective (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
      (fun s ↦ Submodule.span ℝ (range fun j ↦ a j s))
      fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s + Complex.I))) := by
  obtain ⟨b, hb, hba⟩ := h.exists_isCornerFrame
  obtain ⟨h₀, h₁⟩ := span_boundary_eq hba
  have key := hb.surjective_movingCauchyRiemann hα hβ
  rwa [h₀, h₁] at key

/-- **The kernel in a holomorphic corner frame.** Under the hypotheses of
`TauCeti.StripSobolev.IsHolomorphicCornerFrame.surjective_movingCauchyRiemann`, the dimension of the
kernel is the number of members of the frame which decay at `∞`. -/
theorem finrank_ker_movingCauchyRiemann (hα : ∀ j, α j ∈ Ioo 0 π)
    (hβ : ∀ j, β j ∈ Ioo (-π) 0 ∨ β j ∈ Ioo 0 π) :
    finrank ℝ (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
      (fun s ↦ Submodule.span ℝ (range fun j ↦ a j s))
      fun s ↦ Submodule.span ℝ (range fun j ↦ a j (s + Complex.I))).ker =
      (Finset.univ.filter fun j ↦ β j < 0).card := by
  obtain ⟨b, hb, hba⟩ := h.exists_isCornerFrame
  obtain ⟨h₀, h₁⟩ := span_boundary_eq hba
  have key := hb.finrank_ker_movingCauchyRiemann hα hβ
  rwa [h₀, h₁] at key

/-- **A one-dimensional kernel.** If the `j`-th member of a holomorphic corner frame has rates
`α_j ∈ (0, π)` at `-∞` and `β_j ∈ (-π, 0)` at `∞`, and the others have rates in `(0, π)` at both
ends, the kernel is the line spanned by the `j`-th member. -/
theorem exists_ker_movingCauchyRiemann_eq_span {j : ι} (hα : ∀ i, α i ∈ Ioo 0 π)
    (hβ : β j ∈ Ioo (-π) 0) (hβ' : ∀ i ≠ j, β i ∈ Ioo 0 π) :
    ∃ x, (movingCauchyRiemann (AlmostComplexStructure.ofComplexModule E)
        (fun s : ℝ ↦ Submodule.span ℝ (range fun j ↦ a j s))
        fun s : ℝ ↦ Submodule.span ℝ (range fun j ↦ a j (s + Complex.I))).ker = ℝ ∙ x ∧
      (fun z ↦ ((x : Lp (E × E × E) 2 stripMeasure) z).1) =ᵐ[stripMeasure]
        fun z ↦ a j (z.1 + z.2 * Complex.I) := by
  obtain ⟨b, hb, hba⟩ := h.exists_isCornerFrame
  obtain ⟨h₀, h₁⟩ := span_boundary_eq hba
  have key := hb.exists_ker_movingCauchyRiemann_eq_span hα hβ hβ'
  rw [h₀, h₁] at key
  obtain ⟨x, hx, hxb⟩ := key
  refine ⟨x, hx, hxb.trans ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact hba j z.1 z.2 hz.2

end IsHolomorphicCornerFrame

end TauCeti.StripSobolev
