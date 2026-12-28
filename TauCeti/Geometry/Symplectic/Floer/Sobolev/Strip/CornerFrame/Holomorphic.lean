/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContDiff.SmoothClamp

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

In the namespace `TauCeti.StripSobolev.IsHolomorphicCornerFrame`:

* `exists_isCornerFrame`: the extension to the plane.
* `surjective_movingCauchyRiemann`: the operator `∂s + i ∂t` is onto.
* `finrank_ker_movingCauchyRiemann`: the dimension of its kernel.
* `exists_ker_movingCauchyRiemann_eq_span`: if one member of the frame decays at both ends and the
  others have rates in `(0, π)` at both ends, it spans the kernel.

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
are holomorphic there, have as many members as the dimension of `E`, and are comparable, uniformly
on this strip, to a basis whose `j`-th member has size `exp (α_j Re z)` for `Re z ≤ 0` and
`exp (β_j Re z)` for `Re z ≥ 0`. -/
structure IsHolomorphicCornerFrame (a : ι → ℂ → E) (α β : ι → ℝ) (ε : ℝ) : Prop where
  /-- The strip contains a neighbourhood of `0 ≤ Im z ≤ 1`. -/
  pos : 0 < ε
  /-- The members of the frame are holomorphic. -/
  differentiableOn (j : ι) : DifferentiableOn ℂ (a j) (Complex.im ⁻¹' Ioo (-ε) (1 + ε))
  /-- The frame has as many members as the complex dimension of the fibre. -/
  card_eq : Fintype.card ι = finrank ℂ E
  /-- The frame is comparable to a basis with the given exponential sizes. -/
  exists_bounds : ∃ c > 0, ∃ C : ℝ, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε),
    (∀ (x : ι → ℂ) (i : ι), c * rexp (cornerExponent (α i) (β i) z.re) * ‖x i‖ ≤
      ‖∑ j, x j • a j z‖) ∧
    ∀ j, ‖a j z‖ ≤ C * rexp (cornerExponent (α j) (β j) z.re)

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

/-- **Cauchy's estimate.** An exponential bound on `f` on a strip bounds `f'` on a smaller strip. -/
private theorem norm_deriv_le_cornerExponent {f : ℂ → E} {α β ε C : ℝ}
    (hε : 0 < ε) (hf : DifferentiableOn ℂ f (Complex.im ⁻¹' Ioo (-ε) (1 + ε)))
    (hup : ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ‖f z‖ ≤ C * rexp (cornerExponent α β z.re))
    {z : ℂ} (hz : z.im ∈ Icc (-(ε / 2)) (1 + ε / 2)) :
    ‖deriv f z‖ ≤ C * rexp ((|α| + |β|) * (ε / 4)) / (ε / 4) *
      rexp (cornerExponent α β z.re) := by
  have hball : Metric.closedBall z (ε / 4) ⊆ Complex.im ⁻¹' Ioo (-ε) (1 + ε) := fun ζ hζ ↦ by
    have h := (Complex.abs_im_le_norm (ζ - z)).trans (mem_closedBall_iff_norm.1 hζ)
    rw [Complex.sub_im, abs_le] at h
    constructor <;> linarith [hz.1, hz.2, h.1, h.2]
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hup z (hball (Metric.mem_closedBall_self (by positivity))))) (exp_pos _)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (DifferentiableOn.diffContOnCl_ball hf hball) fun ζ hζ ↦ ?_).trans_eq
    (div_mul_eq_mul_div _ _ _).symm
  refine (hup ζ (hball (Metric.sphere_subset_closedBall hζ))).trans ?_
  rw [mul_assoc, ← exp_add]
  gcongr
  have h₁ := (abs_le.1 (abs_cornerExponent_sub_le α β ζ.re z.re)).2
  have h₂ : |ζ.re - z.re| ≤ ε / 4 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (mem_sphere_iff_norm.1 hζ).le
  have h₃ : (|α| + |β|) * |ζ.re - z.re| ≤ (|α| + |β|) * (ε / 4) := by gcongr
  linarith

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
  have hd := norm_deriv_le_cornerExponent hε hf hup (him ▸ hψI z.2)
  rw [hre] at hd
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
  exact (mul_le_mul hd hL (norm_nonneg _) ((norm_nonneg _).trans hd)).trans_eq (by ring)

namespace IsHolomorphicCornerFrame

variable {a : ι → ℂ → E} {α β : ι → ℝ} {ε : ℝ} [FiniteDimensional ℂ E]
  (h : IsHolomorphicCornerFrame a α β ε)
include h

/-- **Extension to the plane.** On the closed strip `0 ≤ Im z ≤ 1`, a holomorphic corner frame
agrees with a corner frame on the plane with the same rates. -/
theorem exists_isCornerFrame : ∃ b : ι → ℝ × ℝ → E, IsCornerFrame b α β ∧
    ∀ j s, ∀ t ∈ Icc (0 : ℝ) 1, b j (s, t) = a j (s + t * Complex.I) := by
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
  refine ⟨fun j z ↦ a j (z.1 + ψ z.2 * Complex.I), ⟨fun j ↦ ?_, fun j ↦ ?_, h.card_eq,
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

omit [Fintype ι] [FiniteDimensional ℂ E] h in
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
  rw [h₀, h₁] at key
  exact key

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
  rw [h₀, h₁] at key
  exact key

/-- **A one-dimensional kernel.** If the `j`-th member of a holomorphic corner frame decays at both
ends and the others have rates in `(0, π)` at both ends, the kernel is the line spanned by the
`j`-th member. -/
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
