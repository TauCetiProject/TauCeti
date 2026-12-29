/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.WeightCrossing
import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# The operator `∂s + i ∂t - λ(s)` on complex functions with real boundary values

Let `λ` be a continuous function of `s` with limits `α` at `-∞` and `β` at `∞`. This file studies
`∂s + i ∂t - λ(s)` from the complex-valued `W^{1,2}` functions on the strip `ℝ × [0, 1]` with real
boundary values to `L²`, the scalar Cauchy–Riemann operator
`TauCeti.StripSobolev.scalarCauchyRiemann`. It is the case `V = ℂ`,
`L₀ = L₁ = ℝ` of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.WeightCrossing`. The eigenvalues
of `i ∂t` on paths with real endpoints are the multiples of `π`, so the operator is

* onto with a one-dimensional kernel for `α ∈ (0, π)` and `β ∈ (-π, 0)`;
* an isomorphism when no multiple of `π` lies between `α` and `β`.

If `w' = λ` and `exp w` is square integrable, the kernel contains `(s, t) ↦ exp (w s)`.

## Main definitions

* `TauCeti.StripSobolev.scalarCauchyRiemann`: the operator `∂s + i ∂t - λ(s)`.

## Main results

* `TauCeti.StripSobolev.coeFn_scalarCauchyRiemann`: the operator in coordinates.
* `TauCeti.StripSobolev.surjective_scalarCauchyRiemann`,
  `TauCeti.StripSobolev.finrank_ker_scalarCauchyRiemann`: one eigenvalue is crossed.
* `TauCeti.StripSobolev.bijective_scalarCauchyRiemann`: no eigenvalue is crossed.
* `TauCeti.StripSobolev.exists_scalarCauchyRiemann_eq_zero`: the element `exp w` of the kernel.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §§4 and 7.
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set Real
open scoped ENNReal Topology

namespace TauCeti.StripSobolev

local notation "Jℂ" => AlmostComplexStructure.ofComplexModule ℂ

local notation "ℓ" => Submodule.span ℝ {(1 : ℂ)}

/-- The operator `∂s + i ∂t - λ(s)` from complex-valued `W^{1,2}` functions on the strip
`ℝ × [0, 1]` with real boundary values to `L²`. It is meaningful for `λ` measurable and bounded:
otherwise its coefficients need not be essentially bounded, and it is `0` by the convention of
`TauCeti.jetOperator`. -/
def scalarCauchyRiemann (lam : ℝ → ℝ) : H1 ℓ ℓ →L[ℝ] Lp ℂ 2 stripMeasure :=
  (jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
    (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
    (-lam z.1 • ContinuousLinearMap.id ℝ ℂ)).comp (H1 ℓ ℓ).subtypeL

/-- `scalarCauchyRiemann λ` is the first-order operator with the coefficients of
`∂s + i ∂t - λ(s)`. -/
theorem scalarCauchyRiemann_def (lam : ℝ → ℝ) : scalarCauchyRiemann lam =
    (jetOperator 2 stripMeasure fun z ↦ firstOrderJetCoeff
      (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap)
      (-lam z.1 • ContinuousLinearMap.id ℝ ℂ)).comp (H1 ℓ ℓ).subtypeL := (rfl)

/-- For `λ` measurable and bounded, `scalarCauchyRiemann λ x` is `∂s x + i ∂t x - λ(s) x` almost
everywhere, where `x` is read through its jet `(x, ∂s x, ∂t x)`. -/
theorem coeFn_scalarCauchyRiemann {lam : ℝ → ℝ} (hlam : Measurable lam) {K : ℝ}
    (hK : ∀ s, ‖lam s‖ ≤ K) (x : H1 ℓ ℓ) :
    scalarCauchyRiemann lam x =ᵐ[stripMeasure] fun z ↦
      ((x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).2.1 +
        Complex.I * ((x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).2.2 -
        lam z.1 * ((x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure) z).1 := by
  filter_upwards [coeFn_jetOperator (memLp_top_firstOrderJetCoeff_neg_smul (μ := stripMeasure)
    (LinearMap.toContinuousLinearMap (Jℂ).toLinearMap) hlam hK)
    (x : Lp (ℂ × ℂ × ℂ) 2 stripMeasure)] with z h
  rw [scalarCauchyRiemann_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h]
  simp [sub_eq_add_neg]

/-- The real line in `ℂ` is Lagrangian. -/
private theorem isLagrangian_span_one : stdComplexSymplecticForm.IsLagrangian ℓ :=
  isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one (finrank_span_singleton one_ne_zero)

/-- The real line and its rotation by an angle outside `πℤ` are transverse. -/
private theorem disjoint_span_one_map_rotation {c : ℝ} (hc : sin c ≠ 0) :
    Disjoint ℓ ((ℓ).map ((Jℂ).rotation (cos c, sin c) : ℂ →ₗ[ℝ] ℂ)) := by
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨y, hy, rfl⟩
  have hy' := Complex.mem_span_one_iff.1 hy
  have hx' := Complex.mem_span_one_iff.1 hx
  have hre : y.re = 0 := by simpa [hy', hc, ← Complex.ofReal_sin] using hx'
  simp [Complex.ext_iff (z := y) (w := 0) |>.2 ⟨hre, hy'⟩]

/-- Between a limit in `(-π, 0)` and one in `(0, π)`, only `c = 0` contributes to the kernel. -/
private theorem finsum_finrank_span_one_inf_map_rotation {a b : ℝ} (ha : a ∈ Ioo (-π) 0)
    (hb : b ∈ Ioo 0 π) :
    ∑ᶠ c ∈ Ioo a b,
      (finrank ℝ ↥(ℓ ⊓ (ℓ).map ((Jℂ).rotation (cos c, sin c) : ℂ →ₗ[ℝ] ℂ)) : ℤ) = 1 := by
  rw [finsum_mem_inter_support_eq' _ _ {0} fun c hc ↦ ?_, finsum_mem_singleton]
  · have h : (ℓ).map ((Jℂ).rotation (cos 0, sin 0) : ℂ →ₗ[ℝ] ℂ) = ℓ := by
      have hid : ((Jℂ).rotation (cos 0, sin 0) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id :=
        LinearMap.ext fun v ↦ by simp
      rw [hid, Submodule.map_id]
    rw [h, inf_idem, finrank_span_singleton one_ne_zero, Nat.cast_one]
  · refine ⟨fun hcab ↦ by_contra fun h0 ↦ hc ?_, fun h ↦ h ▸ ⟨ha.2, hb.1⟩⟩
    have hs : sin c ≠ 0 := fun h ↦ h0 <|
      (sin_eq_zero_iff_of_lt_of_lt (ha.1.trans hcab.1) (hcab.2.trans hb.2)).1 h
    beta_reduce
    rw [(disjoint_span_one_map_rotation hs).eq_bot, finrank_bot, Nat.cast_zero]

section Limits

variable {lam : ℝ → ℝ} {α β : ℝ} (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 α))
  (htop : Tendsto lam atTop (𝓝 β))
include hlam hbot htop

/-- For `λ` continuous with limits `α` at `-∞` and `β ≤ α` at `∞`, neither of them a multiple of
`π`, the operator `∂s + i ∂t - λ(s)` is onto. -/
theorem surjective_scalarCauchyRiemann (hα : sin α ≠ 0) (hβ : sin β ≠ 0) (hle : β ≤ α) :
    Surjective (scalarCauchyRiemann lam) :=
  surjective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hbot htop (disjoint_span_one_map_rotation hα)
    (disjoint_span_one_map_rotation hβ) hle

/-- For `λ` continuous with limits `α ∈ (0, π)` at `-∞` and `β ∈ (-π, 0)` at `∞`, the kernel of
`∂s + i ∂t - λ(s)` has dimension one. -/
theorem finrank_ker_scalarCauchyRiemann (hα : α ∈ Ioo 0 π) (hβ : β ∈ Ioo (-π) 0) :
    finrank ℝ (scalarCauchyRiemann lam).ker = 1 := by
  have h := finrank_ker_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL_eq_finsum
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hbot htop
    (disjoint_span_one_map_rotation (sin_pos_of_mem_Ioo hα).ne')
    (disjoint_span_one_map_rotation (sin_neg_of_neg_of_neg_pi_lt hβ.2 hβ.1).ne)
    (hβ.2.trans hα.1).le
  exact_mod_cast h.trans (finsum_finrank_span_one_inf_map_rotation hβ hα)

/-- For `λ` continuous with limits `α` at `-∞` and `β` at `∞`, in either order, such that no
multiple of `π` lies in the closed interval between them, the operator `∂s + i ∂t - λ(s)` is an
isomorphism. -/
theorem bijective_scalarCauchyRiemann (h : ∀ c ∈ uIcc α β, sin c ≠ 0) :
    Bijective (scalarCauchyRiemann lam) :=
  bijective_jetOperator_firstOrderJetCoeff_neg_smul_comp_subtypeL
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hbot htop fun c hc ↦ disjoint_span_one_map_rotation (h c hc)

end Limits

/-- For `w' = λ` with `λ` continuous and bounded and `exp w` square integrable, `(s, t) ↦ exp (w s)`
is in the kernel of `∂s + i ∂t - λ(s)`. -/
theorem exists_scalarCauchyRiemann_eq_zero {lam w : ℝ → ℝ} {K : ℝ} (hlam : Continuous lam)
    (hK : ∀ s, ‖lam s‖ ≤ K) (hw : ∀ s, HasDerivAt w (lam s) s)
    (hw2 : MemLp (fun s ↦ rexp (w s)) 2) :
    ∃ x, scalarCauchyRiemann lam x = 0 ∧
      valueL ℓ ℓ 2 x =ᵐ[stripMeasure] fun z ↦ (rexp (w z.1) : ℂ) := by
  obtain ⟨x, hx, hxv⟩ := exists_jetOperator_firstOrderJetCoeff_neg_smul_eq_zero
    stdComplexSymplecticForm_apply_ofComplexModule_eq_inner isLagrangian_span_one
    isLagrangian_span_one hlam hK hw hw2
    (Submodule.mem_span_singleton_self 1) (Submodule.mem_span_singleton_self 1)
  exact ⟨x, hx, hxv.trans (.of_forall fun z ↦ by simp)⟩

end TauCeti.StripSobolev
