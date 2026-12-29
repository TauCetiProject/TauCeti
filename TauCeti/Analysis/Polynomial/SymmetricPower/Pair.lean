/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RingTheory.Polynomial.SymmetricPower
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.RingTheory.Polynomial.SymmetricPower.Pair

/-!
# The derivative of the elementary symmetric coordinates of a pair

Along two functions `a` and `b`, the derivative of the elementary symmetric coordinates
`(a b, -(a + b))` of the pair `a x ::ₛ b x ::ₛ .nil` is `a' (b, -1) + b' (a, -1)`
(`Sym.hasFDerivAt_coeffEquiv_pair`, and `Sym.hasDerivAt_coeffEquiv_pair` for curves).

For two curves `a` and `b` in `ℂ`, the pairs with one point on each of them form a torus in
`Sym² ℂ`. Its tangent space at `{a s, b s}` is `TauCeti.pairTangentSpace a b s`, the real span of
`a'(s) (b s, -1)` and `b'(s) (a s, -1)` (`TauCeti.pairTangentSpace_eq_span`), which is a real plane
when the two points are distinct and the curves are immersed (`TauCeti.finrank_pairTangentSpace`).
-/

public section

noncomputable section

open Module

namespace Sym

variable {𝕜 K : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [IsAlgClosed K]
  [NormedAlgebra 𝕜 K]

/-- The derivative of the elementary symmetric coordinates of the pair `a x ::ₛ b x ::ₛ .nil`, for
two functions `a` and `b` with derivatives `a'` and `b'`, is `a' (b x, -1) + b' (a x, -1)`. -/
theorem hasFDerivAt_coeffEquiv_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a b : E → K} {a' b' : E →L[𝕜] K} {x : E} (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun x ↦ coeffEquiv K 2 (a x ::ₛ b x ::ₛ .nil))
      (a'.smulRight ![b x, -1] + b'.smulRight ![a x, -1]) x := by
  simp only [coeffEquiv_pair]
  refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine (ha.mul hb).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
      Pi.smul_apply, Matrix.cons_val_zero]
    ring
  · refine (ha.add hb).neg.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp only [add_apply, neg_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
      Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- The derivative of the elementary symmetric coordinates of the pair `a t ::ₛ b t ::ₛ .nil` along
two curves `a` and `b` with derivatives `a'` and `b'` is `a' (b t, -1) + b' (a t, -1)`. -/
theorem hasDerivAt_coeffEquiv_pair {a b : 𝕜 → K} {a' b' : K} {t : 𝕜} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t ↦ coeffEquiv K 2 (a t ::ₛ b t ::ₛ .nil))
      (a' • ![b t, -1] + b' • ![a t, -1]) t :=
  (hasFDerivAt_coeffEquiv_pair ha.hasFDerivAt hb.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

end Sym

namespace TauCeti

/-- The tangent space at the pair `{a s, b s}` of the torus of the pairs with one point on the curve
`a` and one point on the curve `b`, in the elementary symmetric coordinates of `Sym² ℂ`. When the
two points are distinct and the curves are immersed it is a real plane. -/
def pairTangentSpace (a b : ℝ → ℂ) (s : ℝ) : Submodule ℝ (Fin 2 → ℂ) :=
  (fderiv ℝ (fun p : ℝ × ℝ ↦ Sym.coeffEquiv ℂ 2 (a p.1 ::ₛ b p.2 ::ₛ .nil)) (s, s)).range

/-- `pairTangentSpace a b s` is the range of the derivative of the parametrization of the torus. -/
theorem pairTangentSpace_def (a b : ℝ → ℂ) (s : ℝ) : pairTangentSpace a b s =
    (fderiv ℝ (fun p : ℝ × ℝ ↦ Sym.coeffEquiv ℂ 2 (a p.1 ::ₛ b p.2 ::ₛ .nil)) (s, s)).range :=
  (rfl)

/-- The tangent space of the torus is spanned by the derivatives in the two points: for `a` and `b`
differentiable at `s`, it is the real span of `a'(s) (b s, -1)` and `b'(s) (a s, -1)`. -/
theorem pairTangentSpace_eq_span {a b : ℝ → ℂ} {s : ℝ} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b s) : pairTangentSpace a b s =
      Submodule.span ℝ {deriv a s • ![b s, -1], deriv b s • ![a s, -1]} := by
  have h₀ : HasFDerivAt (fun p : ℝ × ℝ ↦ a p.1) _ (s, s) :=
    ha.hasDerivAt.hasFDerivAt.comp (s, s) (f := Prod.fst) hasFDerivAt_fst
  have h₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ b p.2) _ (s, s) :=
    hb.hasDerivAt.hasFDerivAt.comp (s, s) (f := Prod.snd) hasFDerivAt_snd
  rw [pairTangentSpace, (Sym.hasFDerivAt_coeffEquiv_pair h₀ h₁).fderiv]
  ext x
  rw [Submodule.mem_span_pair]
  simp [Prod.exists, mul_assoc]

/-- The torus of the curves `a` and `b` is that of `b` and `a`. -/
theorem pairTangentSpace_comm (a b : ℝ → ℂ) (s : ℝ) :
    pairTangentSpace a b s = pairTangentSpace b a s := by
  have h : (fun p : ℝ × ℝ ↦ Sym.coeffEquiv ℂ 2 (b p.1 ::ₛ a p.2 ::ₛ .nil)) =
      (fun p : ℝ × ℝ ↦ Sym.coeffEquiv ℂ 2 (a p.1 ::ₛ b p.2 ::ₛ .nil)) ∘
        ContinuousLinearEquiv.prodComm ℝ ℝ ℝ := by
    funext p
    rw [Function.comp_apply, ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Sym.cons_swap]
  rw [pairTangentSpace, pairTangentSpace, h, ContinuousLinearEquiv.comp_right_fderiv]
  exact (LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toLinearEquiv)).symm

/-- When the two points are distinct and both curves are immersed, the tangent space of the torus is
a real plane. -/
theorem finrank_pairTangentSpace {a b : ℝ → ℂ} {s : ℝ} (hab : a s ≠ b s) (ha : deriv a s ≠ 0)
    (hb : deriv b s ≠ 0) : finrank ℝ (pairTangentSpace a b s) = 2 := by
  have hu : deriv a s • ![b s, -1] ≠ 0 := fun h ↦ ha (by simpa using congrFun h 1)
  have hw (c : ℝ) : c • deriv a s • ![b s, -1] ≠ deriv b s • ![a s, -1] := fun h ↦ by
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Complex.real_smul] at h₀ h₁
    have hc : deriv b s = c * deriv a s := by linear_combination h₁
    have key : (c * deriv a s) * (b s - a s) = 0 := by linear_combination h₀ + a s * h₁
    rcases mul_eq_zero.1 key with h | h
    · exact hb (hc.trans h)
    · exact hab (sub_eq_zero.1 h).symm
  rw [pairTangentSpace_eq_span (differentiableAt_of_deriv_ne_zero ha)
    (differentiableAt_of_deriv_ne_zero hb), finrank_span_set_eq_ncard (linearIndepOn_id_pair hu hw),
    Set.ncard_pair (by simpa using hw 1)]

end TauCeti
