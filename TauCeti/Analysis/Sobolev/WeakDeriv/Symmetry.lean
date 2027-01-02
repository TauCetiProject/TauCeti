/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Weak derivatives commute

Let `u` have weak derivatives `u₁` in the direction `v` and `u₂` in the direction `w` on an open
set `Ω`. If `u₁` has a weak derivative `u₁₂` in the direction `w`, then `u₂` has the same weak
derivative `u₁₂` in the direction `v`: the mixed weak derivatives `∂_w ∂_v u` and `∂_v ∂_w u`
agree as soon as one of them exists. No regularity beyond the existence of the three weak
derivatives is assumed.

The proof moves both derivatives onto the test function and uses that directional derivatives of
test functions commute (`TestFunction.lineDerivOp_comm`).

For vector-valued test functions paired through an inner product, the same computation shows that
the first weak derivatives of a single function already satisfy the symmetry of mixed partials in
the sense of distributions: `∫ ⟪∂_w φ, ∂_v u⟫ = ∫ ⟪∂_v φ, ∂_w u⟫`, with no second weak derivative
assumed.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.comm`: weak derivatives in two directions commute.
* `TauCeti.HasWeakFDerivOn.ae_flip_eq`: a second weak Fréchet derivative is almost everywhere a
  symmetric bilinear map.
* `TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_comm` and
  `TauCeti.HasWeakLineDerivOn.integral_inner_lineDeriv_comm`: the distributional symmetry of mixed
  partials, tested against real and against vector-valued test functions.
-/

public section

namespace TauCeti

open LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}
  {u u₁ u₂ u₁₂ : E → F} {v w : E}

/-- **Mixed partials of a weakly differentiable function are symmetric as distributions.** If `u`
has weak derivatives `u₁ = ∂_v u` and `u₂ = ∂_w u` on `Ω`, then `∫ ∂_w φ • u₁ = ∫ ∂_v φ • u₂` for
every `φ ∈ 𝓓(Ω, ℝ)`: both sides are `-∫ ∂_v ∂_w φ • u`. No second weak derivative of `u` is
assumed. -/
theorem HasWeakLineDerivOn.integral_lineDeriv_smul_comm (h₁ : HasWeakLineDerivOn μ Ω u u₁ v)
    (h₂ : HasWeakLineDerivOn μ Ω u u₂ w) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x w • u₁ x ∂μ =
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u₂ x ∂μ := by
  have e₁ := h₁.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{w} φ)
  have e₂ := h₂.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{v} φ)
  simp only [TestFunction.lineDeriv_lineDerivOp_comm φ w v] at e₁
  simpa only [TestFunction.lineDerivOp_apply, neg_inj] using e₁.symm.trans e₂

/-- **Weak derivatives commute.** If `u` has weak derivatives `u₁ = ∂_v u` and `u₂ = ∂_w u` on
`Ω`, and `u₁` has a weak derivative `u₁₂ = ∂_w ∂_v u`, then `u₁₂` is also a weak derivative of
`u₂` in the direction `v`, that is, `∂_v ∂_w u = ∂_w ∂_v u`. -/
theorem HasWeakLineDerivOn.comm (h₁ : HasWeakLineDerivOn μ Ω u u₁ v)
    (h₁₂ : HasWeakLineDerivOn μ Ω u₁ u₁₂ w) (h₂ : HasWeakLineDerivOn μ Ω u u₂ w) :
    HasWeakLineDerivOn μ Ω u₂ u₁₂ v := by
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨h₁.completeSpace, h₂.locallyIntegrableOn_deriv, h₁₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  rw [← h₁.integral_lineDeriv_smul_comm h₂ φ,
    h₁₂.integral_lineDeriv_smul_eq_neg_integral_smul φ]

/-- **Second weak derivatives are symmetric.** If `u` has a weak derivative `U` on `Ω` and `U` has
a weak derivative `V`, then for almost every `x ∈ Ω` the bilinear map `V x` is symmetric:
`V x v w = V x w v` for all `v` and `w`. -/
theorem HasWeakFDerivOn.ae_flip_eq [FiniteDimensional ℝ E] [BorelSpace E] {U : E → E →L[ℝ] F}
    {V : E → E →L[ℝ] E →L[ℝ] F} (hu : HasWeakFDerivOn μ Ω u U) (hU : HasWeakFDerivOn μ Ω U V) :
    ∀ᵐ x ∂μ.restrict Ω, (V x).flip = V x := by
  have := hu.completeSpace
  have hcomm (v w : E) : (fun x ↦ V x w v) =ᵐ[μ.restrict Ω] fun x ↦ V x v w :=
    ((hu.hasWeakLineDerivOn v).comm
      ((hU.clm_comp (ContinuousLinearMap.apply ℝ F v)).hasWeakLineDerivOn w)
      (hu.hasWeakLineDerivOn w)).ae_eq
      ((hU.clm_comp (ContinuousLinearMap.apply ℝ F w)).hasWeakLineDerivOn v)
  let b := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hcomm (b i) (b j)] with x hx
  refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
  refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
  simpa using (hx j i).symm

section Inner

open scoped InnerProductSpace

variable [OpensMeasurableSpace E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {f f₁ f₂ : E → V}

/-- **Mixed partials of a weakly differentiable function are symmetric as distributions.** If `f`
has weak derivatives `f₁ = ∂_v f` and `f₂ = ∂_w f` on `Ω`, then
`∫ ⟪∂_w φ, f₁⟫ = ∫ ⟪∂_v φ, f₂⟫` for every `φ ∈ 𝓓(Ω, V)`: both sides are `-∫ ⟪∂_v ∂_w φ, f⟫`.
No second weak derivative of `f` is assumed. -/
theorem HasWeakLineDerivOn.integral_inner_lineDeriv_comm (h₁ : HasWeakLineDerivOn μ Ω f f₁ v)
    (h₂ : HasWeakLineDerivOn μ Ω f f₂ w) (φ : 𝓓(Ω, V)) :
    ∫ x, ⟪lineDeriv ℝ (φ : E → V) x w, f₁ x⟫_ℝ ∂μ =
      ∫ x, ⟪lineDeriv ℝ (φ : E → V) x v, f₂ x⟫_ℝ ∂μ := by
  have e₁ := h₁.integral_inner_lineDeriv_eq_neg (∂_{w} φ)
  have e₂ := h₂.integral_inner_lineDeriv_eq_neg (∂_{v} φ)
  simp only [TestFunction.lineDeriv_lineDerivOp_comm φ w v] at e₁
  simpa only [TestFunction.lineDerivOp_apply, neg_inj] using e₁.symm.trans e₂

end Inner

end TauCeti
