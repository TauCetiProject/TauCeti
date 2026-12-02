/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.RealCoordinates
public import TauCeti.Analysis.Sobolev.Strip.WeakDeriv

/-!
# Interior regularity of `W^{1,p}` solutions of Cauchy–Riemann equations on the strip

Let `V` be a finite-dimensional real normed space, `F₀` and `F₁` subspaces of `V`, `2 < p < ∞` and
`ℓ ≤ ∞`. Consider a quasilinear first-order equation on the strip `ℝ × [0, 1]`,

`∂s u + A(z, u) ∂t u + G(z, u) = 0`,

with coefficients `A : ℝ × ℝ → V → End V` and `G : ℝ × ℝ → V → V` of class `C^ℓ` jointly in
`(z, x)` over the open strip `ℝ × (0, 1)`, and with `A(z, u z)² = -1`, such as the Floer equation
`∂s u + J(u) (∂t u - X_H(u)) = 0` of Lagrangian Floer homology, where `A = J` and `G = -J X_H`. Its
solutions near a reference map `w` are sought in the form `u = w + ξ` with an increment
`x = (ξ, ξ_s, ξ_t)` in the Sobolev space `W^{1,p}_F(ℝ × [0, 1], V)` with boundary values in `F₀`
and `F₁` (`TauCeti.StripSobolev.W1p`), whose value `ξ` is continuous by the Sobolev embedding
(`TauCeti.StripSobolev.continuousValueIccExtend`). Such a `u` is a solution when

`∂s w + ξ_s + A(z, u) (∂t w + ξ_t) + G(z, u) = 0`

almost everywhere on the strip. This file shows that every such solution is of class `C^ℓ` on the
open strip (`TauCeti.StripSobolev.contDiffOn_add_continuousValueIccExtend_of_ae_eq_zero`), and
smooth there when the data are.

The jet components `ξ_s` and `ξ_t` are the weak partial derivatives of `ξ` on the open strip, and
locally in `Lᵖ` there (`TauCeti.StripSobolev.hasWeakFDerivOn_continuousValueIccExtend`,
`TauCeti.StripSobolev.memW1pLoc_continuousValueIccExtend`). So `u` is a continuous weak solution
of the equation on the open strip, and interior elliptic bootstrapping in the real coordinates
`(s, t)` (`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`) gives its regularity. This is
interior regularity only: the totally real boundary conditions along `ℝ × {0}` and `ℝ × {1}` are
not used, and regularity up to the boundary is not claimed.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.4
  (elliptic bootstrapping) and Section 3.1, on the regularity of `W^{1,p}` solutions of the
  nonlinear Cauchy–Riemann equation for `p > 2`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F₀ F₁ : Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{1,p}` solutions of Cauchy–Riemann equations on the strip are regular in the interior.**
Let `2 < p < ∞` and `ℓ ≤ ∞`, let `w` be of class `C^ℓ` on the open strip `ℝ × (0, 1)`, and let
`A` and `G` be of class `C^ℓ` jointly in `(z, x)` for `z` in the open strip. If
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)` and `u = w + ξ`, with `ξ` its continuous
representative, satisfies `A(z, u z)² = -1` and the equation
`∂s w + ξ_s + A(z, u) (∂t w + ξ_t) + G(z, u) = 0` almost everywhere on the strip, then `u` is of
class `C^ℓ` on the open strip. -/
theorem contDiffOn_add_continuousValueIccExtend_of_ae_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    {ℓ : ℕ∞} {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ ℓ w (univ ×ˢ Ioo 0 1))
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ A y.1 y.2) ((univ ×ˢ Ioo 0 1) ×ˢ univ))
    (hG : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ G y.1 y.2) ((univ ×ˢ Ioo 0 1) ×ˢ univ))
    (x : W1p F₀ F₁ p)
    (hA2 : ∀ᵐ z ∂stripMeasure, A z (w z + continuousValueIccExtend F₀ F₁ p x z) *
      A z (w z + continuousValueIccExtend F₀ F₁ p x z) = -1)
    (h : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
        A z (w z + continuousValueIccExtend F₀ F₁ p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2) +
        G z (w z + continuousValueIccExtend F₀ F₁ p x z) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValueIccExtend F₀ F₁ p x z) (univ ×ˢ Ioo 0 1) := by
  -- For `ℓ = 0` the claim is the continuity of `u`.
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · exact contDiffOn_zero.2
      (hw.continuousOn.add (continuousValueIccExtend F₀ F₁ p x).continuous.continuousOn)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  set Ω : TopologicalSpace.Opens (ℝ × ℝ) := ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
  set ξ := continuousValueIccExtend F₀ F₁ p x
  set y : Lp (V × V × V) p stripMeasure := x.val
  set u : ℝ × ℝ → V := fun z ↦ w z + ξ z
  have hw1 : ContDiffOn ℝ 1 w Ω := hw.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hℓ)
  have huc : ContinuousOn u Ω := hw1.continuousOn.add ξ.continuous.continuousOn
  -- The weak derivative of `u` on the open strip is `Dw + D`, locally in `Lᵖ`, where
  -- `D z = ds ⊗ ξ_s z + dt ⊗ ξ_t z` is the weak derivative of `ξ`.
  set D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (y z).2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (y z).2.2
  have hD : HasWeakFDerivOn volume Ω ξ D := hasWeakFDerivOn_continuousValueIccExtend hp hpt x
  set Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] V := fun z ↦ fderiv ℝ w z + D z
  have hDu : HasWeakFDerivOn volume Ω u Du := hw1.hasWeakFDerivOn_fderiv.add hD
  have hDuloc : MemLpLoc p Ω Du :=
    (hw1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).memLpLoc.add
      ((memW1pLoc_continuousValueIccExtend hp hpt x).memLpLoc_of_hasWeakFDerivOn hD)
  -- The open strip carries the strip measure, so both equations hold almost everywhere on it.
  have hΩ {P : ℝ × ℝ → Prop} (hP : ∀ᵐ z ∂stripMeasure, P z) :
      ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)), P z :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Icc_self) hP
  refine contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero hp hA hG huc hDu hDuloc (hΩ hA2) ?_
  filter_upwards [hΩ h] with z hz
  rw [← hz]
  simp [Du, D, u, ξ, y, add_assoc]

end TauCeti.StripSobolev
