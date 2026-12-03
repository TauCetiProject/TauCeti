/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.RealCoordinates
public import TauCeti.Analysis.Sobolev.Strip.WeakDeriv
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.Strip
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Regularity of `W^{1,p}` solutions of Cauchy–Riemann equations on the strip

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
`(s, t)` (`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`) gives its regularity. This
interior statement does not use the boundary conditions along `ℝ × {0}` and `ℝ × {1}`.

**Regularity up to the boundary.** For an inner product space `V`, let the boundary conditions be
cut out by isometric involutions: `R₀` fixes `F₀` and the values `w (s, 0)`, `R₁` fixes `F₁` and the
values `w (s, 1)`, and along each edge `A(z, u z)` anticommutes with the corresponding involution.
For `V = ℂⁿ` with conjugation and `A = i` on the edges these are the boundary conditions `ℝⁿ` of a
holomorphic strip. If `w`, `A` and `G` are of class `C^ℓ` up to the edges, then `u` is of class
`C^ℓ` on the closed strip `ℝ × [0, 1]`
(`TauCeti.StripSobolev.contDiffOn_Icc_add_continuousValueIccExtend_of_ae_eq_zero`). The jet
derivative is locally `Lᵖ` up to the edges (`TauCeti.StripSobolev.memLpLoc_jetDeriv`), so in the
complex coordinate `z = s + i t` the map `u` is a weak solution on the closed strip in the sense of
`TauCeti.IsWeakCauchyRiemannOn`
(`TauCeti.StripSobolev.isWeakCauchyRiemannOn_add_continuousValueIccExtend`), and the bootstrap at
totally real boundary conditions on both edges (`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_strip`)
applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.4
  (elliptic bootstrapping, Theorem B.4.1 and Remark B.4.3 at a totally real boundary) and
  Section 3.1, on the regularity of `W^{1,p}` solutions of the nonlinear Cauchy–Riemann equation
  for `p > 2`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F₀ F₁ : Submodule ℝ V}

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
  refine contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero hp
    (isOpen_univ.prod isOpen_Ioo |>.prod isOpen_univ) hA hG huc (fun _ hz ↦ ⟨hz, mem_univ _⟩)
    hDu hDuloc (ae_restrict_openStrip_of_ae_stripMeasure hA2) ?_
  filter_upwards [ae_restrict_openStrip_of_ae_stripMeasure h] with z hz
  rw [← hz]
  simp [Du, D, u, ξ, y, add_assoc]

/-! ### Regularity up to the boundary -/

/-- Almost-everywhere statements on the strip `ℝ × [0, 1]` hold almost everywhere on the closed
complex strip `{0 ≤ im z ≤ 1}`, read through `z ↦ (re z, im z)`. -/
private theorem ae_restrict_im_preimage_Icc {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂stripMeasure, P z) :
    ∀ᵐ z ∂volume.restrict (Complex.im ⁻¹' Icc 0 1), P (Complex.equivRealProdCLM z) := by
  have hpres := (Complex.coe_measurableEquivRealProd_eq_equivRealProdCLM ▸
    Complex.volume_preserving_equiv_real_prod).restrict_preimage
      (MeasurableSet.univ.prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  have hS : Complex.equivRealProdCLM ⁻¹' (univ ×ˢ Icc 0 1) = Complex.im ⁻¹' Icc 0 1 := by
    ext z
    simp
  exact hS ▸ hpres.quasiMeasurePreserving.ae h

/-- **`W^{1,p}` solutions on the strip are weak solutions up to the boundary.** Let `2 < p < ∞`, let
`w` be of class `C¹` on the closed strip `ℝ × [0, 1]`, and let `x = (ξ, ξ_s, ξ_t)` be in
`W^{1,p}_F(ℝ × [0, 1], V)`, with `ξ` its continuous representative. If `u = w + ξ` satisfies
`∂s w + ξ_s + A(z, u) (∂t w + ξ_t) + G(z, u) = 0` almost everywhere on the strip, then, in the
complex coordinate `z = s + i t`, `u` is a weak solution of `∂ₛu + A(z, u) ∂ₜu = -G(z, u)` on the
closed strip `{0 ≤ im z ≤ 1}`, in the sense of `TauCeti.IsWeakCauchyRiemannOn`: its weak
derivative is locally `Lᵖ` up to the two edges. -/
theorem isWeakCauchyRiemannOn_add_continuousValueIccExtend (hp : 2 < p) (hpt : p ≠ ∞)
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w (univ ×ˢ Icc 0 1))
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (x : W1p F₀ F₁ p)
    (h : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
        A z (w z + continuousValueIccExtend F₀ F₁ p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2) +
        G z (w z + continuousValueIccExtend F₀ F₁ p x z) = 0) :
    IsWeakCauchyRiemannOn p (Complex.im ⁻¹' Icc 0 1)
      (fun z ↦ A (Complex.equivRealProdCLM z)) (fun z v ↦ -G (Complex.equivRealProdCLM z) v)
      (fun z ↦ w (Complex.equivRealProdCLM z) +
        continuousValueIccExtend F₀ F₁ p x (Complex.equivRealProdCLM z)) := by
  set ξ := continuousValueIccExtend F₀ F₁ p x
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hint : interior S = univ ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_univ, interior_Icc]
  -- The weak derivative `Du = Dw + D` of `u` on the open strip, locally `Lᵖ` up to the edges.
  set y : Lp (V × V × V) p stripMeasure := x.val
  set D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (y z).2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (y z).2.2
  set Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] V := fun z ↦ fderivWithin ℝ w S z + D z
  have hfw (z) (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) : fderivWithin ℝ w S z = fderiv ℝ w z :=
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hint ▸ hz))
  have hDu : HasWeakFDerivOn volume ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ w z + ξ z) Du := by
    refine ((hw.mono (prod_mono subset_rfl Ioo_subset_Icc_self)).hasWeakFDerivOn_fderiv.add
      (hasWeakFDerivOn_continuousValueIccExtend hp hpt x)).congr_ae_deriv ?_
    filter_upwards [self_mem_ae_restrict (isOpen_univ.prod isOpen_Ioo).measurableSet] with z hz
    simp [Du, D, y, hfw z hz]
  have hDuloc : MemLpLoc p S Du := (hw.continuousOn_fderivWithin
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)) le_rfl).memLpLoc.add
      (memLpLoc_jetDeriv x)
  -- Read everything in the complex coordinate `z = s + i t`, through `e : ℂ ≃ ℝ × ℝ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have he (z : ℂ) : e z = (z.re, z.im) := rfl
  have hS' : Complex.im ⁻¹' Icc 0 1 = e ⁻¹' S := by ext z; simp [S, he]
  have hintS' : interior (e ⁻¹' S) = e ⁻¹' (univ ×ˢ Ioo 0 1) := by
    rw [← hint]
    exact (e.toHomeomorph.preimage_interior S).symm
  have huc : ContinuousOn (fun z ↦ w (e z) + ξ (e z)) (e ⁻¹' S) :=
    (hw.continuousOn.add ξ.continuous.continuousOn).comp e.continuous.continuousOn fun _ hz ↦ hz
  rw [hS']
  refine isWeakCauchyRiemannOn_iff.2 ⟨huc, huc.memLpLoc, fun z ↦ (Du (e z)).comp
    (e : ℂ →L[ℝ] ℝ × ℝ), hDu.comp_continuousLinearEquiv_of_isAddHaarMeasure e
      fun z hz ↦ ?_, ?_, ?_⟩
  · rw [TopologicalSpace.Opens.coe_interior, hintS'] at hz
    exact hz
  · exact ((e.memLpLoc_comp_right_iff volume volume).2 hDuloc).clm_comp
      ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip (e : ℂ →L[ℝ] ℝ × ℝ))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset
      (hS' ▸ ae_restrict_im_preimage_Icc h), self_mem_ae_restrict measurableSet_interior]
      with z hz hzi
    rw [hintS'] at hzi
    rw [← sub_eq_zero, sub_neg_eq_add, ← hz]
    simp only [Du, hfw _ hzi]
    simp [D, y, he, add_assoc]

end NormedSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F₀ F₁ : Submodule ℝ V}

/-- **`W^{1,p}` solutions of Cauchy–Riemann equations on the strip are regular up to the boundary.**
Let `V` be a finite-dimensional real inner product space, `2 < p < ∞` and `ℓ ≤ ∞`, and let `R₀`
and `R₁` be isometric involutions of `V` fixing `F₀` and `F₁` pointwise. Let `w` be of class `C^ℓ`
on the closed strip `ℝ × [0, 1]`, with `w (s, 0)` fixed by `R₀` and `w (s, 1)` fixed by `R₁`, and
let `A` and `G` be of class `C^ℓ` jointly in `(z, x)` for `z` in the closed strip. Let
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)` and `u = w + ξ`, with `ξ` its continuous
representative, satisfy `A(z, u z)² = -1` and the equation
`∂s w + ξ_s + A(z, u) (∂t w + ξ_t) + G(z, u) = 0` almost everywhere on the strip. If along the
edges `A((s, 0), u (s, 0))` anticommutes with `R₀` and `A((s, 1), u (s, 1))` with `R₁`, then `u`
is of class `C^ℓ` on the closed strip. -/
theorem contDiffOn_Icc_add_continuousValueIccExtend_of_ae_eq_zero (hp : 2 < p) (hpt : p ≠ ∞)
    {ℓ : ℕ∞} {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ ℓ w (univ ×ˢ Icc 0 1))
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ A y.1 y.2) ((univ ×ˢ Icc 0 1) ×ˢ univ))
    (hG : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ G y.1 y.2) ((univ ×ˢ Icc 0 1) ×ˢ univ))
    {R₀ R₁ : V ≃ₗᵢ[ℝ] V} (hR₀ : Function.Involutive R₀) (hR₁ : Function.Involutive R₁)
    (hF₀ : ∀ v ∈ F₀, R₀ v = v) (hF₁ : ∀ v ∈ F₁, R₁ v = v)
    (hw₀ : ∀ s, R₀ (w (s, 0)) = w (s, 0)) (hw₁ : ∀ s, R₁ (w (s, 1)) = w (s, 1))
    (x : W1p F₀ F₁ p)
    (hAR₀ : ∀ s v, R₀ (A (s, 0) (w (s, 0) + continuousValueIccExtend F₀ F₁ p x (s, 0)) v) =
      -A (s, 0) (w (s, 0) + continuousValueIccExtend F₀ F₁ p x (s, 0)) (R₀ v))
    (hAR₁ : ∀ s v, R₁ (A (s, 1) (w (s, 1) + continuousValueIccExtend F₀ F₁ p x (s, 1)) v) =
      -A (s, 1) (w (s, 1) + continuousValueIccExtend F₀ F₁ p x (s, 1)) (R₁ v))
    (hA2 : ∀ᵐ z ∂stripMeasure, A z (w z + continuousValueIccExtend F₀ F₁ p x z) *
      A z (w z + continuousValueIccExtend F₀ F₁ p x z) = -1)
    (h : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p stripMeasure) z).2.1 +
        A z (w z + continuousValueIccExtend F₀ F₁ p x z)
          (fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p stripMeasure) z).2.2) +
        G z (w z + continuousValueIccExtend F₀ F₁ p x z) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValueIccExtend F₀ F₁ p x z) (univ ×ˢ Icc 0 1) := by
  set ξ := continuousValueIccExtend F₀ F₁ p x
  -- For `ℓ = 0` the claim is the continuity of `u`.
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · exact contDiffOn_zero.2 (hw.continuousOn.add ξ.continuous.continuousOn)
  have hw1 : ContDiffOn ℝ 1 w (univ ×ˢ Icc 0 1) :=
    hw.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hℓ)
  -- The boundary values of `ξ` lie in `F₀` and `F₁`, so `u` satisfies the boundary conditions.
  have hξ₀ (s : ℝ) : ξ (s, 0) ∈ F₀ := by
    have h0 := continuousValueIccExtend_apply_coe x (s, 0)
    rw [Set.Icc.coe_zero] at h0
    exact h0 ▸ continuousValue_apply_zero_mem hp hpt
      (Submodule.isClosed_of_finiteDimensional F₀) x s
  have hξ₁ (s : ℝ) : ξ (s, 1) ∈ F₁ := by
    have h1 := continuousValueIccExtend_apply_coe x (s, 1)
    rw [Set.Icc.coe_one] at h1
    exact h1 ▸ continuousValue_apply_one_mem hp hpt
      (Submodule.isClosed_of_finiteDimensional F₁) x s
  -- In the complex coordinate `z = s + i t`, `u` is a weak solution on the closed strip.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have he (z : ℂ) : e z = (z.re, z.im) := rfl
  have hS : ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) ∩ Complex.im ⁻¹' Icc 0 1 =
      Complex.im ⁻¹' Icc 0 1 := by simp
  set m : ℂ × V → (ℝ × ℝ) × V := fun y ↦ (e y.1, y.2)
  have hm : ContDiff ℝ ℓ m := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo m (univ ∩ {y | y.1.im ∈ Icc 0 1}) ((univ ×ˢ Icc 0 1) ×ˢ univ) :=
    fun y hy ↦ by simpa [m, he] using hy.2
  have hreg := contDiffOn_of_isWeakCauchyRiemannOn_strip (Ω := ⊤) (W := univ) (R₀ := R₀)
    (R₁ := R₁) hp isOpen_univ (hA.comp hm.contDiffOn hmaps) ((hG.comp hm.contDiffOn hmaps).neg)
    (fun _ _ ↦ mem_univ _) (hS ▸ ae_restrict_im_preimage_Icc hA2) hR₀ (fun s _ ↦ ?_)
    (fun s _ v ↦ ?_) hR₁ (fun s _ ↦ ?_) (fun s _ v ↦ ?_)
    (hS ▸ isWeakCauchyRiemannOn_add_continuousValueIccExtend hp hpt hw1 x h)
  · have h' := (hS ▸ hreg).comp e.symm.contDiff.contDiffOn (s := univ ×ˢ Icc 0 1)
      fun z hz ↦ by simpa [e, Complex.equivRealProdCLM_symm_apply] using hz.2
    exact h'.congr fun z _ ↦ by simp [e]
  · simp [map_add, hw₀, hF₀ _ (hξ₀ s)]
  · simpa [he] using hAR₀ s v
  · simp [map_add, hw₁, hF₁ _ (hξ₁ s)]
  · simpa [he] using hAR₁ s v

end InnerProductSpace

end TauCeti.StripSobolev
