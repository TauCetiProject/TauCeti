/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Support

/-!
# The divergence of a field that jumps across a moving curve

On space-time `ℝ × ℝ`, time first, let `x = s(t)` be a `C¹` curve and let a pair of fields
`(A, B)` equal `(aL, bL)` to the left of the curve and `(aR, bR)` on and to its right. When the four
fields are `C¹` on an open set `W` and `φ` is a `C¹` test function with compact support in `W`,
integration by parts on each side gives

`∫∫ (A ∂ₜφ + B ∂ₓφ) = ∫ ((bL - bR) - s' (aL - aR)) φ(t, s t) dt`
`  - ∫∫_{x < s t} (∂ₜaL + ∂ₓbL) φ - ∫∫_{x > s t} (∂ₜaR + ∂ₓbR) φ`,

with the traces of the four fields taken on the curve. The curve term is the jump of the normal
component of `(A, B)` against the conormal `(s'(t), -1)`. This is the computation behind the
Rankine–Hugoniot condition for a conservation law `∂ₜu + ∂ₓf(u) = 0`, with `a = u` and
`b = f(u)`, and behind the entropy conditions across a shock, with `a = η(u)` and `b = q(u)`.

The space derivative is integrated slice by slice with the fundamental theorem of calculus. The
time derivative is integrated after the shear `(t, y) ↦ (t, y + s t)`, which straightens the
curve to `y = 0`: along it, `∂ₜ` becomes `∂ₜ + s'(t) ∂ₓ`, and the time integral of a time
derivative vanishes.

## Main statements

* `TauCeti.integral_integral_fderiv_mul_piecewise_eq`: the identity above.
* `TauCeti.integral_integral_fderiv_mul_eq_neg`: without a curve, integration by parts
  `∫∫ (a ∂ₜφ + b ∂ₓφ) = -∫ (∂ₜa + ∂ₓb) φ` for `a`, `b` that are `C¹` on `W`.

## Provenance

Adapted from
`PDE.Hyperbolic.ConservationLaw.Scalar.Shock.integral_profile_divergence_of_bulk_eq_zero` and
`PDE.Hyperbolic.ConservationLaw.Scalar.Shock.integral_rightRegion_fderiv` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/ConservationLaw/Scalar/Shock/Jump.lean` and `Shock/Interface.lean`, Apache-2.0.
The fields here need only be `C¹` on an open set containing the support of the test function,
the bulk residuals are kept instead of being assumed to vanish, and the shear is done slice by
slice rather than by a change of variables on the plane.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.4.1(a), equations (8)–(9).
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace TauCeti

variable {s : ℝ → ℝ} {g : ℝ × ℝ → ℝ}

/-! ### Integrability and slices -/

/-- A function on the plane is compactly supported if it vanishes wherever the shear
`(t, y) ↦ (t, y + s t)` leaves the topological support of a compactly supported `g`. -/
private theorem hasCompactSupport_of_shear (hs : Continuous s) (hgc : HasCompactSupport g)
    {F : ℝ × ℝ → ℝ} (hF : ∀ p : ℝ × ℝ, (p.1, p.2 + s p.1) ∉ tsupport g → F p = 0) :
    HasCompactSupport F :=
  HasCompactSupport.intro (hgc.isCompact.image (f := fun q : ℝ × ℝ ↦ (q.1, q.2 - s q.1))
    (by fun_prop)) fun p hp ↦ hF p fun h ↦ hp ⟨_, h, by simp⟩

/-- A continuous compactly supported function on the plane is integrable for the product
measure. -/
private theorem integrable_prod_of_hasCompactSupport {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) : Integrable F ((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact hF.integrable_of_hasCompactSupport hFc

/-- Every space slice of a continuous compactly supported function on the plane is
integrable. -/
private theorem integrable_slice {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (t : ℝ) : Integrable fun x ↦ F (t, x) :=
  (hF.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (hFc.comp_prodMk_right t)

/-- Every time slice of a continuous compactly supported function on the plane is
integrable. -/
private theorem integrable_slice' {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (y : ℝ) : Integrable fun t ↦ F (t, y) :=
  (hF.comp (Continuous.prodMk_left y)).integrable_of_hasCompactSupport (hFc.comp_prodMk_left y)

/-- Integrating a continuous compactly supported function over a fixed set of space slices gives
an integrable function of time. -/
private theorem integrable_integral_restrict {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (S : Set ℝ) : Integrable fun t ↦ ∫ y in S, F (t, y) :=
  ((integrable_prod_of_hasCompactSupport hF hFc).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left

/-- Integrating a continuous compactly supported function over the space slice `x ≤ s t` gives an
integrable function of time. -/
private theorem integrable_integral_Iic {F : ℝ × ℝ → ℝ} (hs : Continuous s) (hF : Continuous F)
    (hFc : HasCompactSupport F) : Integrable fun t ↦ ∫ x in Iic (s t), F (t, x) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ s p.1} :=
    measurableSet_le measurable_snd (hs.measurable.comp measurable_fst)
  refine ((integrable_prod_of_hasCompactSupport hF hFc).indicator hm).integral_prod_left.congr
    (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Iic]
  congr 1 with x

/-- Integrating a continuous compactly supported function over the space slice `x > s t` gives an
integrable function of time. -/
private theorem integrable_integral_Ioi {F : ℝ × ℝ → ℝ} (hs : Continuous s) (hF : Continuous F)
    (hFc : HasCompactSupport F) : Integrable fun t ↦ ∫ x in Ioi (s t), F (t, x) := by
  have hm : MeasurableSet {p : ℝ × ℝ | s p.1 < p.2} :=
    measurableSet_lt (hs.measurable.comp measurable_fst) measurable_snd
  refine ((integrable_prod_of_hasCompactSupport hF hFc).indicator hm).integral_prod_left.congr
    (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  congr 1 with x

/-- Translating a half-line integral to start at `0`. -/
private theorem setIntegral_Ioi_eq_comp_add (F : ℝ → ℝ) (c : ℝ) :
    ∫ x in Ioi c, F x = ∫ y in Ioi 0, F (y + c) := by
  rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) F, preimage_add_const_Ioi, sub_self]

/-- Translating a half-line integral to end at `0`. -/
private theorem setIntegral_Iic_eq_comp_add (F : ℝ → ℝ) (c : ℝ) :
    ∫ x in Iic c, F x = ∫ y in Iic 0, F (y + c) := by
  rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
    (measurableEmbedding_addRight c) F, preimage_add_const_Iic, sub_self]

/-! ### The space derivative -/

/-- The fundamental theorem of calculus on the space slice `x > c`. -/
private theorem integral_Ioi_fderiv_snd (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (t c : ℝ) : ∫ x in Ioi c, fderiv ℝ g (t, x) (0, 1) = -g (t, c) := by
  simp_rw [← (hasDerivAt_slice_right (hg.differentiable one_ne_zero (t, _))).deriv]
  exact (hgc.comp_prodMk_right t).integral_Ioi_deriv_eq (hg.comp (contDiff_prodMk_right t)) c

/-- The fundamental theorem of calculus on the space slice `x ≤ c`. -/
private theorem integral_Iic_fderiv_snd (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (t c : ℝ) : ∫ x in Iic c, fderiv ℝ g (t, x) (0, 1) = g (t, c) := by
  simp_rw [← (hasDerivAt_slice_right (hg.differentiable one_ne_zero (t, _))).deriv]
  exact (hgc.comp_prodMk_right t).integral_Iic_deriv_eq (hg.comp (contDiff_prodMk_right t)) c

/-! ### The time derivative, after straightening the curve -/

/-- After the shear `(t, y) ↦ (t, y + s t)`, the time derivative of `g` integrated over a fixed
set of `y` and then over all times is minus the integral of `s'(t)` times the space derivative:
the time derivative of `t ↦ g (t, y + s t)` is `∂ₜg + s'(t) ∂ₓg`, and its time integral
vanishes. -/
private theorem integral_integral_fderiv_fst_comp_shear (hs : ContDiff ℝ 1 s)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (S : Set ℝ) :
    ∫ t, ∫ y in S, fderiv ℝ g (t, y + s t) (1, 0) =
      -∫ t, deriv s t * ∫ y in S, fderiv ℝ g (t, y + s t) (0, 1) := by
  have hsc := hs.continuous
  have := hs.continuous_deriv le_rfl
  have := hg.continuous_fderiv one_ne_zero
  -- `D` is the time derivative of `t ↦ g (t, y + s t)`.
  set D : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g (p.1, p.2 + s p.1) (1, deriv s p.1)
  have hDc : Continuous D := by fun_prop
  have hDs : HasCompactSupport D :=
    hasCompactSupport_of_shear hsc hgc fun p hp ↦ by simp [D, fderiv_of_notMem_tsupport ℝ hp]
  have hzero (y : ℝ) : ∫ t, D (t, y) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t ↦ g (t, y + s t))
      (fun t ↦ (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk ((hs.differentiable one_ne_zero t).hasDerivAt.const_add y)))
      (integrable_slice' hDc hDs y) ?_
    exact (hg.continuous.comp (by fun_prop : Continuous fun t ↦ (t, y + s t)))
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_of_shear (F := fun p ↦
        g (p.1, p.2 + s p.1)) hsc hgc fun p hp ↦ image_eq_zero_of_notMem_tsupport hp)
        |>.comp_prodMk_left y)
  -- The space derivative after the shear, and `s'(t)` times it.
  set K : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ g (p.1, p.2 + s p.1) (0, 1)
  have hKc : Continuous K := by fun_prop
  have hKs : HasCompactSupport K :=
    hasCompactSupport_of_shear hsc hgc fun p hp ↦ by simp [K, fderiv_of_notMem_tsupport ℝ hp]
  have hslice (t : ℝ) : ∫ y in S, fderiv ℝ g (t, y + s t) (1, 0) =
      (∫ y in S, D (t, y)) - deriv s t * ∫ y in S, K (t, y) := by
    rw [← integral_const_mul, ← integral_sub (integrable_slice hDc hDs t).integrableOn
      ((integrable_slice hKc hKs t).const_mul _).integrableOn]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hv : ((1 : ℝ), deriv s t) = ((1 : ℝ), (0 : ℝ)) + deriv s t • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    simp only [D, K, hv, map_add, map_smul, smul_eq_mul]
    ring
  have hDK : Integrable fun t ↦ deriv s t * ∫ y in S, K (t, y) := by
    simp_rw [← integral_const_mul]
    exact integrable_integral_restrict (F := fun p ↦ deriv s p.1 * K p) (by fun_prop)
      hKs.mul_left S
  have hswap : ∫ t, ∫ y in S, D (t, y) = 0 := by
    rw [integral_integral_swap ((integrable_prod_of_hasCompactSupport hDc hDs).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))]
    simp [hzero]
  simp_rw [hslice]
  rw [integral_sub (integrable_integral_restrict hDc hDs S) hDK, hswap, zero_sub]

/-- The time derivative integrated to the right of the curve is the trace on the curve weighted by
the speed: `∫ₜ ∫_{x > s t} ∂ₜg = ∫ₜ s'(t) g(t, s t)`. -/
private theorem integral_integral_Ioi_fderiv_fst (hs : ContDiff ℝ 1 s) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ t, ∫ x in Ioi (s t), fderiv ℝ g (t, x) (1, 0) = ∫ t, deriv s t * g (t, s t) := by
  have htr (t : ℝ) (v : ℝ × ℝ) := setIntegral_Ioi_eq_comp_add (fun x ↦ fderiv ℝ g (t, x) v) (s t)
  simp_rw [htr, integral_integral_fderiv_fst_comp_shear hs hg hgc, ← htr,
    integral_Ioi_fderiv_snd hg hgc, ← integral_neg]
  simp

/-- The time derivative integrated to the left of the curve:
`∫ₜ ∫_{x ≤ s t} ∂ₜg = -∫ₜ s'(t) g(t, s t)`. -/
private theorem integral_integral_Iic_fderiv_fst (hs : ContDiff ℝ 1 s) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ t, ∫ x in Iic (s t), fderiv ℝ g (t, x) (1, 0) = -∫ t, deriv s t * g (t, s t) := by
  have htr (t : ℝ) (v : ℝ × ℝ) := setIntegral_Iic_eq_comp_add (fun x ↦ fderiv ℝ g (t, x) v) (s t)
  simp_rw [htr, integral_integral_fderiv_fst_comp_shear hs hg hgc, ← htr,
    integral_Iic_fderiv_snd hg hgc]

/-! ### Products with a test function -/

section Products

variable {W : Set (ℝ × ℝ)} {a b φ : ℝ × ℝ → ℝ}

/-- A function vanishing at the points of the curve outside the support of a compactly supported
`φ` is compactly supported. -/
private theorem hasCompactSupport_of_graph (hφc : HasCompactSupport φ) {F : ℝ → ℝ}
    (hF : ∀ t, (t, s t) ∉ tsupport φ → F t = 0) : HasCompactSupport F :=
  HasCompactSupport.intro (hφc.isCompact.image continuous_fst) fun t ht ↦
    hF t fun h ↦ ht ⟨_, h, rfl⟩

/-- A field `C¹` on `W`, times a `C¹` function with support in `W`, is `C¹`. -/
private theorem contDiff_mul_of_tsupport_subset (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a W)
    (hφ : ContDiff ℝ 1 φ) (hφW : tsupport φ ⊆ W) : ContDiff ℝ 1 fun q ↦ a q * φ q := by
  simpa using (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right ha hφ.contDiffOn hW
    hφW

/-- The product rule for a field differentiable on `W` and a differentiable function with
support in `W`; it holds everywhere, both sides vanishing off `W`. -/
private theorem fderiv_mul_apply (hW : IsOpen W) (ha : DifferentiableOn ℝ a W)
    (hφ : Differentiable ℝ φ) (hφW : tsupport φ ⊆ W) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ a q * φ q) p v = a p * fderiv ℝ φ p v + fderiv ℝ a p v * φ p := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).fderiv_of_tsupport_subset_right ha hφ hW hφW p
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h]
  simp

/-- A function continuous on `W`, times a continuous function with support in `W`, is
continuous. -/
private theorem continuous_mul_of_tsupport_subset {r ψ : ℝ × ℝ → ℝ} (hr : ContinuousOn r W)
    (hψ : Continuous ψ) (hψW : tsupport ψ ⊆ W) : Continuous fun q ↦ ψ q * r q := by
  simpa [mul_comm] using hψ.smul_of_continuousOn_of_tsupport_subset hψW hr

/-- The partial derivative `v` of a `C¹` field on the open set `W` is continuous on `W`. -/
private theorem continuousOn_fderiv_apply (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a W)
    (v : ℝ × ℝ) : ContinuousOn (fun q ↦ fderiv ℝ a q v) W :=
  (ha.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const

/-- The topological support of a partial derivative of `φ` lies in that of `φ`. -/
private theorem tsupport_fderiv_apply_subset (v : ℝ × ℝ) :
    tsupport (fun q ↦ fderiv ℝ φ q v) ⊆ tsupport φ :=
  (tsupport_comp_subset (g := fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v) (by simp) (fderiv ℝ φ)).trans
    (tsupport_fderiv_subset ℝ)

/-- A partial derivative of a `C¹` function with compact support is continuous with compact
support. -/
private theorem continuous_fderiv_apply (hφ : ContDiff ℝ 1 φ) (v : ℝ × ℝ) :
    Continuous fun q ↦ fderiv ℝ φ q v :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The weak integrand of `(a, b)` against `φ` is continuous. -/
private theorem continuous_weakIntegrand (ha : ContinuousOn a W) (hb : ContinuousOn b W)
    (hφ : ContDiff ℝ 1 φ) (hφW : tsupport φ ⊆ W) :
    Continuous fun q ↦ fderiv ℝ φ q (1, 0) * a q + fderiv ℝ φ q (0, 1) * b q :=
  (continuous_mul_of_tsupport_subset ha (continuous_fderiv_apply hφ _)
      ((tsupport_fderiv_apply_subset _).trans hφW)).add
    (continuous_mul_of_tsupport_subset hb (continuous_fderiv_apply hφ _)
      ((tsupport_fderiv_apply_subset _).trans hφW))

/-- The weak integrand of `(a, b)` against `φ` has compact support. -/
private theorem hasCompactSupport_weakIntegrand (hφc : HasCompactSupport φ) :
    HasCompactSupport fun q ↦ fderiv ℝ φ q (1, 0) * a q + fderiv ℝ φ q (0, 1) * b q :=
  ((hφc.fderiv_apply ℝ _).mul_right).add (hφc.fderiv_apply ℝ _).mul_right

/-- The residual `(∂ₜa + ∂ₓb) φ` is continuous. -/
private theorem continuous_residual_mul (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a W)
    (hb : ContDiffOn ℝ 1 b W) (hφ : ContDiff ℝ 1 φ) (hφW : tsupport φ ⊆ W) :
    Continuous fun q ↦ (fderiv ℝ a q (1, 0) + fderiv ℝ b q (0, 1)) * φ q := by
  simpa [mul_comm] using continuous_mul_of_tsupport_subset ((continuousOn_fderiv_apply hW ha
    _).add (continuousOn_fderiv_apply hW hb _)) hφ.continuous hφW

/-- On a set of space slices, the weak integrand of `(a, b)` against `φ` is a time derivative plus
a space derivative minus the residual `(∂ₜa + ∂ₓb) φ`. -/
private theorem setIntegral_weakIntegrand (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a W)
    (hb : ContDiffOn ℝ 1 b W) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) (t : ℝ) (T : Set ℝ) :
    ∫ x in T, (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ x in T, fderiv ℝ (fun q ↦ a q * φ q) (t, x) (1, 0)) +
        (∫ x in T, fderiv ℝ (fun q ↦ b q * φ q) (t, x) (0, 1)) -
        ∫ x in T, (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have h₁ := (integrable_slice (continuous_fderiv_apply
    (contDiff_mul_of_tsupport_subset hW ha hφ hφW) (1, 0))
      (hφc.mul_left.fderiv_apply ℝ _) t).integrableOn (s := T)
  have h₂ := (integrable_slice (continuous_fderiv_apply
    (contDiff_mul_of_tsupport_subset hW hb hφ hφW) (0, 1))
      (hφc.mul_left.fderiv_apply ℝ _) t).integrableOn (s := T)
  have h₃ := (integrable_slice (continuous_residual_mul hW ha hb hφ hφW) hφc.mul_left
    t).integrableOn (s := T)
  rw [← integral_add h₁ h₂, ← integral_sub (by exact h₁.add h₂) h₃]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hφd := hφ.differentiable one_ne_zero
  simp only [fderiv_mul_apply hW (ha.differentiableOn one_ne_zero) hφd hφW,
    fderiv_mul_apply hW (hb.differentiableOn one_ne_zero) hφd hφW]
  ring

end Products

/-! ### The identity -/

variable {W : Set (ℝ × ℝ)} {aL aR bL bR φ : ℝ × ℝ → ℝ}

/-- On one space slice, the weak integrand of the field jumping across the curve splits into time
derivatives on the two sides, the jump of the space component at the curve, and the two
residuals. -/
private theorem integral_weakIntegrand_piecewise (hW : IsOpen W) (haL : ContDiffOn ℝ 1 aL W)
    (haR : ContDiffOn ℝ 1 aR W) (hbL : ContDiffOn ℝ 1 bL W) (hbR : ContDiffOn ℝ 1 bR W)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) (t : ℝ) :
    ∫ x, (fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x))) =
      (∫ x in Iic (s t), fderiv ℝ (fun q ↦ aL q * φ q) (t, x) (1, 0)) +
        (∫ x in Ioi (s t), fderiv ℝ (fun q ↦ aR q * φ q) (t, x) (1, 0)) +
        (bL (t, s t) * φ (t, s t) - bR (t, s t) * φ (t, s t)) -
        (∫ x in Iic (s t), (fderiv ℝ aL (t, x) (1, 0) + fderiv ℝ bL (t, x) (0, 1)) * φ (t, x)) -
        ∫ x in Ioi (s t), (fderiv ℝ aR (t, x) (1, 0) + fderiv ℝ bR (t, x) (0, 1)) * φ (t, x) := by
  have hL := integrable_slice (continuous_weakIntegrand haL.continuousOn hbL.continuousOn hφ hφW)
    (hasCompactSupport_weakIntegrand hφc) t
  have hR := integrable_slice (continuous_weakIntegrand haR.continuousOn hbR.continuousOn hφ hφW)
    (hasCompactSupport_weakIntegrand hφc) t
  have eL : EqOn
      (fun x ↦ fderiv ℝ φ (t, x) (1, 0) * aL (t, x) + fderiv ℝ φ (t, x) (0, 1) * bL (t, x))
      (fun x ↦ fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x))) (Iio (s t)) :=
    fun x hx ↦ by simp [mem_Iio.1 hx]
  have eR : EqOn
      (fun x ↦ fderiv ℝ φ (t, x) (1, 0) * aR (t, x) + fderiv ℝ φ (t, x) (0, 1) * bR (t, x))
      (fun x ↦ fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x))) (Ici (s t)) :=
    fun x hx ↦ by simp [not_lt.2 (mem_Ici.1 hx)]
  rw [← intervalIntegral.integral_Iio_add_Ici (hL.integrableOn.congr_fun eL measurableSet_Iio)
    (hR.integrableOn.congr_fun eR measurableSet_Ici), ← setIntegral_congr_fun measurableSet_Iio eL,
    ← setIntegral_congr_fun measurableSet_Ici eR, ← integral_Iic_eq_integral_Iio,
    integral_Ici_eq_integral_Ioi, setIntegral_weakIntegrand hW haL hbL hφ hφc hφW,
    setIntegral_weakIntegrand hW haR hbR hφ hφc hφW,
    integral_Iic_fderiv_snd (contDiff_mul_of_tsupport_subset hW hbL hφ hφW) hφc.mul_left,
    integral_Ioi_fderiv_snd (contDiff_mul_of_tsupport_subset hW hbR hφ hφW) hφc.mul_left]
  ring

/-- **The divergence of a field jumping across a `C¹` curve.** Let `(A, B)` equal `(aL, bL)` on
`x < s t` and `(aR, bR)` on `x ≥ s t`, with `aL`, `aR`, `bL`, `bR` all `C¹` on an open set `W`,
and let `φ` be a `C¹` test function with compact support in `W`. Then
`∫∫ (∂ₜφ A + ∂ₓφ B)` is the integral along the curve of `φ` times
`(bL - bR) - s' (aL - aR)`, minus the integrals of `φ` times the residuals `∂ₜaL + ∂ₓbL` on
`x < s t` and `∂ₜaR + ∂ₓbR` on `x > s t`. -/
theorem integral_integral_fderiv_mul_piecewise_eq (hs : ContDiff ℝ 1 s) (hW : IsOpen W)
    (haL : ContDiffOn ℝ 1 aL W) (haR : ContDiffOn ℝ 1 aR W) (hbL : ContDiffOn ℝ 1 bL W)
    (hbR : ContDiffOn ℝ 1 bR W) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x))) =
      (∫ t, (bL (t, s t) - bR (t, s t) - deriv s t * (aL (t, s t) - aR (t, s t))) * φ (t, s t)) -
        (∫ t, ∫ x in Iio (s t), (fderiv ℝ aL (t, x) (1, 0) + fderiv ℝ bL (t, x) (0, 1)) *
          φ (t, x)) -
        ∫ t, ∫ x in Ioi (s t), (fderiv ℝ aR (t, x) (1, 0) + fderiv ℝ bR (t, x) (0, 1)) *
          φ (t, x) := by
  have hsc := hs.continuous
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  have hgaL := contDiff_mul_of_tsupport_subset hW haL hφ hφW
  have hgaR := contDiff_mul_of_tsupport_subset hW haR hφ hφW
  have hgbL := contDiff_mul_of_tsupport_subset hW hbL hφ hφW
  have hgbR := contDiff_mul_of_tsupport_subset hW hbR hφ hφW
  -- Functions of time that vanish when the point of the curve leaves the support of `φ`.
  have hcurve {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ t, φ (t, s t) = 0 → F t = 0) :
      Integrable F :=
    hF.integrable_of_hasCompactSupport (hasCompactSupport_of_graph hφc fun t ht ↦
      h0 t (image_eq_zero_of_notMem_tsupport ht))
  have i₁ := integrable_integral_Iic hsc (continuous_fderiv_apply hgaL (1, 0))
    (hφc.mul_left.fderiv_apply ℝ _)
  have i₂ := integrable_integral_Ioi hsc (continuous_fderiv_apply hgaR (1, 0))
    (hφc.mul_left.fderiv_apply ℝ _)
  have i₃ : Integrable fun t ↦ bL (t, s t) * φ (t, s t) - bR (t, s t) * φ (t, s t) :=
    hcurve ((hgbL.continuous.comp hγ).sub (hgbR.continuous.comp hγ)) fun t h ↦ by simp [h]
  have i₄ := integrable_integral_Iic hsc (continuous_residual_mul hW haL hbL hφ hφW)
    hφc.mul_left
  have i₅ := integrable_integral_Ioi hsc (continuous_residual_mul hW haR hbR hφ hφW)
    hφc.mul_left
  have jL : Integrable fun t ↦ deriv s t * (aL (t, s t) * φ (t, s t)) :=
    hcurve ((hs.continuous_deriv le_rfl).mul (hgaL.continuous.comp hγ)) fun t h ↦ by simp [h]
  have jR : Integrable fun t ↦ deriv s t * (aR (t, s t) * φ (t, s t)) :=
    hcurve ((hs.continuous_deriv le_rfl).mul (hgaR.continuous.comp hγ)) fun t h ↦ by simp [h]
  have hrhs : (∫ t, (bL (t, s t) - bR (t, s t) - deriv s t * (aL (t, s t) - aR (t, s t))) *
      φ (t, s t)) = (∫ t, (bL (t, s t) * φ (t, s t) - bR (t, s t) * φ (t, s t))) -
        (∫ t, deriv s t * (aL (t, s t) * φ (t, s t))) +
        ∫ t, deriv s t * (aR (t, s t) * φ (t, s t)) := by
    rw [← integral_sub i₃ jL, ← integral_add (by exact i₃.sub jL) jR]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; ring)
  simp_rw [← integral_Iic_eq_integral_Iio]
  rw [hrhs, integral_congr_ae (.of_forall (integral_weakIntegrand_piecewise hW haL haR hbL hbR hφ
      hφc hφW)), integral_sub (by exact ((i₁.add i₂).add i₃).sub i₄) i₅,
    integral_sub (by exact (i₁.add i₂).add i₃) i₄, integral_add (by exact i₁.add i₂) i₃,
    integral_add i₁ i₂,
    integral_integral_Iic_fderiv_fst hs hgaL hφc.mul_left,
    integral_integral_Ioi_fderiv_fst hs hgaR hφc.mul_left]
  ring

/-- The time derivative of a `C¹` compactly supported function integrates to zero over the
plane. -/
private theorem integral_integral_fderiv_fst_eq_zero (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) : ∫ t, ∫ x, fderiv ℝ g (t, x) (1, 0) = 0 := by
  have hd := continuous_fderiv_apply hg (1, 0)
  rw [integral_integral_swap (f := fun t x ↦ fderiv ℝ g (t, x) (1, 0))
    (integrable_prod_of_hasCompactSupport hd (hgc.fderiv_apply ℝ _))]
  refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t ↦ hasDerivAt_slice_left (hg.differentiable one_ne_zero (t, x)))
    (integrable_slice' hd (hgc.fderiv_apply ℝ _) x) (integrable_slice' hg.continuous hgc x)

/-- **Integration by parts against a test function.** For `a`, `b` that are `C¹` on an open set
`W` and a `C¹` test function `φ` with compact support in `W`,
`∫∫ (∂ₜφ a + ∂ₓφ b) = -∫ (∂ₜa + ∂ₓb) φ`. -/
theorem integral_integral_fderiv_mul_eq_neg {a b φ : ℝ × ℝ → ℝ} (hW : IsOpen W)
    (ha : ContDiffOn ℝ 1 a W) (hb : ContDiffOn ℝ 1 b W) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      -∫ p, (fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1)) * φ p := by
  have hga := contDiff_mul_of_tsupport_subset hW ha hφ hφW
  have hgb := contDiff_mul_of_tsupport_subset hW hb hφ hφW
  have hr := integrable_prod_of_hasCompactSupport (continuous_residual_mul hW ha hb hφ hφW)
    hφc.mul_left
  have hslice (t : ℝ) := setIntegral_weakIntegrand hW ha hb hφ hφc hφW t univ
  simp only [Measure.restrict_univ] at hslice
  have hspace (t : ℝ) : ∫ x, fderiv ℝ (fun q ↦ b q * φ q) (t, x) (0, 1) = 0 := by
    rw [← intervalIntegral.integral_Iic_add_Ioi
      ((integrable_slice (continuous_fderiv_apply hgb _) (hφc.mul_left.fderiv_apply ℝ _)
        t).integrableOn) ((integrable_slice (continuous_fderiv_apply hgb _)
        (hφc.mul_left.fderiv_apply ℝ _) t).integrableOn),
      integral_Iic_fderiv_snd hgb hφc.mul_left t 0, integral_Ioi_fderiv_snd hgb hφc.mul_left t 0,
      add_neg_cancel]
  simp_rw [hslice, hspace, add_zero]
  rw [integral_sub (integrable_prod_of_hasCompactSupport (continuous_fderiv_apply hga (1, 0))
      (hφc.mul_left.fderiv_apply ℝ _)).integral_prod_left hr.integral_prod_left,
    integral_integral_fderiv_fst_eq_zero hga hφc.mul_left, zero_sub,
    Measure.volume_eq_prod, integral_prod _ hr]

end TauCeti
