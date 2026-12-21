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

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Algebra.Support

/-!
# The divergence of a field that jumps across a moving curve

On space-time `ℝ × ℝ`, time first, let `x = s(t)` be a `C¹` curve and let a pair of fields
`(A, B)` equal `(aL, bL)` to the left of the curve and `(aR, bR)` on and to its right. When
`(aL, bL)` are `C¹` on `W ∩ {x < s t}` with continuous extensions to `W ∩ {x ≤ s t}`,
`(aR, bR)` are `C¹` on `W ∩ {x > s t}` with continuous extensions to `W ∩ {x ≥ s t}`, `φ` is a
`C¹` test function with compact support in the open set `W`, and the two bulk residuals
`(∂ₜaL + ∂ₓbL) φ` and `(∂ₜaR + ∂ₓbR) φ` are integrable on the two open sides, cutting off at
`x = s(t) ∓ ε` and letting `ε → 0⁺` gives

`∫∫ (A ∂ₜφ + B ∂ₓφ) = ∫ ((bL - bR) - s' (aL - aR)) φ(t, s t) dt`
`  - ∫∫_{x < s t} (∂ₜaL + ∂ₓbL) φ - ∫∫_{x > s t} (∂ₜaR + ∂ₓbR) φ`,

with the traces of the four fields taken on the curve. The curve term is the jump of the normal
component of `(A, B)` against the conormal `(s'(t), -1)`. This is the computation behind the
Rankine–Hugoniot condition for a conservation law `∂ₜu + ∂ₓf(u) = 0`, with `a = u` and
`b = f(u)`, and behind the entropy conditions across a shock, with `a = η(u)` and `b = q(u)`.

The space derivative is integrated slice by slice with the fundamental theorem of calculus. The
time derivative is integrated after the shear `(t, y) ↦ (t, y + s t)`, which straightens the
curve to `y = 0`: along it, `∂ₜ` becomes `∂ₜ + s'(t) ∂ₓ`, and the time integral of a time
derivative vanishes. Without a curve, the identity reduces directly to
`TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport`.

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
open scoped Topology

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

/-- The partial derivative `v` of a `C¹` field on the open set `W` is continuous on `W`. -/
private theorem continuousOn_fderiv_apply (hW : IsOpen W) (ha : ContDiffOn ℝ 1 a W)
    (v : ℝ × ℝ) : ContinuousOn (fun q ↦ fderiv ℝ a q v) W :=
  (ha.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const

/-- A partial derivative of a `C¹` function is continuous. -/
private theorem continuous_fderiv_apply (hφ : ContDiff ℝ 1 φ) (v : ℝ × ℝ) :
    Continuous fun q ↦ fderiv ℝ φ q v :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- An iterated slice integral over measurable slices `T t` equals the plane integral of the
indicator of `{p | p.2 ∈ T p.1}`. -/
private theorem integral_integral_eq_integral_indicator {F : ℝ × ℝ → ℝ} {T : ℝ → Set ℝ}
    (hT : ∀ t, MeasurableSet (T t)) (hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ T p.1})
    (hF : IntegrableOn F {p | p.2 ∈ T p.1}) :
    ∫ t, ∫ x in T t, F (t, x) = ∫ p, {p : ℝ × ℝ | p.2 ∈ T p.1}.indicator F p := by
  have hi : Integrable ({p : ℝ × ℝ | p.2 ∈ T p.1}.indicator F)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hF.integrable_indicator hS
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← integral_indicator (hT t)]
  congr 1 with x

/-- A function continuous on `S` containing the points of the curve in `W`, multiplied by the
trace of a continuous compactly supported `φ` with `tsupport φ ⊆ W`, is integrable. -/
private theorem integrable_curve_mul (hs : Continuous s) {c : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hc : ContinuousOn c S) (hS : ∀ t, (t, s t) ∈ W → (t, s t) ∈ S)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    Integrable fun t ↦ c (t, s t) * φ (t, s t) := by
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  have hcont : Continuous fun t ↦ c (t, s t) * φ (t, s t) := by
    simpa [smul_eq_mul] using
      (hφ.comp hγ).smul_of_continuousOn_of_tsupport_subset
        (U := (fun t ↦ (t, s t)) ⁻¹' S)
        ((tsupport_comp_subset_preimage φ hγ).trans fun t ht ↦ hS t (hφW ht))
        (hc.comp hγ.continuousOn fun _ ht ↦ ht)
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_of_graph (s := s) hφc fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht])

/-- The weak integrand of `(a, b)` against `φ` is integrable on any closed set `C` where `a` and
`b` are continuous on `W ∩ C`. -/
private theorem integrableOn_weakIntegrand {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    (ha : ContinuousOn a (W ∩ C)) (hb : ContinuousOn b (W ∩ C))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    IntegrableOn (fun p ↦ fderiv ℝ φ p (1, 0) * a p + fderiv ℝ φ p (0, 1) * b p) C := by
  have hK : IsCompact (tsupport φ ∩ C) := hφc.isCompact.inter_right hC
  have hcont : ContinuousOn (fun p ↦ fderiv ℝ φ p (1, 0) * a p + fderiv ℝ φ p (0, 1) * b p)
      (tsupport φ ∩ C) :=
    (((continuous_fderiv_apply hφ _).continuousOn).mul
      (ha.mono (inter_subset_inter_left C hφW))).add
      (((continuous_fderiv_apply hφ _).continuousOn).mul
        (hb.mono (inter_subset_inter_left C hφW)))
  have hI := (hcont.integrableOn_compact (μ := volume) hK).integrable_indicator
    hK.isClosed.measurableSet
  rw [← integrable_indicator_iff hC.measurableSet]
  refine hI.congr (.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ tsupport φ
  · by_cases hpC : p ∈ C <;> simp [Set.indicator, hp, hpC]
  · simp [Set.indicator, hp, fderiv_of_notMem_tsupport ℝ hp]

/-- On a set of space slices, the weak integrand of globally `C¹` fields `(a, b)` against `φ`
is a time derivative plus a space derivative minus the residual `(∂ₜa + ∂ₓb) φ`. -/
private theorem setIntegral_weakIntegrand_of_contDiff (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t : ℝ) (T : Set ℝ) :
    ∫ x in T, (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ x in T, fderiv ℝ (fun q ↦ a q * φ q) (t, x) (1, 0)) +
        (∫ x in T, fderiv ℝ (fun q ↦ b q * φ q) (t, x) (0, 1)) -
        ∫ x in T, (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have h₁ := (integrable_slice (continuous_fderiv_apply (ha.mul hφ) (1, 0))
      (hφc.mul_left.fderiv_apply ℝ _) t).integrableOn (s := T)
  have h₂ := (integrable_slice (continuous_fderiv_apply (hb.mul hφ) (0, 1))
      (hφc.mul_left.fderiv_apply ℝ _) t).integrableOn (s := T)
  have h₃ : IntegrableOn (fun x ↦ (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x))
      T :=
    (integrable_slice (F := fun q ↦ (fderiv ℝ a q (1, 0) + fderiv ℝ b q (0, 1)) * φ q)
      (((continuous_fderiv_apply ha (1, 0)).add (continuous_fderiv_apply hb (0, 1))).mul
        hφ.continuous) hφc.mul_left t).integrableOn
  rw [← integral_add h₁ h₂, ← integral_sub (by exact h₁.add h₂) h₃]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [fderiv_fun_mul (ha.differentiable one_ne_zero _) (hφ.differentiable one_ne_zero _),
    fderiv_fun_mul (hb.differentiable one_ne_zero _) (hφ.differentiable one_ne_zero _)]
  simp [smul_eq_mul]
  ring

/-- Integration by parts on the left of a `C¹` curve for globally `C¹` fields `(a, b)`. -/
private theorem integral_integral_Iio_fderiv_mul_of_contDiff (hs : ContDiff ℝ 1 s)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ t, ∫ x in Iio (s t),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ t, (b (t, s t) - deriv s t * a (t, s t)) * φ (t, s t)) -
        ∫ t, ∫ x in Iio (s t),
          (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have hsc := hs.continuous
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  have hga := ha.mul hφ
  have hgb := hb.mul hφ
  have hcurve {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ t, φ (t, s t) = 0 → F t = 0) :
      Integrable F :=
    hF.integrable_of_hasCompactSupport (hasCompactSupport_of_graph hφc fun t ht ↦
      h0 t (image_eq_zero_of_notMem_tsupport ht))
  have i₁ := integrable_integral_Iic hsc (continuous_fderiv_apply hga (1, 0))
    (hφc.mul_left.fderiv_apply ℝ _)
  have i₂ : Integrable fun t ↦ b (t, s t) * φ (t, s t) :=
    hcurve (hgb.continuous.comp hγ) fun t h ↦ by simp [h]
  have i₃ : Integrable fun t ↦
      ∫ x in Iic (s t), (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) :=
    integrable_integral_Iic (F := fun q ↦ (fderiv ℝ a q (1, 0) + fderiv ℝ b q (0, 1)) * φ q) hsc
      (((continuous_fderiv_apply ha (1, 0)).add (continuous_fderiv_apply hb (0, 1))).mul
        hφ.continuous) hφc.mul_left
  have j₁ : Integrable fun t ↦ deriv s t * (a (t, s t) * φ (t, s t)) :=
    hcurve ((hs.continuous_deriv le_rfl).mul (hga.continuous.comp hγ)) fun t h ↦ by simp [h]
  simp_rw [← integral_Iic_eq_integral_Iio,
    setIntegral_weakIntegrand_of_contDiff ha hb hφ hφc _ (Iic _),
    integral_Iic_fderiv_snd hgb hφc.mul_left]
  rw [integral_sub (by exact i₁.add i₂) i₃, integral_add i₁ i₂,
    integral_integral_Iic_fderiv_fst hs hga hφc.mul_left,
    show ∫ t, (b (t, s t) - deriv s t * a (t, s t)) * φ (t, s t) =
      (∫ t, b (t, s t) * φ (t, s t)) - ∫ t, deriv s t * (a (t, s t) * φ (t, s t)) by
        rw [← integral_sub i₂ j₁]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; ring)]
  ring

/-- Integration by parts on the right of a `C¹` curve for globally `C¹` fields `(a, b)`. -/
private theorem integral_integral_Ioi_fderiv_mul_of_contDiff (hs : ContDiff ℝ 1 s)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ t, ∫ x in Ioi (s t),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ t, (-b (t, s t) + deriv s t * a (t, s t)) * φ (t, s t)) -
        ∫ t, ∫ x in Ioi (s t),
          (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have hsc := hs.continuous
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  have hga := ha.mul hφ
  have hgb := hb.mul hφ
  have hcurve {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ t, φ (t, s t) = 0 → F t = 0) :
      Integrable F :=
    hF.integrable_of_hasCompactSupport (hasCompactSupport_of_graph hφc fun t ht ↦
      h0 t (image_eq_zero_of_notMem_tsupport ht))
  have i₁ := integrable_integral_Ioi hsc (continuous_fderiv_apply hga (1, 0))
    (hφc.mul_left.fderiv_apply ℝ _)
  have i₂ : Integrable fun t ↦ -(b (t, s t) * φ (t, s t)) :=
    hcurve (hgb.continuous.comp hγ).neg fun t h ↦ by simp [h]
  have i₃ : Integrable fun t ↦
      ∫ x in Ioi (s t), (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) :=
    integrable_integral_Ioi (F := fun q ↦ (fderiv ℝ a q (1, 0) + fderiv ℝ b q (0, 1)) * φ q) hsc
      (((continuous_fderiv_apply ha (1, 0)).add (continuous_fderiv_apply hb (0, 1))).mul
        hφ.continuous) hφc.mul_left
  have j₁ : Integrable fun t ↦ deriv s t * (a (t, s t) * φ (t, s t)) :=
    hcurve ((hs.continuous_deriv le_rfl).mul (hga.continuous.comp hγ)) fun t h ↦ by simp [h]
  simp_rw [setIntegral_weakIntegrand_of_contDiff ha hb hφ hφc _ (Ioi _),
    integral_Ioi_fderiv_snd hgb hφc.mul_left]
  rw [integral_sub (by exact i₁.add i₂) i₃, integral_add i₁ i₂,
    integral_integral_Ioi_fderiv_fst hs hga hφc.mul_left,
    show ∫ t, (-b (t, s t) + deriv s t * a (t, s t)) * φ (t, s t) =
      (∫ t, -(b (t, s t) * φ (t, s t))) + ∫ t, deriv s t * (a (t, s t) * φ (t, s t)) by
        rw [← integral_add i₂ j₁]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; ring)]
  ring

end Products

/-! ### Cutting off away from the curve -/

section Cutoff

variable {W : Set (ℝ × ℝ)} {a b φ : ℝ × ℝ → ℝ}

/-- Integration by parts on `x < s t - ε` for fields that are `C¹` on `W ∩ {x < s t}`, by
extending them globally with a smooth cutoff equal to one near `tsupport φ ∩ {x ≤ s t - ε}`. -/
private theorem integral_integral_Iio_sub_fderiv_mul_eq (hs : ContDiff ℝ 1 s) (hW : IsOpen W)
    (ha : ContDiffOn ℝ 1 a (W ∩ {p | p.2 < s p.1}))
    (hb : ContDiffOn ℝ 1 b (W ∩ {p | p.2 < s p.1}))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ t, ∫ x in Iio (s t - ε),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ t, (b (t, s t - ε) - deriv s t * a (t, s t - ε)) * φ (t, s t - ε)) -
        ∫ t, ∫ x in Iio (s t - ε),
          (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have hsc := hs.continuous
  let U : Set (ℝ × ℝ) := W ∩ {p | p.2 < s p.1}
  let K : Set (ℝ × ℝ) := tsupport φ ∩ {p | p.2 ≤ s p.1 - ε}
  have hU : IsOpen U := hW.inter (isOpen_lt continuous_snd (hsc.comp continuous_fst))
  have hK : IsCompact K := hφc.isCompact.inter_right
    (isClosed_le continuous_snd ((hsc.comp continuous_fst).sub continuous_const))
  have hKU : K ⊆ U := fun p hp ↦ ⟨hφW hp.1, lt_of_le_of_lt hp.2 (sub_lt_self _ hε)⟩
  obtain ⟨η, hη, -, hη1, -, hηU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hη₁ : ContDiffOn ℝ 1 η U := (hη.of_le (by exact_mod_cast le_top)).contDiffOn
  have ha' : ContDiff ℝ 1 fun p ↦ η p * a p := by
    simpa [smul_eq_mul] using ha.contDiff_smul_of_tsupport_subset hU hη₁ hηU
  have hb' : ContDiff ℝ 1 fun p ↦ η p * b p := by
    simpa [smul_eq_mul] using hb.contDiff_smul_of_tsupport_subset hU hη₁ hηU
  have heq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ tsupport φ) (hle : p.2 ≤ s p.1 - ε) :
      (fun q ↦ η q * f q) =ᶠ[𝓝 p] f :=
    (hη1 p ⟨hp, hle⟩).mono fun q hq ↦ by simp [hq]
  have h := integral_integral_Iio_fderiv_mul_of_contDiff (s := fun t ↦ s t - ε)
    (hs.sub contDiff_const) ha' hb' hφ hφc
  simp only [deriv_sub_const] at h
  have h1 : ∀ t, ∫ x in Iio (s t - ε),
      (fderiv ℝ φ (t, x) (1, 0) * (η (t, x) * a (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (η (t, x) * b (t, x))) =
      ∫ x in Iio (s t - ε),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) := fun t ↦
    setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
      by_cases hp : (t, x) ∈ tsupport φ
      · rw [(heq hp hx.le).eq_of_nhds, (heq hp hx.le).eq_of_nhds]
      · simp [fderiv_of_notMem_tsupport ℝ hp]
  have h2 : ∀ t, (η (t, s t - ε) * b (t, s t - ε) - deriv s t * (η (t, s t - ε) * a (t, s t - ε))) *
      φ (t, s t - ε) = (b (t, s t - ε) - deriv s t * a (t, s t - ε)) * φ (t, s t - ε) := fun t ↦ by
    by_cases hp : (t, s t - ε) ∈ tsupport φ
    · rw [(heq hp le_rfl).eq_of_nhds, (heq hp le_rfl).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have h3 : ∀ t, ∫ x in Iio (s t - ε),
      (fderiv ℝ (fun q ↦ η q * a q) (t, x) (1, 0) + fderiv ℝ (fun q ↦ η q * b q) (t, x) (0, 1)) *
        φ (t, x) =
      ∫ x in Iio (s t - ε),
        (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := fun t ↦
    setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
      by_cases hp : (t, x) ∈ tsupport φ
      · rw [(heq hp hx.le).fderiv_eq, (heq hp hx.le).fderiv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hp]
  simp_rw [h1, h2, h3] at h
  exact h

/-- Integration by parts on `x > s t + ε` for fields that are `C¹` on `W ∩ {x > s t}`, by
extending them globally with a smooth cutoff equal to one near `tsupport φ ∩ {x ≥ s t + ε}`. -/
private theorem integral_integral_Ioi_add_fderiv_mul_eq (hs : ContDiff ℝ 1 s) (hW : IsOpen W)
    (ha : ContDiffOn ℝ 1 a (W ∩ {p | s p.1 < p.2}))
    (hb : ContDiffOn ℝ 1 b (W ∩ {p | s p.1 < p.2}))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ t, ∫ x in Ioi (s t + ε),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ t, (-b (t, s t + ε) + deriv s t * a (t, s t + ε)) * φ (t, s t + ε)) -
        ∫ t, ∫ x in Ioi (s t + ε),
          (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have hsc := hs.continuous
  let U : Set (ℝ × ℝ) := W ∩ {p | s p.1 < p.2}
  let K : Set (ℝ × ℝ) := tsupport φ ∩ {p | s p.1 + ε ≤ p.2}
  have hU : IsOpen U := hW.inter (isOpen_lt (hsc.comp continuous_fst) continuous_snd)
  have hK : IsCompact K := hφc.isCompact.inter_right
    (isClosed_le ((hsc.comp continuous_fst).add continuous_const) continuous_snd)
  have hKU : K ⊆ U := fun p hp ↦ ⟨hφW hp.1, lt_of_lt_of_le (lt_add_of_pos_right _ hε) hp.2⟩
  obtain ⟨η, hη, -, hη1, -, hηU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hη₁ : ContDiffOn ℝ 1 η U := (hη.of_le (by exact_mod_cast le_top)).contDiffOn
  have ha' : ContDiff ℝ 1 fun p ↦ η p * a p := by
    simpa [smul_eq_mul] using ha.contDiff_smul_of_tsupport_subset hU hη₁ hηU
  have hb' : ContDiff ℝ 1 fun p ↦ η p * b p := by
    simpa [smul_eq_mul] using hb.contDiff_smul_of_tsupport_subset hU hη₁ hηU
  have heq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ tsupport φ) (hle : s p.1 + ε ≤ p.2) :
      (fun q ↦ η q * f q) =ᶠ[𝓝 p] f :=
    (hη1 p ⟨hp, hle⟩).mono fun q hq ↦ by simp [hq]
  have h := integral_integral_Ioi_fderiv_mul_of_contDiff (s := fun t ↦ s t + ε)
    (hs.add contDiff_const) ha' hb' hφ hφc
  simp only [deriv_add_const] at h
  have h1 : ∀ t, ∫ x in Ioi (s t + ε),
      (fderiv ℝ φ (t, x) (1, 0) * (η (t, x) * a (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (η (t, x) * b (t, x))) =
      ∫ x in Ioi (s t + ε),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) := fun t ↦
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      by_cases hp : (t, x) ∈ tsupport φ
      · rw [(heq hp hx.le).eq_of_nhds, (heq hp hx.le).eq_of_nhds]
      · simp [fderiv_of_notMem_tsupport ℝ hp]
  have h2 : ∀ t, (-(η (t, s t + ε) * b (t, s t + ε)) +
        deriv s t * (η (t, s t + ε) * a (t, s t + ε))) * φ (t, s t + ε) =
      (-b (t, s t + ε) + deriv s t * a (t, s t + ε)) * φ (t, s t + ε) := fun t ↦ by
    by_cases hp : (t, s t + ε) ∈ tsupport φ
    · rw [(heq hp le_rfl).eq_of_nhds, (heq hp le_rfl).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have h3 : ∀ t, ∫ x in Ioi (s t + ε),
      (fderiv ℝ (fun q ↦ η q * a q) (t, x) (1, 0) + fderiv ℝ (fun q ↦ η q * b q) (t, x) (0, 1)) *
        φ (t, x) =
      ∫ x in Ioi (s t + ε),
        (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := fun t ↦
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      by_cases hp : (t, x) ∈ tsupport φ
      · rw [(heq hp hx.le).fderiv_eq, (heq hp hx.le).fderiv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hp]
  simp_rw [h1, h2, h3] at h
  exact h

/-- Passing to the limit `ε → 0⁺` in an integral over `x < s t - ε`. -/
private theorem tendsto_integral_integral_Iio_sub (hs : Continuous s) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F {p | p.2 < s p.1}) :
    Tendsto (fun ε ↦ ∫ t, ∫ x in Iio (s t - ε), F (t, x)) (𝓝[>] 0)
      (𝓝 (∫ t, ∫ x in Iio (s t), F (t, x))) := by
  let S : Set (ℝ × ℝ) := {p | p.2 < s p.1}
  let Sε (ε : ℝ) : Set (ℝ × ℝ) := {p | p.2 < s p.1 - ε}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd (hs.comp continuous_fst)).measurableSet
  have hSε (ε : ℝ) : MeasurableSet (Sε ε) :=
    (isOpen_lt continuous_snd ((hs.comp continuous_fst).sub continuous_const)).measurableSet
  have hsub {ε : ℝ} (hε : 0 < ε) : Sε ε ⊆ S := fun p hp ↦ by dsimp [S, Sε] at hp ⊢; linarith
  have heq : ∀ ε, 0 < ε → ∫ t, ∫ x in Iio (s t - ε), F (t, x) = ∫ p, (Sε ε).indicator F p :=
    fun ε hε ↦ integral_integral_eq_integral_indicator (fun _ ↦ measurableSet_Iio) (hSε ε)
      (hF.mono_set (hsub hε))
  rw [integral_integral_eq_integral_indicator (fun _ ↦ measurableSet_Iio) hS hF]
  refine (tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖S.indicator F p‖)
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      ((hF.mono_set (hsub hε)).integrable_indicator (hSε ε)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ .of_forall fun p ↦ ?_)
    (hF.integrable_indicator hS).norm (.of_forall fun p ↦ ?_)).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (heq ε hε).symm)
  · by_cases hp : p ∈ Sε ε
    · simp [Set.indicator, hp, hsub hε hp]
    · simp [Set.indicator, hp]
  · by_cases hp : p ∈ S
    · refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < s p.1 - p.2 := sub_pos.2 hp
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      have hpε : p ∈ Sε ε := by dsimp [Sε]; linarith [hε.2]
      change S.indicator F p = (Sε ε).indicator F p
      rw [Set.indicator_of_mem hpε, Set.indicator_of_mem hp]
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      have hpε : p ∉ Sε ε := fun h ↦ hp (hsub hε h)
      change S.indicator F p = (Sε ε).indicator F p
      rw [Set.indicator_of_notMem hpε, Set.indicator_of_notMem hp]

/-- Passing to the limit `ε → 0⁺` in an integral over `x > s t + ε`. -/
private theorem tendsto_integral_integral_Ioi_add (hs : Continuous s) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F {p | s p.1 < p.2}) :
    Tendsto (fun ε ↦ ∫ t, ∫ x in Ioi (s t + ε), F (t, x)) (𝓝[>] 0)
      (𝓝 (∫ t, ∫ x in Ioi (s t), F (t, x))) := by
  let S : Set (ℝ × ℝ) := {p | s p.1 < p.2}
  let Sε (ε : ℝ) : Set (ℝ × ℝ) := {p | s p.1 + ε < p.2}
  have hS : MeasurableSet S := (isOpen_lt (hs.comp continuous_fst) continuous_snd).measurableSet
  have hSε (ε : ℝ) : MeasurableSet (Sε ε) :=
    (isOpen_lt ((hs.comp continuous_fst).add continuous_const) continuous_snd).measurableSet
  have hsub {ε : ℝ} (hε : 0 < ε) : Sε ε ⊆ S := fun p hp ↦ by dsimp [S, Sε] at hp ⊢; linarith
  have heq : ∀ ε, 0 < ε → ∫ t, ∫ x in Ioi (s t + ε), F (t, x) = ∫ p, (Sε ε).indicator F p :=
    fun ε hε ↦ integral_integral_eq_integral_indicator (fun _ ↦ measurableSet_Ioi) (hSε ε)
      (hF.mono_set (hsub hε))
  rw [integral_integral_eq_integral_indicator (fun _ ↦ measurableSet_Ioi) hS hF]
  refine (tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖S.indicator F p‖)
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      ((hF.mono_set (hsub hε)).integrable_indicator (hSε ε)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ .of_forall fun p ↦ ?_)
    (hF.integrable_indicator hS).norm (.of_forall fun p ↦ ?_)).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (heq ε hε).symm)
  · by_cases hp : p ∈ Sε ε
    · simp [Set.indicator, hp, hsub hε hp]
    · simp [Set.indicator, hp]
  · by_cases hp : p ∈ S
    · refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < p.2 - s p.1 := sub_pos.2 hp
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      have hpε : p ∈ Sε ε := by dsimp [Sε]; linarith [hε.2]
      change S.indicator F p = (Sε ε).indicator F p
      rw [Set.indicator_of_mem hpε, Set.indicator_of_mem hp]
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      have hpε : p ∉ Sε ε := fun h ↦ hp (hsub hε h)
      change S.indicator F p = (Sε ε).indicator F p
      rw [Set.indicator_of_notMem hpε, Set.indicator_of_notMem hp]

/-- Passing to the limit `ε → 0⁺` in the curve integral along `x = s t - ε`. -/
private theorem tendsto_integral_curve_sub (hs : Continuous s) (hW : IsOpen W)
    {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c (W ∩ {p | p.2 ≤ s p.1}))
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    Tendsto (fun ε ↦ ∫ t, c (t, s t - ε) * φ (t, s t - ε)) (𝓝[>] 0)
      (𝓝 (∫ t, c (t, s t) * φ (t, s t))) := by
  let K : Set (ℝ × ℝ) := tsupport φ ∩ {p | p.2 ≤ s p.1}
  have hK : IsCompact K := hφc.isCompact.inter_right
    (isClosed_le continuous_snd (hs.comp continuous_fst))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hc.mono (inter_subset_inter_left _ hφW)).mul hφ.continuousOn)
  let B := max M 0
  let KT : Set ℝ := Prod.fst '' tsupport φ
  have hKT : IsCompact KT := hφc.isCompact.image continuous_fst
  have hcont (ε : ℝ) (hε : 0 < ε) : Continuous fun t ↦ c (t, s t - ε) * φ (t, s t - ε) := by
    have hγ : Continuous fun t ↦ (t, s t - ε) := by fun_prop
    simpa [smul_eq_mul] using (hφ.comp hγ).smul_of_continuousOn_of_tsupport_subset
      (U := (fun t ↦ (t, s t - ε)) ⁻¹' (W ∩ {p | p.2 ≤ s p.1}))
      ((tsupport_comp_subset_preimage φ hγ).trans fun t ht ↦ ⟨hφW ht, by dsimp; linarith⟩)
      (hc.comp hγ.continuousOn fun _ ht ↦ ht)
  refine tendsto_integral_filter_of_dominated_convergence (KT.indicator fun _ ↦ B)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (hcont ε hε).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ .of_forall fun t ↦ ?_)
    ((integrableOn_const (hs := hKT.measure_lt_top.ne)).integrable_indicator
      hKT.isClosed.measurableSet) (.of_forall fun t ↦ ?_)
  · by_cases hp : (t, s t - ε) ∈ tsupport φ
    · have htK : t ∈ KT := ⟨(t, s t - ε), hp, rfl⟩
      rw [Set.indicator_of_mem htK]
      exact (hM _ ⟨hp, show s t - ε ≤ s t by linarith [mem_Ioi.1 hε]⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) t
  · by_cases ht : (t, s t) ∈ W
    · have hγ0 : Tendsto (fun ε : ℝ ↦ (t, s t - ε)) (𝓝[>] 0) (𝓝 (t, s t)) := by
        have hsub : Tendsto (fun ε : ℝ ↦ s t - ε) (𝓝 0) (𝓝 (s t)) := by
          simpa using (tendsto_const_nhds (x := s t)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        exact (tendsto_const_nhds.prodMk_nhds hsub).mono_left nhdsWithin_le_nhds
      have hγ : Tendsto (fun ε ↦ (t, s t - ε)) (𝓝[>] 0) (𝓝[W ∩ {p | p.2 ≤ s p.1}] (t, s t)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hγ0, ?_⟩
        filter_upwards [hγ0.eventually (hW.mem_nhds ht), self_mem_nhdsWithin] with ε hεW hε
        exact ⟨hεW, show s t - ε ≤ s t by linarith [mem_Ioi.1 hε]⟩
      exact ((hc _ ⟨ht, show (t, s t).2 ≤ s (t, s t).1 from le_rfl⟩).tendsto.comp hγ).mul
        (hφ.continuousAt.tendsto.comp hγ0)
    · have h0 : ∀ᶠ ε in 𝓝[>] 0, φ (t, s t - ε) = 0 := by
        have hnot : (t, s t) ∉ tsupport φ := fun h ↦ ht (hφW h)
        have hsub : Tendsto (fun ε : ℝ ↦ s t - ε) (𝓝 0) (𝓝 (s t)) := by
          simpa using (tendsto_const_nhds (x := s t)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        have htend : Tendsto (fun ε : ℝ ↦ (t, s t - ε)) (𝓝[>] 0) (𝓝 (t, s t)) :=
          (tendsto_const_nhds.prodMk_nhds hsub).mono_left nhdsWithin_le_nhds
        exact htend.eventually (notMem_tsupport_iff_eventuallyEq.1 hnot)
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hφW h), mul_zero]
      exact tendsto_const_nhds.congr' (h0.mono fun ε hε ↦ by simp [hε])

/-- Passing to the limit `ε → 0⁺` in the curve integral along `x = s t + ε`. -/
private theorem tendsto_integral_curve_add (hs : Continuous s) (hW : IsOpen W)
    {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c (W ∩ {p | s p.1 ≤ p.2}))
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    Tendsto (fun ε ↦ ∫ t, c (t, s t + ε) * φ (t, s t + ε)) (𝓝[>] 0)
      (𝓝 (∫ t, c (t, s t) * φ (t, s t))) := by
  let K : Set (ℝ × ℝ) := tsupport φ ∩ {p | s p.1 ≤ p.2}
  have hK : IsCompact K := hφc.isCompact.inter_right
    (isClosed_le (hs.comp continuous_fst) continuous_snd)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hc.mono (inter_subset_inter_left _ hφW)).mul hφ.continuousOn)
  let B := max M 0
  let KT : Set ℝ := Prod.fst '' tsupport φ
  have hKT : IsCompact KT := hφc.isCompact.image continuous_fst
  have hcont (ε : ℝ) (hε : 0 < ε) : Continuous fun t ↦ c (t, s t + ε) * φ (t, s t + ε) := by
    have hγ : Continuous fun t ↦ (t, s t + ε) := by fun_prop
    simpa [smul_eq_mul] using (hφ.comp hγ).smul_of_continuousOn_of_tsupport_subset
      (U := (fun t ↦ (t, s t + ε)) ⁻¹' (W ∩ {p | s p.1 ≤ p.2}))
      ((tsupport_comp_subset_preimage φ hγ).trans fun t ht ↦ ⟨hφW ht, by dsimp; linarith⟩)
      (hc.comp hγ.continuousOn fun _ ht ↦ ht)
  refine tendsto_integral_filter_of_dominated_convergence (KT.indicator fun _ ↦ B)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (hcont ε hε).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ .of_forall fun t ↦ ?_)
    ((integrableOn_const (hs := hKT.measure_lt_top.ne)).integrable_indicator
      hKT.isClosed.measurableSet) (.of_forall fun t ↦ ?_)
  · by_cases hp : (t, s t + ε) ∈ tsupport φ
    · have htK : t ∈ KT := ⟨(t, s t + ε), hp, rfl⟩
      rw [Set.indicator_of_mem htK]
      exact (hM _ ⟨hp, show s t ≤ s t + ε by linarith [mem_Ioi.1 hε]⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) t
  · by_cases ht : (t, s t) ∈ W
    · have hγ0 : Tendsto (fun ε : ℝ ↦ (t, s t + ε)) (𝓝[>] 0) (𝓝 (t, s t)) := by
        have hadd : Tendsto (fun ε : ℝ ↦ s t + ε) (𝓝 0) (𝓝 (s t)) := by
          simpa using (tendsto_const_nhds (x := s t)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
        exact (tendsto_const_nhds.prodMk_nhds hadd).mono_left nhdsWithin_le_nhds
      have hγ : Tendsto (fun ε ↦ (t, s t + ε)) (𝓝[>] 0) (𝓝[W ∩ {p | s p.1 ≤ p.2}] (t, s t)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hγ0, ?_⟩
        filter_upwards [hγ0.eventually (hW.mem_nhds ht), self_mem_nhdsWithin] with ε hεW hε
        exact ⟨hεW, show s t ≤ s t + ε by linarith [mem_Ioi.1 hε]⟩
      exact ((hc _ ⟨ht, show s (t, s t).1 ≤ (t, s t).2 from le_rfl⟩).tendsto.comp hγ).mul
        (hφ.continuousAt.tendsto.comp hγ0)
    · have h0 : ∀ᶠ ε in 𝓝[>] 0, φ (t, s t + ε) = 0 := by
        have hnot : (t, s t) ∉ tsupport φ := fun h ↦ ht (hφW h)
        have hadd : Tendsto (fun ε : ℝ ↦ s t + ε) (𝓝 0) (𝓝 (s t)) := by
          simpa using (tendsto_const_nhds (x := s t)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
        have htend : Tendsto (fun ε : ℝ ↦ (t, s t + ε)) (𝓝[>] 0) (𝓝 (t, s t)) :=
          (tendsto_const_nhds.prodMk_nhds hadd).mono_left nhdsWithin_le_nhds
        exact htend.eventually (notMem_tsupport_iff_eventuallyEq.1 hnot)
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hφW h), mul_zero]
      exact tendsto_const_nhds.congr' (h0.mono fun ε hε ↦ by simp [hε])

/-- Integration by parts on `W ∩ {x < s t}` for fields `C¹` on the open left side with continuous
extensions to the curve and an integrable bulk residual. -/
private theorem integral_integral_Iio_fderiv_mul_eq (hs : ContDiff ℝ 1 s) (hW : IsOpen W)
    (ha : ContDiffOn ℝ 1 a (W ∩ {p | p.2 < s p.1}))
    (hac : ContinuousOn a (W ∩ {p | p.2 ≤ s p.1}))
    (hb : ContDiffOn ℝ 1 b (W ∩ {p | p.2 < s p.1}))
    (hbc : ContinuousOn b (W ∩ {p | p.2 ≤ s p.1}))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W)
    (hr : IntegrableOn (fun p ↦ (fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1)) * φ p)
      {p | p.2 < s p.1}) :
    ∫ t, ∫ x in Iio (s t),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ t, (b (t, s t) - deriv s t * a (t, s t)) * φ (t, s t)) -
        ∫ t, ∫ x in Iio (s t),
          (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have hsc := hs.continuous
  have hSle : IsClosed {p : ℝ × ℝ | p.2 ≤ s p.1} :=
    isClosed_le continuous_snd (hsc.comp continuous_fst)
  have hL := tendsto_integral_integral_Iio_sub hsc
    ((integrableOn_weakIntegrand hSle hac hbc hφ hφc hφW).mono_set fun _ (h : _ < _) ↦ le_of_lt h)
  have hC := tendsto_integral_curve_sub hsc hW
    (hbc.sub ((hs.continuous_deriv le_rfl).continuousOn.comp continuousOn_fst (mapsTo_univ _ _)
      |>.mul hac))
    hφ.continuous hφc hφW
  have hR := tendsto_integral_integral_Iio_sub hsc hr
  exact tendsto_nhds_unique hL ((hC.sub hR).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      (integral_integral_Iio_sub_fderiv_mul_eq hs hW ha hb hφ hφc hφW hε).symm))

/-- Integration by parts on `W ∩ {x > s t}` for fields `C¹` on the open right side with continuous
extensions to the curve and an integrable bulk residual. -/
private theorem integral_integral_Ioi_fderiv_mul_eq (hs : ContDiff ℝ 1 s) (hW : IsOpen W)
    (ha : ContDiffOn ℝ 1 a (W ∩ {p | s p.1 < p.2}))
    (hac : ContinuousOn a (W ∩ {p | s p.1 ≤ p.2}))
    (hb : ContDiffOn ℝ 1 b (W ∩ {p | s p.1 < p.2}))
    (hbc : ContinuousOn b (W ∩ {p | s p.1 ≤ p.2}))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W)
    (hr : IntegrableOn (fun p ↦ (fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1)) * φ p)
      {p | s p.1 < p.2}) :
    ∫ t, ∫ x in Ioi (s t),
        (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      (∫ t, (-b (t, s t) + deriv s t * a (t, s t)) * φ (t, s t)) -
        ∫ t, ∫ x in Ioi (s t),
          (fderiv ℝ a (t, x) (1, 0) + fderiv ℝ b (t, x) (0, 1)) * φ (t, x) := by
  have hsc := hs.continuous
  have hSge : IsClosed {p : ℝ × ℝ | s p.1 ≤ p.2} :=
    isClosed_le (hsc.comp continuous_fst) continuous_snd
  have hL := tendsto_integral_integral_Ioi_add hsc
    ((integrableOn_weakIntegrand hSge hac hbc hφ hφc hφW).mono_set fun _ (h : _ < _) ↦ le_of_lt h)
  have hC := tendsto_integral_curve_add hsc hW
    (hbc.neg.add ((hs.continuous_deriv le_rfl).continuousOn.comp continuousOn_fst (mapsTo_univ _ _)
      |>.mul hac))
    hφ.continuous hφc hφW
  have hR := tendsto_integral_integral_Ioi_add hsc hr
  exact tendsto_nhds_unique hL ((hC.sub hR).congr'
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      (integral_integral_Ioi_add_fderiv_mul_eq hs hW ha hb hφ hφc hφW hε).symm))

end Cutoff

/-! ### The identity -/

variable {W : Set (ℝ × ℝ)} {aL aR bL bR φ : ℝ × ℝ → ℝ}

/-- Splitting the weak integral of a piecewise field along the curve `x = s t` into the integrals
over the two open sides `x < s t` and `x > s t`. -/
private theorem integral_integral_piecewise_split (hs : Continuous s)
    (haLc : ContinuousOn aL (W ∩ {p | p.2 ≤ s p.1}))
    (haRc : ContinuousOn aR (W ∩ {p | s p.1 ≤ p.2}))
    (hbLc : ContinuousOn bL (W ∩ {p | p.2 ≤ s p.1}))
    (hbRc : ContinuousOn bR (W ∩ {p | s p.1 ≤ p.2}))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x))) =
      (∫ t, ∫ x in Iio (s t), (fderiv ℝ φ (t, x) (1, 0) * aL (t, x) +
          fderiv ℝ φ (t, x) (0, 1) * bL (t, x))) +
        ∫ t, ∫ x in Ioi (s t), (fderiv ℝ φ (t, x) (1, 0) * aR (t, x) +
          fderiv ℝ φ (t, x) (0, 1) * bR (t, x)) := by
  let WL : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0) * aL p + fderiv ℝ φ p (0, 1) * bL p
  let WR : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0) * aR p + fderiv ℝ φ p (0, 1) * bR p
  let S : Set (ℝ × ℝ) := {p | p.2 < s p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd (hs.comp continuous_fst)).measurableSet
  have hSc : MeasurableSet Sᶜ := hS.compl
  have hSle : IsClosed {p : ℝ × ℝ | p.2 ≤ s p.1} :=
    isClosed_le continuous_snd (hs.comp continuous_fst)
  have hSge : IsClosed {p : ℝ × ℝ | s p.1 ≤ p.2} :=
    isClosed_le (hs.comp continuous_fst) continuous_snd
  have iL : IntegrableOn WL S :=
    (integrableOn_weakIntegrand hSle haLc hbLc hφ hφc hφW).mono_set fun _ (h : _ < _) ↦ le_of_lt h
  have iR : IntegrableOn WR Sᶜ :=
    (integrableOn_weakIntegrand hSge haRc hbRc hφ hφc hφW).mono_set
      fun _ h ↦ show s _ ≤ _ from not_lt.1 h
  have hsum : Integrable (fun p ↦ S.indicator WL p + Sᶜ.indicator WR p)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (iL.integrable_indicator hS).add (iR.integrable_indicator hSc)
  have hpt : (fun p : ℝ × ℝ ↦
      fderiv ℝ φ p (1, 0) * (if p.2 < s p.1 then aL p else aR p) +
        fderiv ℝ φ p (0, 1) * (if p.2 < s p.1 then bL p else bR p)) =
      fun p ↦ S.indicator WL p + Sᶜ.indicator WR p := by
    funext p
    by_cases hp : p.2 < s p.1 <;> simp [S, WL, WR, Set.indicator, hp]
  have hLeq : ∫ t, ∫ x in Iio (s t), WL (t, x) = ∫ p, S.indicator WL p :=
    integral_integral_eq_integral_indicator (T := fun t ↦ Iio (s t))
      (fun _ ↦ measurableSet_Iio) hS iL
  have hReq : ∫ t, ∫ x in Ici (s t), WR (t, x) = ∫ p, Sᶜ.indicator WR p := by
    have hSc' : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ici (s p.1)} := by
      convert hSc using 1; ext p; simp [S]
    have iR' : IntegrableOn WR {p : ℝ × ℝ | p.2 ∈ Ici (s p.1)} := by
      convert iR using 1; ext p; simp [S]
    convert integral_integral_eq_integral_indicator (T := fun t ↦ Ici (s t))
      (fun _ ↦ measurableSet_Ici) hSc' iR' using 2
    ext p; congr 1; ext q; simp [S]
  calc ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
          fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x)))
      = ∫ p, (S.indicator WL p + Sᶜ.indicator WR p) := by
        rw [Measure.volume_eq_prod, integral_prod _ hsum]
        congr 1 with t; congr 1 with x; exact congrFun hpt (t, x)
    _ = (∫ p, S.indicator WL p) + ∫ p, Sᶜ.indicator WR p :=
        integral_add (iL.integrable_indicator hS) (iR.integrable_indicator hSc)
    _ = (∫ t, ∫ x in Iio (s t), WL (t, x)) + ∫ t, ∫ x in Ioi (s t), WR (t, x) := by
        rw [← hLeq, ← hReq]
        simp_rw [integral_Ici_eq_integral_Ioi]

/-- **The divergence of a field jumping across a `C¹` curve.** Let `(A, B)` equal `(aL, bL)` on
`x < s t` and `(aR, bR)` on `x ≥ s t`, where `aL`, `bL` are `C¹` on `W ∩ {x < s t}` with continuous
extensions to `W ∩ {x ≤ s t}`, and `aR`, `bR` are `C¹` on `W ∩ {x > s t}` with continuous
extensions to `W ∩ {x ≥ s t}`. For a `C¹` test function `φ` with compact support in `W`, assuming
the two bulk residuals `(∂ₜaL + ∂ₓbL) φ` and `(∂ₜaR + ∂ₓbR) φ` are integrable on the respective
open sides, `∫∫ (∂ₜφ A + ∂ₓφ B)` is the integral along the curve of `φ` times
`(bL - bR) - s' (aL - aR)`, minus the integrals of the two bulk residuals. -/
theorem integral_integral_fderiv_mul_piecewise_eq (hs : ContDiff ℝ 1 s) (hW : IsOpen W)
    (haL : ContDiffOn ℝ 1 aL (W ∩ {p | p.2 < s p.1}))
    (haLc : ContinuousOn aL (W ∩ {p | p.2 ≤ s p.1}))
    (haR : ContDiffOn ℝ 1 aR (W ∩ {p | s p.1 < p.2}))
    (haRc : ContinuousOn aR (W ∩ {p | s p.1 ≤ p.2}))
    (hbL : ContDiffOn ℝ 1 bL (W ∩ {p | p.2 < s p.1}))
    (hbLc : ContinuousOn bL (W ∩ {p | p.2 ≤ s p.1}))
    (hbR : ContDiffOn ℝ 1 bR (W ∩ {p | s p.1 < p.2}))
    (hbRc : ContinuousOn bR (W ∩ {p | s p.1 ≤ p.2}))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W)
    (hrL : IntegrableOn (fun p ↦ (fderiv ℝ aL p (1, 0) + fderiv ℝ bL p (0, 1)) * φ p)
      {p | p.2 < s p.1})
    (hrR : IntegrableOn (fun p ↦ (fderiv ℝ aR p (1, 0) + fderiv ℝ bR p (0, 1)) * φ p)
      {p | s p.1 < p.2}) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * (if x < s t then aL (t, x) else aR (t, x)) +
        fderiv ℝ φ (t, x) (0, 1) * (if x < s t then bL (t, x) else bR (t, x))) =
      (∫ t, (bL (t, s t) - bR (t, s t) - deriv s t * (aL (t, s t) - aR (t, s t))) * φ (t, s t)) -
        (∫ t, ∫ x in Iio (s t), (fderiv ℝ aL (t, x) (1, 0) + fderiv ℝ bL (t, x) (0, 1)) *
          φ (t, x)) -
        ∫ t, ∫ x in Ioi (s t), (fderiv ℝ aR (t, x) (1, 0) + fderiv ℝ bR (t, x) (0, 1)) *
          φ (t, x) := by
  have hsc := hs.continuous
  have jL : Integrable fun t ↦ (bL (t, s t) - deriv s t * aL (t, s t)) * φ (t, s t) :=
    integrable_curve_mul (c := fun p ↦ bL p - deriv s p.1 * aL p) hsc
      (hbLc.sub ((hs.continuous_deriv le_rfl).continuousOn.comp continuousOn_fst (mapsTo_univ _ _)
        |>.mul haLc)) (fun t h ↦ ⟨h, show (t, s t).2 ≤ s (t, s t).1 from le_rfl⟩)
      hφ.continuous hφc hφW
  have jR : Integrable fun t ↦ (-bR (t, s t) + deriv s t * aR (t, s t)) * φ (t, s t) :=
    integrable_curve_mul (c := fun p ↦ -bR p + deriv s p.1 * aR p) hsc
      (hbRc.neg.add ((hs.continuous_deriv le_rfl).continuousOn.comp continuousOn_fst
        (mapsTo_univ _ _) |>.mul haRc))
      (fun t h ↦ ⟨h, show s (t, s t).1 ≤ (t, s t).2 from le_rfl⟩)
      hφ.continuous hφc hφW
  rw [integral_integral_piecewise_split hsc haLc haRc hbLc hbRc hφ hφc hφW,
    integral_integral_Iio_fderiv_mul_eq hs hW haL haLc hbL hbLc hφ hφc hφW hrL,
    integral_integral_Ioi_fderiv_mul_eq hs hW haR haRc hbR hbRc hφ hφc hφW hrR,
    show ∫ t, (bL (t, s t) - bR (t, s t) - deriv s t * (aL (t, s t) - aR (t, s t))) * φ (t, s t) =
      (∫ t, (bL (t, s t) - deriv s t * aL (t, s t)) * φ (t, s t)) +
        ∫ t, (-bR (t, s t) + deriv s t * aR (t, s t)) * φ (t, s t) by
        rw [← integral_add jL jR]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; ring)]
  ring

/-- **Integration by parts against a test function.** For `a`, `b` that are `C¹` on an open set
`W` and a `C¹` test function `φ` with compact support in `W`,
`∫∫ (∂ₜφ a + ∂ₓφ b) = -∫ (∂ₜa + ∂ₓb) φ`. -/
theorem integral_integral_fderiv_mul_eq_neg {a b φ : ℝ × ℝ → ℝ} (hW : IsOpen W)
    (ha : ContDiffOn ℝ 1 a W) (hb : ContDiffOn ℝ 1 b W) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x)) =
      -∫ p, (fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1)) * φ p := by
  have hint_l (c : ℝ × ℝ → ℝ) (hc : ContinuousOn c W) (v : ℝ × ℝ) :
      Integrable fun p ↦ fderiv ℝ φ p v * c p := by
    have hcont : Continuous fun p ↦ fderiv ℝ φ p v * c p := by
      simpa [smul_eq_mul, mul_comm] using
        (continuous_fderiv_apply hφ v).smul_of_continuousOn_of_tsupport_subset
          ((tsupport_fderiv_apply_subset ℝ v).trans hφW) hc
    exact hcont.integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ v).mul_right
  have hint_r (c : ℝ × ℝ → ℝ) (hc : ContDiffOn ℝ 1 c W) (v : ℝ × ℝ) :
      Integrable fun p ↦ fderiv ℝ c p v * φ p := by
    have hcont : Continuous fun p ↦ fderiv ℝ c p v * φ p := by
      simpa [smul_eq_mul] using
        hφ.continuous.smul_of_continuousOn_of_tsupport_subset hφW
          (continuousOn_fderiv_apply hW hc v)
    exact hcont.integrable_of_hasCompactSupport hφc.mul_left
  have i₁ := hint_l a ha.continuousOn (1, 0)
  have i₂ := hint_l b hb.continuousOn (0, 1)
  have hsum : Integrable (fun p ↦ fderiv ℝ φ p (1, 0) * a p + fderiv ℝ φ p (0, 1) * b p)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact i₁.add i₂
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hA : ∫ p, a p * fderiv ℝ φ p (1, 0) = -∫ p, fderiv ℝ a p (1, 0) * φ p :=
    integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
      (ContinuousLinearMap.mul ℝ ℝ) (fun x hx ↦ ha.contDiffAt (hW.mem_nhds (hφW hx))) hφ hφc (1, 0)
  have hB : ∫ p, b p * fderiv ℝ φ p (0, 1) = -∫ p, fderiv ℝ b p (0, 1) * φ p :=
    integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
      (ContinuousLinearMap.mul ℝ ℝ) (fun x hx ↦ hb.contDiffAt (hW.mem_nhds (hφW hx))) hφ hφc (0, 1)
  calc ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) * a (t, x) + fderiv ℝ φ (t, x) (0, 1) * b (t, x))
      = ∫ p, (fderiv ℝ φ p (1, 0) * a p + fderiv ℝ φ p (0, 1) * b p) := by
        rw [Measure.volume_eq_prod, integral_prod _ hsum]
    _ = (∫ p, a p * fderiv ℝ φ p (1, 0)) + ∫ p, b p * fderiv ℝ φ p (0, 1) := by
        rw [integral_add i₁ i₂]
        simp_rw [mul_comm (fderiv ℝ φ _ _)]
    _ = -∫ p, (fderiv ℝ a p (1, 0) + fderiv ℝ b p (0, 1)) * φ p := by
        rw [hA, hB, ← neg_add, ← integral_add (hint_r a ha (1, 0)) (hint_r b hb (0, 1))]
        simp_rw [add_mul]

end TauCeti
