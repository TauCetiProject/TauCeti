/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Support

/-!
# The weak form of a conservation law in divergence form

Let `A, B : ℝ → ℝ → F` be fields with values in a real Banach space, `A` of class `C¹` near the
closed half-plane `t ≥ 0` and `B t` of class `C¹` for `t > 0`, satisfying the conservation law
`∂ₜA + ∂ₓB = 0` on `t > 0`. Integration by parts against a `C¹` test function `φ` of compact
support on `ℝ × ℝ` gives the weak form

`∫₀^∞ ∫ (∂ₜφ A + ∂ₓφ B) dx dt + ∫ φ(0, x) A(0, x) dx = 0`,

whose boundary term on `t = 0` carries the trace of `A`. This is the identity that the weak
solutions of `∂ₜu + ∂ₓf(u) = 0` (`A = u`, `B = f(u)`) and the entropy-admissible solutions
(`A = η(u)`, `B = q(u)`, with `≤ 0` in place of `= 0`) satisfy; for classical solutions it holds
with equality.

## Main results

* `TauCeti.integral_Ioi_integral_fderiv_smul_add_integral_smul_eq_zero`: the weak form of
  `∂ₜA + ∂ₓB = 0` on the half-plane `t > 0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- A function on `ℝ × ℝ` that is continuous on the closed half-plane `t ≥ 0` and vanishes off a
compact set is integrable on the open half-plane `t > 0`. -/
private theorem integrable_prod_restrict_Ioi {g : ℝ × ℝ → F} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hg : ContinuousOn g {z | 0 ≤ z.1}) (hgK : ∀ z ∉ K, g z = 0) :
    Integrable g ((volume.restrict (Ioi 0)).prod volume) := by
  have hH : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
  have h : IntegrableOn g {z : ℝ × ℝ | 0 ≤ z.1} (volume.prod volume) :=
    ((hg.mono inter_subset_right).integrableOn_compact (hK.inter_right hH)).of_forall_sdiff_eq_zero
      hH.measurableSet fun z hz ↦ hgK z fun hzK ↦ hz.2 ⟨hzK, hz.1⟩
  have hμ : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
      (volume.prod volume).restrict (Ioi 0 ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ]
  exact h.mono_set fun z hz ↦ le_of_lt hz.1

variable {φ : ℝ × ℝ → ℝ}

/-- The time part of the weak form, on a line `x = const`: if `A` is of class `C¹` at every point
`(t, x)` with `t ≥ 0`, then `∫₀^∞ ∂ₜ(φ A)(t, x) dt = -φ(0, x) A(0, x)` whenever the integrand is
integrable. -/
private theorem integral_Ioi_fderiv_smul_add_smul_eq_neg [CompleteSpace F] {A : ℝ → ℝ → F} {x : ℝ}
    (hA : ∀ t ≥ 0, ContDiffAt ℝ 1 (uncurry A) (t, x)) (hφ : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ)
    (hi : IntegrableOn (fun t ↦ fderiv ℝ φ (t, x) (1, 0) • A t x +
      φ (t, x) • fderiv ℝ (uncurry A) (t, x) (1, 0)) (Ioi 0)) :
    ∫ t in Ioi 0, (fderiv ℝ φ (t, x) (1, 0) • A t x +
      φ (t, x) • fderiv ℝ (uncurry A) (t, x) (1, 0)) = -(φ (0, x) • A 0 x) := by
  have hline : Continuous fun t : ℝ ↦ (t, x) := continuous_id.prodMk continuous_const
  have hcA0 : ContinuousAt (fun t ↦ A t x) 0 :=
    (hA 0 le_rfl).continuousAt.comp (f := fun t : ℝ ↦ (t, x)) hline.continuousAt
  have hcont : ContinuousAt (fun t ↦ φ (t, x) • A t x) 0 :=
    (hφ.continuous.comp hline).continuousAt.smul hcA0
  have hlim : Tendsto (fun t ↦ φ (t, x) • A t x) atTop (nhds 0) :=
    ((hφs.comp_prodMk_left x).smul_right (f' := fun t ↦ A t x)).is_zero_at_infty.mono_left
      atTop_le_cocompact
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt (fun t ht ↦ ?_) hi hlim,
    zero_sub]
  exact ((hasDerivAt_slice_left (hφ.differentiable one_ne_zero (t, x))).smul
    (hasDerivAt_slice_left ((hA t (le_of_lt ht)).differentiableAt one_ne_zero))).congr_deriv
    (add_comm _ _)

/-- The space part of the weak form, on a line `t = const`: for `g` of class `C¹`,
`∫ ∂ₓ(φ g)(t, x) dx = 0`, so adding `∂ₓ(φ g)(t, ·)` to an integrable function does not change its
integral. -/
private theorem integral_add_fderiv_smul_add_smul_deriv {g h : ℝ → F} (hg : ContDiff ℝ 1 g)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) (t : ℝ) (hh : Integrable h) :
    ∫ x, (h x + (fderiv ℝ φ (t, x) (0, 1) • g x + φ (t, x) • deriv g x)) = ∫ x, h x := by
  have hslice : Continuous fun x : ℝ ↦ (t, x) := continuous_const.prodMk continuous_id
  have hsupp := hφs.comp_prodMk_right t
  have hi : Integrable fun x ↦ fderiv ℝ φ (t, x) (0, 1) • g x + φ (t, x) • deriv g x :=
    (((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hslice).smul
      hg.continuous).add ((hφ.continuous.comp hslice).smul (hg.continuous_deriv le_rfl)))
      |>.integrable_of_hasCompactSupport
        (((hφs.fderiv_apply ℝ _).comp_prodMk_right t).smul_right.add hsupp.smul_right)
  rw [integral_add hh hi, integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x ↦ φ (t, x) • g x) (fun x ↦ ((hasDerivAt_slice_right
      (hφ.differentiable one_ne_zero (t, x))).smul ((hg.differentiable one_ne_zero x).hasDerivAt))
      |>.congr_deriv (add_comm _ _)) hi ((hφ.continuous.comp hslice).smul hg.continuous
      |>.integrable_of_hasCompactSupport hsupp.smul_right), add_zero]

/-- **The weak form of a conservation law.** Let `A, B : ℝ → ℝ → F`, with `(t, x) ↦ A t x` of
class `C¹` at every point of the closed half-plane `t ≥ 0` and `B t` of class `C¹` for every
`t > 0`, satisfy `∂ₜA + ∂ₓB = 0` on `t > 0`. Then for every `C¹` test function `φ` of compact
support on `ℝ × ℝ`,
`∫₀^∞ ∫ (∂ₜφ A + ∂ₓφ B) dx dt + ∫ φ(0, x) A(0, x) dx = 0`. -/
theorem integral_Ioi_integral_fderiv_smul_add_integral_smul_eq_zero
    {A B : ℝ → ℝ → F} (hA : ∀ z : ℝ × ℝ, 0 ≤ z.1 → ContDiffAt ℝ 1 (uncurry A) z)
    (hB : ∀ t > 0, ContDiff ℝ 1 (B t))
    (hAB : ∀ t > 0, ∀ x, deriv (fun s ↦ A s x) t + deriv (B t) x = 0)
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • A t x + fderiv ℝ φ (t, x) (0, 1) • B t x)) +
      ∫ x, φ (0, x) • A 0 x = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  -- `g = ∂ₜ(φ A)` is continuous on the closed half-plane, so integrable on `t > 0`.
  set At : ℝ × ℝ → F := fun z ↦ fderiv ℝ (uncurry A) z (1, 0)
  have hcA : ContinuousOn (uncurry A) {z | 0 ≤ z.1} := fun z hz ↦
    (hA z hz).continuousAt.continuousWithinAt
  have hcAt : ContinuousOn At {z | 0 ≤ z.1} := fun z hz ↦
    (((hA z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  set g : ℝ × ℝ → F := fun z ↦ fderiv ℝ φ z (1, 0) • uncurry A z + φ z • At z
  have hcg : ContinuousOn g {z | 0 ≤ z.1} :=
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.smul hcA).add
      (hφ.continuous.continuousOn.smul hcAt)
  have hg : Integrable g ((volume.restrict (Ioi 0)).prod volume) :=
    integrable_prod_restrict_Ioi hφs hcg fun z hz ↦ by
      simp [g, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  -- For every `t > 0`, `∫ (∂ₜφ A + ∂ₓφ B) dx = ∫ g(t, x) dx`, since `∫ ∂ₓ(φ B) dx = 0` and
  -- `φ (∂ₜA + ∂ₓB) = 0`.
  have hspace : ∀ t ∈ Ioi (0 : ℝ),
      ∫ x, (fderiv ℝ φ (t, x) (1, 0) • A t x + fderiv ℝ φ (t, x) (0, 1) • B t x) =
        ∫ x, g (t, x) := by
    intro t ht
    have hx (x : ℝ) : fderiv ℝ φ (t, x) (1, 0) • A t x + fderiv ℝ φ (t, x) (0, 1) • B t x =
        g (t, x) + (fderiv ℝ φ (t, x) (0, 1) • B t x + φ (t, x) • deriv (B t) x) := by
      have hd : HasDerivAt (fun s ↦ A s x) (At (t, x)) t :=
        hasDerivAt_slice_left ((hA (t, x) (le_of_lt ht)).differentiableAt one_ne_zero)
      have h := hAB t ht x
      rw [hd.deriv] at h
      simp only [g, At, uncurry_apply_pair, eq_neg_of_add_eq_zero_right h, smul_neg]
      abel
    simp_rw [hx]
    exact integral_add_fderiv_smul_add_smul_deriv (hB t ht) hφ hφs t
      ((hcg.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ le_of_lt ht)
        |>.integrable_of_hasCompactSupport
          (((hφs.fderiv_apply ℝ _).comp_prodMk_right t).smul_right.add
            (hφs.comp_prodMk_right t).smul_right))
  -- For almost every `x`, `∫₀^∞ g(t, x) dt = -φ(0, x) A(0, x)`.
  have htime : ∀ᵐ x, ∫ t in Ioi 0, g (t, x) = -(φ (0, x) • A 0 x) :=
    hg.prod_left_ae.mono fun x hx ↦
      integral_Ioi_fderiv_smul_add_smul_eq_neg (fun t ht ↦ hA (t, x) ht) hφ hφs hx
  rw [setIntegral_congr_fun measurableSet_Ioi hspace, integral_integral_swap hg,
    integral_congr_ae htime, integral_neg, neg_add_cancel]

end TauCeti
