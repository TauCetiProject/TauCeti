/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Regularity.Linear
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Green.Directional

/-!
# Pointwise differentiable solutions of `\bar∂` equations

A map `u : ℂ → F` that is real differentiable at every point of an open set `Ω` has a pointwise
conjugate Wirtinger derivative `\bar∂u`, but neither of its real partial derivatives need be
locally integrable, so `u` need not be a Sobolev function. This file shows that local
integrability of the single combination `\bar∂u` suffices for `u` to solve `\bar∂u = \bar∂u` in the
sense of distributions (`TauCeti.hasWeakConjWirtingerDerivOn_of_differentiableAt`). For
`\bar∂u = 0` this shows that a complex differentiable map is weakly holomorphic, with no
continuity of its derivative assumed.

The proof is the rectangle form of the Cauchy–Green formula,
`Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable`, whose only integrability
hypothesis is on `i ∂ₓu - ∂ᵧu = 2 i \bar∂u`. Applied to a compactly supported map `w` on a square
whose boundary misses the support, it gives `∫ \bar∂w = 0`
(`TauCeti.integral_conjWirtingerDeriv_eq_zero_of_differentiable`). For a test function `φ` the
product `w = φ u` is such a map, and `\bar∂(φ u) = (\bar∂φ) u + φ \bar∂u` is the weak equation.

Consequently the regularity theory of distributional solutions applies to pointwise solutions. A
map that is differentiable at every point of `Ω` and solves the linear equation
`\bar∂u + a u + b \bar u = 0` there, with coefficients `a`, `b` Hölder continuous on the compact
subsets of `Ω`, is `C¹` on `Ω` with locally Hölder derivative
(`TauCeti.contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith`), by
`TauCeti.HasWeakConjWirtingerDerivOn.contDiffOn_one_of_linear_of_holderOnWith`.

## Main results

* `TauCeti.integral_conjWirtingerDeriv_eq_zero_of_differentiable`: `∫ \bar∂w = 0` for a compactly
  supported map, differentiable everywhere, with integrable `\bar∂w`.
* `TauCeti.hasWeakConjWirtingerDerivOn_of_differentiableAt`: a map differentiable at every point
  of `Ω`, with `\bar∂u` locally integrable on `Ω`, solves `\bar∂u = \bar∂u` weakly on `Ω`.
* `TauCeti.contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith`: pointwise solutions of
  linear Cauchy–Riemann equations with Hölder coefficients are `C¹`.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 4, Theorem 4 (Goursat's
  argument for rectangles).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B (elliptic regularity for the Cauchy–Riemann operator).
-/

public section

noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped NNReal ComplexConjugate

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The integral of `\bar∂` of a compactly supported differentiable map vanishes.** Let
`w : ℂ → F` be real differentiable at every point, with compact support and integrable `\bar∂w`.
Then `∫ \bar∂w = 0`. Neither real partial derivative of `w` needs to be integrable. -/
theorem integral_conjWirtingerDeriv_eq_zero_of_differentiable {w : ℂ → F}
    (hw : Differentiable ℝ w) (hc : HasCompactSupport w)
    (hg : Integrable fun z ↦ conjWirtingerDeriv w z 1) :
    ∫ z, conjWirtingerDeriv w z 1 = 0 := by
  set G : ℂ → F := fun z ↦ conjWirtingerDeriv w z 1
  -- a square `[-L, L]²` whose boundary misses the support of `w`
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set L : ℝ := |R| + 1
  have hL0 : 0 < L := by positivity
  have hfar (z : ℂ) (hz : L ≤ |z.re| ∨ L ≤ |z.im|) : z ∉ tsupport w := fun hmem ↦ by
    have h1 := mem_closedBall_zero_iff.1 (hR hmem)
    have h2 := Complex.abs_re_le_norm z
    have h3 := Complex.abs_im_le_norm z
    have h4 := le_abs_self R
    rcases hz with hz | hz <;> linarith
  -- the rectangle form of the Cauchy–Green formula on the square: the boundary terms vanish
  have key := integral_boundary_rect_of_hasFDerivAt_real_off_countable w (fderiv ℝ w) ⟨-L, -L⟩
    ⟨L, L⟩ ∅ countable_empty hw.continuous.continuousOn (fun z _ ↦ (hw z).hasFDerivAt)
    (by simp_rw [I_smul_fderiv_apply_one_sub_fderiv_apply_I]; exact (hg.smul (2 * I)).integrableOn)
  have hside (x c : ℝ) (hc : |c| = L) : w (x + c * I) = 0 :=
    image_eq_zero_of_notMem_tsupport (hfar _ (Or.inr (by simp [hc])))
  have hside' (y c : ℝ) (hc : |c| = L) : w (c + y * I) = 0 :=
    image_eq_zero_of_notMem_tsupport (hfar _ (Or.inl (by simp [hc])))
  have habs : |-L| = L := by rw [abs_neg, abs_of_pos hL0]
  have habs' : |L| = L := abs_of_pos hL0
  simp only [hside _ _ habs, hside _ _ habs', hside' _ _ habs, hside' _ _ habs',
    intervalIntegral.integral_zero, sub_zero, smul_zero, add_zero,
    I_smul_fderiv_apply_one_sub_fderiv_apply_I, intervalIntegral.integral_smul] at key
  -- Fubini on the square, outside of which `G` vanishes
  have hsq : ∫ z, G z = ∫ x in -L..L, ∫ y in -L..L, G (x + y * I) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Green.verticalRegion (-L) L (fun _ ↦ -L) (fun _ ↦ L)) fun z hz ↦ ?_,
      Green.integral_verticalRegion continuousOn_const continuousOn_const hg.integrableOn]
    · simp only [intervalIntegral.integral_of_le (neg_le_self hL0.le),
        integral_Icc_eq_integral_Ioc, mk_eq_add_mul_I]
    · refine DFunLike.congr_fun (conjWirtingerDeriv_of_notMem_tsupport (hfar z ?_)) 1
      by_contra! h
      exact hz (Green.mem_verticalRegion.2 ⟨abs_le.1 h.1.le, abs_le.1 h.2.le⟩)
  rw [hsq]
  exact (smul_eq_zero.1 key.symm).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

/-- **Pointwise differentiable maps with locally integrable `\bar∂` solve `\bar∂` weakly.** If `u`
is real differentiable at every point of an open set `Ω` and its pointwise `\bar∂u` is locally
integrable on `Ω`, then `u` solves `\bar∂u = \bar∂u` in the sense of distributions on `Ω`. Neither
real partial derivative of `u` needs to be locally integrable. -/
theorem hasWeakConjWirtingerDerivOn_of_differentiableAt [CompleteSpace F] {Ω : Opens ℂ}
    {u : ℂ → F} (hu : ∀ z ∈ Ω, DifferentiableAt ℝ u z)
    (hg : LocallyIntegrableOn (fun z ↦ conjWirtingerDeriv u z 1) Ω) :
    HasWeakConjWirtingerDerivOn volume Ω u fun z ↦ conjWirtingerDeriv u z 1 := by
  have hul : LocallyIntegrableOn u Ω :=
    ContinuousOn.locallyIntegrableOn (fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt)
      Ω.isOpen.measurableSet
  refine hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hul, hg, fun φ ↦ ?_⟩
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hwΩ : tsupport (fun z ↦ (φ : ℂ → ℝ) z • u z) ⊆ Ω :=
    (tsupport_smul_subset_left _ _).trans φ.tsupport_subset
  -- `φ u` is differentiable inside `Ω`, and vanishes near every point outside `Ω`
  have hwd : Differentiable ℝ fun z ↦ (φ : ℂ → ℝ) z • u z := fun z ↦ by
    by_cases hz : z ∈ Ω
    · exact (hφ.differentiable one_ne_zero z).smul (hu z hz)
    · exact (HasFDerivAt.of_notMem_tsupport ℝ fun h ↦ hz (hwΩ h)).differentiableAt
  -- the product rule `\bar∂(φ u) = φ \bar∂u + (\bar∂φ) u`, with `\bar∂φ` written through the
  -- directional derivatives of `φ`
  have hformula (z : ℂ) : conjWirtingerDeriv (fun z ↦ (φ : ℂ → ℝ) z • u z) z 1 =
      (φ : ℂ → ℝ) z • conjWirtingerDeriv u z 1 + (2 : ℂ)⁻¹ •
        (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z + I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • u z)) := by
    rw [conjWirtingerDeriv_smul_apply_of_tsupport_subset hφ φ.tsupport_subset hu,
      conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv (hφ.differentiable one_ne_zero z)]
    simp only [smul_eq_mul, mul_one, ← Complex.coe_smul]
    module
  -- integrate the product rule
  have h1 : Integrable fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn hul φ 1
  have hI : Integrable fun z ↦ I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn hul φ I).smul I
  have hφg := φ.integrable_smul hg
  have h12 : Integrable fun z ↦ (2 : ℂ)⁻¹ • (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z +
      I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • u z)) := (h1.add hI).smul _
  have hzero := integral_conjWirtingerDeriv_eq_zero_of_differentiable hwd
    φ.hasCompactSupport.smul_right (by simp_rw [hformula]; exact hφg.add h12)
  simp_rw [hformula] at hzero
  rw [integral_add hφg h12, integral_smul, integral_add h1 hI, integral_smul] at hzero
  linear_combination (norm := module) (2 : ℂ) • hzero

/-- **Pointwise differentiable solutions of linear Cauchy–Riemann equations are `C¹`.** Let `u` be
real differentiable at every point of an open set `Ω` and solve `\bar∂u + a u + b \bar u = 0` at
every point of `Ω`, where the coefficients `a` and `b` are `α`-Hölder on every compact subset of
`Ω` for some `α > 0`. Then `u` is `C¹` on `Ω`, and its derivative is Hölder with exponent
`min α (1 / 2)` on every compact subset of `Ω`. -/
theorem contDiffOn_one_of_differentiableAt_of_linear_of_holderOnWith {Ω : Opens ℂ}
    {u a b : ℂ → ℂ} {α : ℝ≥0} (hα : 0 < α) (hu : ∀ z ∈ Ω, DifferentiableAt ℝ u z)
    (heq : ∀ z ∈ Ω, conjWirtingerDeriv u z 1 + a z * u z + b z * conj (u z) = 0)
    (ha : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C, HolderOnWith C α a K)
    (hb : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C, HolderOnWith C α b K) :
    ContDiffOn ℝ 1 u Ω ∧
      ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C, HolderOnWith C (min α 2⁻¹) (fderiv ℝ u) K := by
  have hdbar : EqOn (fun z ↦ conjWirtingerDeriv u z 1)
      (fun z ↦ -(a z * u z + b z * conj (u z))) Ω := fun z hz ↦ by
    linear_combination heq z hz
  have huc : ContinuousOn u Ω := fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt
  have hac := continuousOn_of_forall_isCompact_holderOnWith Ω.isOpen hα ha
  have hbc := continuousOn_of_forall_isCompact_holderOnWith Ω.isOpen hα hb
  have hg : ContinuousOn (fun z ↦ conjWirtingerDeriv u z 1) Ω :=
    (((hac.mul huc).add (hbc.mul (Complex.continuous_conj.comp_continuousOn huc))).neg).congr
      hdbar
  have hw := (hasWeakConjWirtingerDerivOn_of_differentiableAt hu
    (hg.locallyIntegrableOn Ω.isOpen.measurableSet)).congr_ae_deriv
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hdbar)
  obtain ⟨h1, -, h3⟩ := hw.contDiffOn_one_of_linear_of_holderOnWith hα huc ha hb
  exact ⟨h1, h3⟩

end TauCeti
