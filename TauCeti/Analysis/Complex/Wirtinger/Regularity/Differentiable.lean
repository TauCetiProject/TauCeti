/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Regularity.Linear
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Pointwise differentiable solutions of `\bar∂` equations

A map `u : ℂ → F` that is real differentiable at every point of an open set `Ω` has a pointwise
conjugate Wirtinger derivative `\bar∂u`, but neither of its real partial derivatives need be
locally integrable, so `u` need not be a Sobolev function. This file shows that continuity of the
single combination `\bar∂u` suffices for `u` to solve `\bar∂u = \bar∂u` in the sense of
distributions (`TauCeti.hasWeakConjWirtingerDerivOn_of_differentiableAt`). For `\bar∂u = 0` this
recovers Goursat's theorem: a complex differentiable map is holomorphic, with no continuity of its
derivative assumed.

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
  supported map, differentiable everywhere, with continuous `\bar∂w`.
* `TauCeti.hasWeakConjWirtingerDerivOn_of_differentiableAt`: a map differentiable at every point
  of `Ω`, with `\bar∂u` continuous on `Ω`, solves `\bar∂u = \bar∂u` weakly on `Ω`.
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

open Complex MeasureTheory Set TopologicalSpace LineDeriv
open scoped NNReal ComplexConjugate Distributions

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `\bar∂w` vanishes off the closed support of `w`. -/
private theorem conjWirtingerDeriv_apply_one_eq_zero_of_notMem_tsupport {w : ℂ → F} {z : ℂ}
    (hz : z ∉ tsupport w) : conjWirtingerDeriv w z 1 = 0 := by
  simp [conjWirtingerDeriv_apply, fderiv_of_notMem_tsupport ℝ hz]

/-- `i ∂ₓw - ∂ᵧw = 2 i \bar∂w`, the integrand of the rectangle form of the Cauchy–Green
formula. -/
private theorem I_smul_fderiv_apply_one_sub_fderiv_apply_I (w : ℂ → F) (z : ℂ) :
    I • fderiv ℝ w z 1 - fderiv ℝ w z I = (2 * I) • conjWirtingerDeriv w z 1 := by
  have h1 : (2 : ℂ) * I * 2⁻¹ = I := by field_simp
  rw [conjWirtingerDeriv_apply, smul_smul, h1, smul_add, smul_smul, I_mul_I, neg_one_smul,
    smul_eq_mul, mul_one, sub_eq_add_neg]

/-- An integrable function on `ℂ` vanishing where `L ≤ |re z|` or `L ≤ |im z|` has as integral its
iterated integral over the square `[-L, L]²`. -/
private theorem integral_eq_intervalIntegral_intervalIntegral {G : ℂ → F} (hG : Integrable G)
    {L : ℝ} (hL : 0 < L) (hG0 : ∀ z : ℂ, L ≤ |z.re| ∨ L ≤ |z.im| → G z = 0) :
    ∫ z, G z = ∫ x in -L..L, ∫ y in -L..L, G (x + y * I) := by
  have hout (t : ℝ) (ht : t ∉ Ioc (-L) L) : L ≤ |t| := by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hint : Integrable (fun p : ℝ × ℝ ↦ G (measurableEquivRealProd.symm p))
      (volume.prod volume) := by
    simpa only [Function.comp_def, Measure.volume_eq_prod] using
      (volume_preserving_equiv_real_prod.symm _).integrable_comp_emb
        measurableEquivRealProd.symm.measurableEmbedding |>.2 hG
  have hfib (x : ℝ) : ∫ y, G ⟨x, y⟩ = ∫ y in -L..L, G (x + y * I) := by
    have h0 (y : ℝ) (hy : y ∉ Ioc (-L) L) : G (x + y * I) = 0 :=
      hG0 _ (Or.inr (by simpa using hout y hy))
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    simp only [mk_eq_add_mul_I]
  rw [← (volume_preserving_equiv_real_prod.symm _).integral_comp', Measure.volume_eq_prod,
    integral_prod _ hint]
  simp only [measurableEquivRealProd_symm_apply, hfib]
  rw [intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : F)) fun y _ ↦
    hG0 _ (Or.inl (by simpa using hout x hx))]
  simp

/-- **The integral of `\bar∂` of a compactly supported differentiable map vanishes.** Let
`w : ℂ → F` be real differentiable at every point, with compact support and continuous `\bar∂w`.
Then `∫ \bar∂w = 0`. Neither real partial derivative of `w` needs to be integrable. -/
theorem integral_conjWirtingerDeriv_eq_zero_of_differentiable {w : ℂ → F}
    (hw : Differentiable ℝ w) (hc : HasCompactSupport w)
    (hg : Continuous fun z ↦ conjWirtingerDeriv w z 1) :
    ∫ z, conjWirtingerDeriv w z 1 = 0 := by
  set G : ℂ → F := fun z ↦ conjWirtingerDeriv w z 1
  have hGi : Integrable G := hg.integrable_of_hasCompactSupport <| hc.mono' fun z hz ↦ by
    by_contra h
    exact hz (conjWirtingerDeriv_apply_one_eq_zero_of_notMem_tsupport h)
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
  have hw0 (z : ℂ) (hz : L ≤ |z.re| ∨ L ≤ |z.im|) : w z = 0 :=
    image_eq_zero_of_notMem_tsupport (hfar z hz)
  have hI : (fun z ↦ I • fderiv ℝ w z 1 - fderiv ℝ w z I) = fun z ↦ (2 * I) • G z :=
    funext (I_smul_fderiv_apply_one_sub_fderiv_apply_I w)
  -- the rectangle form of the Cauchy–Green formula on the square: the boundary terms vanish
  have key := integral_boundary_rect_of_hasFDerivAt_real_off_countable w (fderiv ℝ w) ⟨-L, -L⟩
    ⟨L, L⟩ ∅ countable_empty hw.continuous.continuousOn (fun z _ ↦ (hw z).hasFDerivAt)
    (by rw [hI]; exact (hGi.smul (2 * I)).integrableOn)
  have hside (x c : ℝ) (hc : |c| = L) : w (x + c * I) = 0 := hw0 _ (Or.inr (by simp [hc]))
  have hside' (y c : ℝ) (hc : |c| = L) : w (c + y * I) = 0 := hw0 _ (Or.inl (by simp [hc]))
  have habs : |-L| = L := by rw [abs_neg, abs_of_pos hL0]
  have habs' : |L| = L := abs_of_pos hL0
  simp only [hside _ _ habs, hside _ _ habs', hside' _ _ habs, hside' _ _ habs',
    intervalIntegral.integral_zero, sub_zero, smul_zero, add_zero,
    I_smul_fderiv_apply_one_sub_fderiv_apply_I, intervalIntegral.integral_smul] at key
  rw [integral_eq_intervalIntegral_intervalIntegral hGi hL0 fun z hz ↦
    conjWirtingerDeriv_apply_one_eq_zero_of_notMem_tsupport (hfar z hz)]
  exact (smul_eq_zero.1 key.symm).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

/-- `\bar∂w` of a map `w` has closed support inside that of `w`. -/
private theorem tsupport_conjWirtingerDeriv_apply_one_subset (w : ℂ → F) :
    tsupport (fun z ↦ conjWirtingerDeriv w z 1) ⊆ tsupport w :=
  closure_minimal (fun z hz ↦ by
    by_contra h
    exact hz (conjWirtingerDeriv_apply_one_eq_zero_of_notMem_tsupport h)) isClosed_closure

/-- **The product rule for a test function.** For `u` real differentiable at every point of an
open set `Ω` and a test function `φ` on `Ω`, the product `φ u` is differentiable everywhere, with
`\bar∂(φ u) = (\bar∂φ) u + φ \bar∂u`. -/
private theorem differentiable_and_conjWirtingerDeriv_smul {Ω : Opens ℂ} {u : ℂ → F}
    (hu : ∀ z ∈ Ω, DifferentiableAt ℝ u z) (φ : 𝓓(Ω, ℝ)) :
    Differentiable ℝ (fun z ↦ (φ : ℂ → ℝ) z • u z) ∧ ∀ z,
      conjWirtingerDeriv (fun z ↦ (φ : ℂ → ℝ) z • u z) z 1 =
        (2 : ℂ)⁻¹ • (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z +
          I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • u z)) +
        (φ : ℂ → ℝ) z • conjWirtingerDeriv u z 1 := by
  have hφd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have hwΩ : tsupport (fun z ↦ (φ : ℂ → ℝ) z • u z) ⊆ Ω :=
    (tsupport_smul_subset_left _ _).trans φ.tsupport_subset
  have hw_at (z : ℂ) (hz : z ∈ Ω) : HasFDerivAt (fun z ↦ (φ : ℂ → ℝ) z • u z)
      ((φ : ℂ → ℝ) z • fderiv ℝ u z + (fderiv ℝ (φ : ℂ → ℝ) z).smulRight (u z)) z :=
    (hφd z).hasFDerivAt.smul (hu z hz).hasFDerivAt
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ Ω
    · exact (hw_at z hz).differentiableAt
    · exact (HasFDerivAt.of_notMem_tsupport ℝ fun h ↦ hz (hwΩ h)).differentiableAt
  rw [(hφd z).lineDeriv_eq_fderiv, (hφd z).lineDeriv_eq_fderiv]
  by_cases hz : z ∈ Ω
  · rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, (hw_at z hz).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one,
      ← Complex.coe_smul]
    module
  · -- off `Ω`, both `φ` and `φ u` vanish near `z`
    have hφz : z ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hz (φ.tsupport_subset h)
    rw [conjWirtingerDeriv_apply_one_eq_zero_of_notMem_tsupport fun h ↦ hz (hwΩ h),
      fderiv_of_notMem_tsupport ℝ hφz, image_eq_zero_of_notMem_tsupport hφz]
    simp

/-- **Pointwise differentiable maps with continuous `\bar∂` solve `\bar∂` weakly.** If `u` is real
differentiable at every point of an open set `Ω` and its pointwise `\bar∂u` is continuous on `Ω`,
then `u` solves `\bar∂u = \bar∂u` in the sense of distributions on `Ω`. Neither real partial
derivative of `u` needs to be locally integrable. -/
theorem hasWeakConjWirtingerDerivOn_of_differentiableAt [CompleteSpace F] {Ω : Opens ℂ}
    {u : ℂ → F} (hu : ∀ z ∈ Ω, DifferentiableAt ℝ u z)
    (hg : ContinuousOn (fun z ↦ conjWirtingerDeriv u z 1) Ω) :
    HasWeakConjWirtingerDerivOn volume Ω u fun z ↦ conjWirtingerDeriv u z 1 := by
  have huc : ContinuousOn u Ω := fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt
  have hul : LocallyIntegrableOn u Ω := huc.locallyIntegrableOn Ω.isOpen.measurableSet
  have hgl : LocallyIntegrableOn (fun z ↦ conjWirtingerDeriv u z 1) Ω :=
    hg.locallyIntegrableOn Ω.isOpen.measurableSet
  refine hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hul, hgl, fun φ ↦ ?_⟩
  obtain ⟨hwd, hformula⟩ := differentiable_and_conjWirtingerDeriv_smul hu φ
  -- `\bar∂(φ u)` is continuous: it is continuous on `Ω` and supported in `tsupport φ ⊆ Ω`
  have hcont : Continuous fun z ↦ conjWirtingerDeriv (fun z ↦ (φ : ℂ → ℝ) z • u z) z 1 := by
    refine ContinuousOn.continuous_of_tsupport_subset ?_ Ω.isOpen
      ((tsupport_conjWirtingerDeriv_apply_one_subset _).trans
        ((tsupport_smul_subset_left _ _).trans φ.tsupport_subset))
    simp_rw [hformula, (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
    have hφ1 : Continuous fun z ↦ fderiv ℝ (φ : ℂ → ℝ) z := φ.contDiff.continuous_fderiv (by simp)
    exact ((((hφ1.clm_apply continuous_const).continuousOn.smul huc).add
      (continuousOn_const.smul ((hφ1.clm_apply continuous_const).continuousOn.smul
        huc))).const_smul _).add (φ.continuous.continuousOn.smul hg)
  have hzero := integral_conjWirtingerDeriv_eq_zero_of_differentiable hwd
    φ.hasCompactSupport.smul_right hcont
  -- integrate the product rule
  have h1 : Integrable fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn hul φ 1
  have hI : Integrable fun z ↦ I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn hul φ I).smul I
  have h12 : Integrable fun z ↦ (2 : ℂ)⁻¹ • (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z +
      I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • u z)) := (h1.add hI).smul _
  simp_rw [hformula] at hzero
  rw [integral_add h12 (φ.integrable_smul hgl), integral_smul, integral_add h1 hI,
    integral_smul] at hzero
  have h2 : (2 : ℂ)⁻¹ * -2 = -1 := by norm_num
  rw [← sub_eq_zero, ← smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), smul_sub,
    smul_smul, h2, neg_one_smul, sub_neg_eq_add]
  exact hzero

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
  have hw := (hasWeakConjWirtingerDerivOn_of_differentiableAt hu hg).congr_ae_deriv
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hdbar)
  obtain ⟨h1, -, h3⟩ := hw.contDiffOn_one_of_linear_of_holderOnWith hα huc ha hb
  exact ⟨h1, h3⟩

end TauCeti
