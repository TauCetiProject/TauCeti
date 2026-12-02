/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.NormalOperator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regularizing kernel elements of the model normal operator of an orbit torus

Let `D u = ∂s u + (J₀ ∂t u + S(t) u)` be the model normal operator of an orbit torus
(`TauCeti.orbitTorusOperator`), acting on maps `u : ℝ × ℝ → V`, with `J₀² = -1` and a `C¹` path
`S` of operators depending on `t` only. Its kernel is described in
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.NormalOperator` for `C²` maps twisted
by signs `ε₁` in `s` and `ε₂` in `t`, while the Fredholm realizations of normal operators see their
kernel as `C¹` maps. This file closes the gap: a nonzero `C¹` kernel element twisted by `ε₁`
and `ε₂` produces a nonzero `C²` kernel element with the same twists
(`TauCeti.exists_contDiff_two_ne_zero_orbitTorusOperator_eq_zero_of_contDiff_one`).

The operator does not depend on `s`, so it commutes with averaging in `s`. For a smooth compactly
supported weight `ρ`, the average

`u_ρ (s, t) = ∫ ρ(σ) u (s - σ, t) dσ`

is again a `C¹` kernel element with the same twists. Its `s`-derivative is, after an integration
by parts, the average of `u` against `ρ'`, a `C¹` map; and the equation
`J₀ ∂t u_ρ = -∂s u_ρ - S(t) u_ρ` with `J₀⁻¹ = -J₀` shows that its `t`-derivative is `C¹` as well.
So `u_ρ` is `C²`. If every such average vanished, `u` would vanish by the fundamental lemma of the
calculus of variations (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`). No regularity in `t`
beyond `C¹` is gained or needed: the twists and the equation in `t` are inherited, not smoothed.

## Main results

* `TauCeti.exists_contDiff_two_ne_zero_orbitTorusOperator_eq_zero_of_contDiff_one`: a nonzero
  `C¹` kernel element of `D` twisted by `ε₁` and `ε₂` gives a nonzero `C²` one with the same
  twists.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983,
  Theorem 1.3.2 (regularization by convolution); here the convolution is in one variable only.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J₀ : V →L[ℝ] V} {S : ℝ → V →L[ℝ] V} {u : ℝ × ℝ → V} {ρ : ℝ → ℝ} {ε₁ ε₂ ℓ d : ℝ}

/-- The average `∫ ρ(σ) u (z + (-σ, 0)) dσ` of `u` in its first variable against the weight `ρ`. -/
private def fstAverage (ρ : ℝ → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  ∫ σ, ρ σ • u (z + (-σ, 0))

/-- The integrand of an average of a continuous map is integrable. -/
private theorem integrable_smul_comp {g : ℝ → V} (hρc : Continuous ρ) (hρ : HasCompactSupport ρ)
    (hg : Continuous g) : Integrable fun σ ↦ ρ σ • g σ :=
  (hρc.smul hg).integrable_of_hasCompactSupport (hρ.smul_right)

/-- An average only sees the support of the weight. -/
private theorem integral_eq_setIntegral_tsupport (g : ℝ → V) :
    ∫ σ, ρ σ • g σ = ∫ σ in tsupport ρ, ρ σ • g σ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun σ hσ ↦ by
    rw [image_eq_zero_of_notMem_tsupport hσ, zero_smul]).symm

/-- The integrand of an average, as a function of the point and the variable of integration. -/
private theorem contDiff_uncurry_smul_comp {n : ℕ∞} (hρ : ContDiff ℝ n ρ)
    (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (Function.uncurry fun (z : ℝ × ℝ) (σ : ℝ) ↦ ρ σ • u (z + (-σ, 0))) :=
  (hρ.comp contDiff_snd).smul
    (hu.comp (contDiff_fst.add ((contDiff_snd.neg).prodMk contDiff_const)))

/-- The derivative of a translate of a differentiable map, scaled by a constant. -/
private theorem fderiv_smul_comp_add (hu : Differentiable ℝ u) (r : ℝ) (c x : ℝ × ℝ) :
    fderiv ℝ (fun x ↦ r • u (x + c)) x = r • fderiv ℝ u (x + c) := by
  have h : DifferentiableAt ℝ (fun y ↦ u (y + c)) x :=
    (hu (x + c)).comp x (differentiableAt_id.add_const c)
  rw [fderiv_fun_const_smul h, fderiv_comp_add_right]

/-- An average of a `C¹` map against a `C¹` compactly supported weight is `C¹`. -/
private theorem contDiff_fstAverage (hρ : ContDiff ℝ 1 ρ) (hρs : HasCompactSupport ρ)
    (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (fstAverage ρ u) := by
  have h : fstAverage ρ u = fun z ↦ ∫ σ in tsupport ρ, ρ σ • u (z + (-σ, 0)) :=
    funext fun z ↦ integral_eq_setIntegral_tsupport _
  rw [h]
  exact ContDiff.parametric_integral hρs.isCompact subset_rfl hρs.isCompact.measure_ne_top
    (contDiff_uncurry_smul_comp (n := 1) hρ hu)

/-- **Differentiation under the average.** The derivative of an average of a `C¹` map in a
direction `w` is the average of the derivatives of the map in the direction `w`. -/
private theorem fderiv_fstAverage_apply (hρ : ContDiff ℝ 1 ρ) (hρs : HasCompactSupport ρ)
    (hu : ContDiff ℝ 1 u) (z w : ℝ × ℝ) :
    fderiv ℝ (fstAverage ρ u) z w = ∫ σ, ρ σ • fderiv ℝ u (z + (-σ, 0)) w := by
  have h : fstAverage ρ u = fun z ↦ ∫ σ in tsupport ρ, ρ σ • u (z + (-σ, 0)) :=
    funext fun z ↦ integral_eq_setIntegral_tsupport _
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (u := univ) Filter.univ_mem
    hρs.isCompact hρs.isCompact.measure_ne_top subset_rfl
    (contDiff_uncurry_smul_comp (n := 1) hρ hu).contDiffOn (x₀ := z)
  rw [h, hd.fderiv, ContinuousLinearMap.integral_apply, integral_eq_setIntegral_tsupport]
  · refine setIntegral_congr_fun (isClosed_tsupport ρ).measurableSet fun σ _ ↦ ?_
    rw [fderiv_smul_comp_add (hu.differentiable one_ne_zero)]
    rfl
  · refine ContinuousOn.integrableOn_compact hρs.isCompact (Continuous.continuousOn ?_)
    simp_rw [fderiv_smul_comp_add (hu.differentiable one_ne_zero)]
    exact hρ.continuous.smul ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_neg.prodMk continuous_const)))

/-- **The `s`-derivative of an average.** After an integration by parts in `σ`, the derivative
of an average of a `C¹` map in the direction `(1, 0)` is the average against the derivative of the
weight. -/
private theorem fderiv_fstAverage_apply_one_zero (hρ : ContDiff ℝ 2 ρ) (hρs : HasCompactSupport ρ)
    (hu : ContDiff ℝ 1 u) (z : ℝ × ℝ) :
    fderiv ℝ (fstAverage ρ u) z (1, 0) = fstAverage (deriv ρ) u z := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  rw [fderiv_fstAverage_apply hρ1 hρs hu, fstAverage]
  -- The map `g σ = u (z + (-σ, 0))` has derivative `-∂s u (z + (-σ, 0))`.
  set g : ℝ → V := fun σ ↦ u (z + (-σ, 0))
  have hg (σ : ℝ) : HasDerivAt g (-fderiv ℝ u (z + (-σ, 0)) (1, 0)) σ := by
    have hl : HasDerivAt (fun σ : ℝ ↦ z + (-σ, 0)) (-1, 0) σ := by
      have he : (fun σ : ℝ ↦ z + (-σ, 0)) = fun σ ↦ z + σ • ((-1 : ℝ), (0 : ℝ)) := by
        funext σ
        simp
      rw [he]
      simpa using ((hasDerivAt_id σ).smul_const ((-1 : ℝ), (0 : ℝ))).const_add z
    have := ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt σ hl
    rwa [show ((-1 : ℝ), (0 : ℝ)) = -(1, 0) by simp, map_neg] at this
  have hgc : Continuous g :=
    hu.continuous.comp (continuous_const.add (continuous_neg.prodMk continuous_const))
  have hg'c : Continuous fun σ ↦ -fderiv ℝ u (z + (-σ, 0)) (1, 0) :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.add (continuous_neg.prodMk continuous_const))).neg
  have hρ'c : Continuous (deriv ρ) := hρ.continuous_deriv (by norm_num)
  have hibp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (u := ρ) (v := g) (u' := deriv ρ)
    (v' := fun σ ↦ -fderiv ℝ u (z + (-σ, 0)) (1, 0))
    (fun σ _ ↦ ((hρ1.differentiable one_ne_zero) σ).hasDerivAt) (fun σ _ ↦ hg σ)
    (integrable_smul_comp hρ.continuous hρs hg'c)
    (integrable_smul_comp hρ'c hρs.deriv hgc) (integrable_smul_comp hρ.continuous hρs hgc)
  simp only [ContinuousLinearMap.lsmul_apply, smul_neg, integral_neg, neg_inj] at hibp
  exact hibp

/-- **Averages commute with the operator.** The operator `D` does not depend on `s`, so the
average of a `C¹` kernel element of `D` is a kernel element. -/
private theorem orbitTorusOperator_fstAverage [CompleteSpace V] (hρ : ContDiff ℝ 1 ρ)
    (hρs : HasCompactSupport ρ)
    (hu : ContDiff ℝ 1 u) (hD : ∀ z, orbitTorusOperator J₀ S u z = 0)
    (z : ℝ × ℝ) : orbitTorusOperator J₀ S (fstAverage ρ u) z = 0 := by
  have hl : Continuous fun σ : ℝ ↦ z + (-σ, 0) :=
    continuous_const.add (continuous_neg.prodMk continuous_const)
  have hderiv (w : ℝ × ℝ) : Continuous fun σ ↦ fderiv ℝ u (z + (-σ, 0)) w :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hl
  have hi₁ := integrable_smul_comp hρ.continuous hρs (hderiv stdComplexLineReal)
  have hi₂ := integrable_smul_comp hρ.continuous hρs (hderiv stdComplexLineImag)
  have hi₃ : Integrable fun σ ↦ ρ σ • u (z + (-σ, 0)) :=
    integrable_smul_comp hρ.continuous hρs (hu.continuous.comp hl)
  have hi₄ : Integrable fun σ ↦ J₀ (ρ σ • fderiv ℝ u (z + (-σ, 0)) stdComplexLineImag) +
      S z.2 (ρ σ • u (z + (-σ, 0))) :=
    (J₀.integrable_comp hi₂).add ((S z.2).integrable_comp hi₃)
  rw [orbitTorusOperator_apply, fderiv_fstAverage_apply hρ hρs hu,
    fderiv_fstAverage_apply hρ hρs hu, fstAverage, ← J₀.integral_comp_comm hi₂,
    ← (S z.2).integral_comp_comm hi₃,
    ← integral_add (J₀.integrable_comp hi₂) ((S z.2).integrable_comp hi₃),
    ← integral_add hi₁ hi₄]
  rw [← integral_zero ℝ V]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  have h := hD (z + (-σ, 0))
  rw [orbitTorusOperator_apply] at h
  simp only [map_smul, ← smul_add, Prod.snd_add, add_zero] at h ⊢
  rw [h, smul_zero]

/-- An average of a map twisted by `ε₁` in `s` is twisted by `ε₁` in `s`. -/
private theorem fstAverage_add_fst (hs : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t)) (s t : ℝ) :
    fstAverage ρ u (s + ℓ, t) = ε₁ • fstAverage ρ u (s, t) := by
  rw [fstAverage, fstAverage, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  simp only [Prod.mk_add_mk, add_zero]
  rw [show s + ℓ + -σ = s + -σ + ℓ by ring, hs, smul_comm]

/-- An average of a map twisted by `ε₂` in `t` is twisted by `ε₂` in `t`. -/
private theorem fstAverage_add_snd (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t)) (s t : ℝ) :
    fstAverage ρ u (s, t + d) = ε₂ • fstAverage ρ u (s, t) := by
  rw [fstAverage, fstAverage, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  simp only [Prod.mk_add_mk, add_zero]
  rw [ht, smul_comm]

/-- **Averages detect nonzero maps.** If every average of a continuous map against a smooth
compactly supported weight vanishes, the map vanishes. -/
private theorem eq_zero_of_forall_fstAverage_eq_zero [CompleteSpace V] (hu : Continuous u)
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → fstAverage ρ u = 0) : u = 0 := by
  funext z
  have hl : Continuous fun σ : ℝ ↦ u (z + (-σ, 0)) :=
    hu.comp (continuous_const.add (continuous_neg.prodMk continuous_const))
  have hae : ∀ᵐ σ, u (z + (-σ, 0)) = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hl.locallyIntegrable
      fun ρ hρ hρs ↦ congr_fun (h ρ hρ hρs) z
  have h0 : (fun σ : ℝ ↦ u (z + (-σ, 0))) = fun _ ↦ 0 :=
    (Continuous.ae_eq_iff_eq volume hl continuous_const).1 hae
  have h := congr_fun h0 0
  rwa [neg_zero, Prod.mk_zero_zero, add_zero] at h

/-- **Regularization of kernel elements.** Let `J₀² = -1` and let `S` be a `C¹` path of operators.
If `u` is a nonzero `C¹` map with `D u = ∂s u + (J₀ ∂t u + S(t) u) = 0`, twisted by `ε₁` in `s`
and by `ε₂` in `t`, then there is a nonzero `C²` map with the same properties: an average of `u`
in `s` against a smooth compactly supported weight. -/
theorem exists_contDiff_two_ne_zero_orbitTorusOperator_eq_zero_of_contDiff_one [CompleteSpace V]
    (hJ₀sq : ∀ x, J₀ (J₀ x) = -x) (hS : ContDiff ℝ 1 S) (hu : ContDiff ℝ 1 u) (hu0 : u ≠ 0)
    (hs : ∀ s t, u (s + ℓ, t) = ε₁ • u (s, t)) (ht : ∀ s t, u (s, t + d) = ε₂ • u (s, t))
    (hD : ∀ z, orbitTorusOperator J₀ S u z = 0) :
    ∃ w : ℝ × ℝ → V, ContDiff ℝ 2 w ∧ w ≠ 0 ∧ (∀ s t, w (s + ℓ, t) = ε₁ • w (s, t)) ∧
      (∀ s t, w (s, t + d) = ε₂ • w (s, t)) ∧ ∀ z, orbitTorusOperator J₀ S w z = 0 := by
  obtain ⟨ρ, hρ, hρs, hne⟩ : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      fstAverage ρ u ≠ 0 := by
    by_contra! h
    exact hu0 (eq_zero_of_forall_fstAverage_eq_zero hu.continuous h)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hw1 := contDiff_fstAverage hρ1 hρs hu
  have hw'1 := contDiff_fstAverage ((contDiff_infty_iff_deriv.1 hρ).2.of_le (by simp))
    hρs.deriv hu
  have hD' := orbitTorusOperator_fstAverage hρ1 hρs hu hD
  refine ⟨fstAverage ρ u, ?_, hne, fstAverage_add_fst hs, fstAverage_add_snd ht, hD'⟩
  -- The derivative is `C¹`: its `s`-component is an average against `ρ'`, and its
  -- `t`-component is `J₀ (∂s u_ρ + S(t) u_ρ)` by the equation.
  have hfd (z w : ℝ × ℝ) : fderiv ℝ (fstAverage ρ u) z w =
      w.1 • fstAverage (deriv ρ) u z +
        w.2 • J₀ (fstAverage (deriv ρ) u z + S z.2 (fstAverage ρ u z)) := by
    have hw : w = w.1 • stdComplexLineReal + w.2 • stdComplexLineImag := by
      simp [stdComplexLineReal, stdComplexLineImag]
    have hs' : fderiv ℝ (fstAverage ρ u) z stdComplexLineReal = fstAverage (deriv ρ) u z :=
      fderiv_fstAverage_apply_one_zero hρ2 hρs hu z
    have hDz := hD' z
    rw [orbitTorusOperator_apply, hs'] at hDz
    have hJ : J₀ (fderiv ℝ (fstAverage ρ u) z stdComplexLineImag) =
        -(fstAverage (deriv ρ) u z + S z.2 (fstAverage ρ u z)) := by
      rw [← sub_eq_zero, ← hDz]
      abel
    have ht' : fderiv ℝ (fstAverage ρ u) z stdComplexLineImag =
        J₀ (fstAverage (deriv ρ) u z + S z.2 (fstAverage ρ u z)) := by
      calc fderiv ℝ (fstAverage ρ u) z stdComplexLineImag
          = -J₀ (J₀ (fderiv ℝ (fstAverage ρ u) z stdComplexLineImag)) := by rw [hJ₀sq, neg_neg]
        _ = J₀ (fstAverage (deriv ρ) u z + S z.2 (fstAverage ρ u z)) := by
          rw [hJ, map_neg, neg_neg]
    rw [hw, map_add, map_smul, map_smul, ht', hs']
    simp [stdComplexLineReal, stdComplexLineImag]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨hw1.differentiable one_ne_zero, by simp, contDiff_clm_apply_iff.2 fun w ↦ ?_⟩
  simp_rw [hfd]
  exact (hw'1.const_smul _).add ((J₀.contDiff.comp (hw'1.add
    ((hS.comp contDiff_snd).clm_apply hw1))).const_smul _)

end TauCeti
