/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SelfDual
public import TauCeti.NumberTheory.ModularForms.ResToImagAxis
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Self-duality on the imaginary axis

A modular form is fixed by reflection and conjugation exactly when its restriction to
the positive imaginary axis is real. Analytic uniqueness gives the criterion at every level.

## Provenance

Ramin Takloo-Bighash and Xiangmiao Yin proved the imaginary-axis criterion using their
reflection formula from [AINTLIB #5216](https://github.com/CBirkbeck/AINTLIB/pull/5216).
On the positive imaginary axis it gives the complex conjugate of the value of the form.
We apply the identity theorem to the self-duality predicate from
[Tau Ceti #53242](https://github.com/TauCetiProject/TauCeti/pull/53242).
-/

public section

open UpperHalfPlane Complex Filter Topology
open scoped ModularForm MatrixGroups Manifold ComplexConjugate

namespace UpperHalfPlane

/-- Holomorphic functions on the upper half-plane are determined by their restriction to the
positive imaginary axis. -/
theorem eq_of_resToImagAxis_eq {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : resToImagAxis f = resToImagAxis g) : f = g := by
  have ha : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    (mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  have hb : AnalyticOnNhd ℂ (g ∘ ofComplex) upperHalfPlaneSet :=
    (mdifferentiable_iff.mp hg).analyticOnNhd isOpen_upperHalfPlaneSet
  have ht : Tendsto (fun t : ℝ ↦ I * (t : ℂ)) (𝓝[≠] 1) (𝓝[≠] (I * (1 : ℝ))) := by
    apply (continuous_const.mul continuous_ofReal).continuousWithinAt.tendsto_nhdsWithin
    intro t ht
    simpa using ht
  have he := ha.eqOn_of_preconnected_of_frequently_eq hb (convex_halfSpace_im_gt 0).isPreconnected
    (z₀ := I * (1 : ℝ)) (by change 0 < (I * (1 : ℝ)).im; simp) (ht.frequently <| by
      apply Filter.Eventually.frequently
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
      have him : 0 < (I * (t : ℂ)).im := by simpa using ht
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos him, resToImagAxis_of_pos _ ht]
        using congrFun h t)
  funext z
  simpa only [Function.comp_apply, ofComplex_apply] using
    he (show (z : ℂ) ∈ upperHalfPlaneSet from z.coe_im_pos)

end UpperHalfPlane

/-- A modular form is self-dual exactly when it takes real values on the positive imaginary axis. -/
theorem ModularFormClass.isSelfDual_iff_realOnImagAxis {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    ModularFormClass.IsSelfDual f ↔ RealOnImagAxis f := by
  have hres (t : ℝ) :
      resToImagAxis (ModularForm.translate f J) t = conj (resToImagAxis f t) := by
    rw [ModularForm.coe_translate, resToImagAxis_slash_J]
  rw [ModularFormClass.isSelfDual_iff_translate_eq]
  constructor
  · intro hf t _
    exact Complex.conj_eq_iff_im.mp ((hres t).symm.trans
      (congrArg (fun g : ℍ → ℂ ↦ resToImagAxis g t) hf))
  · intro hr
    apply eq_of_resToImagAxis_eq (ModularFormClass.holo (ModularForm.translate f J))
      (ModularFormClass.holo f)
    funext t
    rw [hres]
    by_cases ht : 0 < t
    · exact Complex.conj_eq_iff_im.mpr (hr t ht)
    · simp [resToImagAxis_of_nonpos _ (not_lt.mp ht)]
