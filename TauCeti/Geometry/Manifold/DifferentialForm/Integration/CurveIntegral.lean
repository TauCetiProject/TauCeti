/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import TauCeti.MeasureTheory.Integral.CurveIntegral.Reparam

/-!
# Comparison with Mathlib's curve integral

`TauCeti.pathIntegral_eq_curveIntegral` compares the manifold `pathIntegral` on a real normed
space with Mathlib's `curveIntegral` along the affinely rescaled `Path.ofLine`, using
`intervalIntegral.integral_oneForm_comp_lineMap`.
-/

public section

open Set MeasureTheory
open scoped Manifold

namespace TauCeti

/-- On a real normed space, the `pathIntegral` of a `1`-form over `a..b` is Mathlib's
`curveIntegral` along the path obtained by affine rescaling. Only continuity of the curve on
`uIcc a b` is needed to form this path; the equality requires no regularity of the form. -/
theorem pathIntegral_eq_curveIntegral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : RoughForm 𝓘(ℝ, E) E F 1) {γ : ℝ → E} {a b : ℝ} (hγ : ContinuousOn γ (uIcc a b)) :
    pathIntegral φ γ a b =
      curveIntegral (fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)).symm
        (φ x))
        (Path.ofLine (x := γ a) (y := γ b) (f := γ ∘ AffineMap.lineMap a b)
          (hγ.comp (by fun_prop)
            (fun _ ht ↦ segment_eq_uIcc a b ▸ lineMap_mem_segment ℝ a b ht))
          (by simp) (by simp)) := by
  set ω : E → E →L[ℝ] F :=
    fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)).symm (φ x)
  set p : Path (γ a) (γ b) :=
    Path.ofLine (f := γ ∘ AffineMap.lineMap a b) (hγ.comp (by fun_prop)
      (fun _ ht ↦ segment_eq_uIcc a b ▸ lineMap_mem_segment ℝ a b ht)) (by simp) (by simp)
  have he : EqOn p.extend (γ ∘ AffineMap.lineMap a b) (uIoo 0 1) :=
    fun _ ht ↦ p.extend_apply (Ioo_subset_Icc_self (uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
  have hmodel (η : ℝ → E) (s t : ℝ) :
      pathIntegral φ η s t = ∫ x in s..t, ω (η x) (deriv η x) := by
    simpa [ω] using pathIntegral_eq_integral_deriv φ η s t
  calc
    pathIntegral φ γ a b = pathIntegral φ (γ ∘ AffineMap.lineMap a b) 0 1 := by
      rw [hmodel, hmodel, intervalIntegral.integral_oneForm_comp_lineMap]
    _ = pathIntegral φ p.extend 0 1 := pathIntegral_congr_of_eqOn_uIoo he.symm
    _ = curveIntegral ω p := by rw [hmodel, curveIntegral_eq_intervalIntegral_deriv]

/-- The path integral along an affine segment agrees with its ordinary curve integral. -/
theorem pathIntegral_lineMap_eq_curveIntegral
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : RoughForm 𝓘(ℝ, E) E F 1) (a b : E) :
    pathIntegral φ (AffineMap.lineMap a b) 0 1 =
      curveIntegral (fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ E F
        (0 : Fin 1)).symm (φ x)) (Path.segment a b) := by
  let γ : ℝ → E := AffineMap.lineMap a b
  let p : Path (γ 0) (γ 1) := Path.ofLine (f := γ ∘ AffineMap.lineMap 0 1)
    (by dsimp [γ]; fun_prop) (by simp) (by simp)
  have ha : a = γ 0 := by simp [γ]
  have hb : b = γ 1 := by simp [γ]
  have hp : p.cast ha hb = Path.segment a b := by
    apply Path.ext
    funext t
    rw [Path.cast_coe, Path.segment_apply]
    simp [p, Path.ofLine, γ, AffineMap.lineMap_apply_ring']
  rw [← hp, curveIntegral_cast]
  exact pathIntegral_eq_curveIntegral φ (γ := γ) (by dsimp [γ]; fun_prop)

end TauCeti
