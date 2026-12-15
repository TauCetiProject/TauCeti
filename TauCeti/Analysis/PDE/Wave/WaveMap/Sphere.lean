/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.WaveMap.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Wave maps into the sphere

A smooth map `u : I × E → Sᵐ⁻¹` into the unit sphere of `ℝᵐ` is a wave map exactly when
`Pu = (|∇u|² - |∂ₜu|²) u` (`TauCeti.isWaveMapOn_sphere_iff`). This is the case
`g(z) = |z|² - 1` of `TauCeti.isWaveMapOn_setOf_eq_zero_iff`, with `∇g(z) = 2z` and
`D²g(z)(X, Y) = 2⟪X, Y⟫`.

## References

* D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. 41 (2004), 185–204, p. 187.
* J. Shatah, M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes 2 (1998), p. 17.
-/

public section

open Set InnerProductSpace Metric
open scoped RealInnerProductSpace ContDiff Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ}

/-- **Wave maps into the sphere**: a smooth map into the unit sphere of `ℝᵐ` is a wave map exactly
when `Pu = (|∇u|² - |∂ₜu|²) u`. -/
theorem isWaveMapOn_sphere_iff {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → E → EuclideanSpace ℝ (Fin m)} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ univ))
    (h1 : ∀ t ∈ I, ∀ x, u t x ∈ sphere 0 1) :
    IsWaveMapOn (sphere 0 1) I u ↔ ∀ t ∈ I, ∀ x, waveOp u t x =
      (∑ i, ‖fderiv ℝ (u t) x (stdOrthonormalBasis ℝ E i)‖ ^ 2 - ‖timeDeriv u t x‖ ^ 2) •
        u t x := by
  -- the sphere is the level set `{g = 0}` of `g z = ‖z‖² - 1`
  obtain ⟨g, hg_def⟩ : ∃ g : EuclideanSpace ℝ (Fin m) → ℝ, g = fun z ↦ ‖z‖ ^ 2 - 1 := ⟨_, rfl⟩
  have hDg : fderiv ℝ g = fun z ↦ (2 : ℝ) • innerSL ℝ z := by
    ext1 z
    rw [hg_def, fderiv_sub_const, fderiv_norm_sq_apply]
    ext v
    simp
  have hgrad (z) : ∇ g z = (2 : ℝ) • z := ext_inner_right ℝ fun y ↦ by
    rw [inner_gradient_left, hDg, real_inner_smul_left]
    simp
  have hD2g (z a b) : fderiv ℝ (fderiv ℝ g) z a b = 2 * ⟪a, b⟫ := by
    have : HasFDerivAt (fun z ↦ (2 : ℝ) • innerSL ℝ z) ((2 : ℝ) • innerSL ℝ) z :=
      (innerSL ℝ).hasFDerivAt.const_smul (2 : ℝ)
    rw [hDg, this.fderiv]
    simp only [smul_apply, smul_eq_mul]
    -- `innerSL ℝ` is conjugate-linear, here read as a linear map: over `ℝ` the conjugation is the
    -- identity by definition. So `innerSL_apply_apply` applies by `exact`, but not by `rw`.
    exact congrArg (2 * ·) (innerSL_apply_apply ℝ a b)
  have hN : {z | g z = 0} = sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    ext z
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm, hg_def]
    rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
  have h0 (t) (ht : t ∈ I) (x) : g (u t x) = 0 := by
    have := h1 t ht x
    rw [← hN] at this
    exact this
  rw [← hN, isWaveMapOn_setOf_eq_zero_iff
    (fun z _ ↦ hg_def ▸ ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt)
    (fun z hz ↦ by
      rw [hgrad]
      exact smul_ne_zero two_ne_zero (by rintro rfl; norm_num [hg_def] at hz))
    hI hu h0]
  refine forall₂_congr fun t ht ↦ forall_congr' fun x ↦ ?_
  have hu1 : ‖u t x‖ = 1 := mem_sphere_zero_iff_norm.1 (h1 t ht x)
  simp only [hgrad, hD2g, norm_smul, hu1, real_inner_self_eq_norm_sq, smul_smul, ← Finset.mul_sum]
  refine Eq.congr_right (congrArg (· • u t x) ?_)
  norm_num
  ring

end TauCeti
