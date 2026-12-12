/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.VerticalPrimitive
public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# A primitive of a two-form on a planar disk

For a two-form `η₀ = f dy ∧ dx`, integrate `f` vertically from the horizontal diameter
to obtain a coefficient `p` with `d(p dx) = η₀`. Since `planarTwoFormCoeff` uses the
opposite order `dx ∧ dy`, the integrand is the negative of that coefficient.
The construction works with Banach space coefficients and preserves regularity.
-/

public section

open Metric TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Opens ℂ} {a : ℂ} {r : ℝ}

/-- On a disk, the vertical primitive of the `dy ∧ dx` coefficient gives a primitive
of the two-form. The representative `f` may take arbitrary values outside the disk. -/
theorem mextDeriv_planarVerticalPrimitive_wedgeWith_complexDx [CompleteSpace F]
    (hU : (U : Set ℂ) = ball a r) {η₀ : RoughForm 𝓘(ℝ, ℂ) U F 2} {f : ℂ → F}
    (hf : ContDiffOn ℝ 1 f (ball a r)) (heq : ∀ z : U, f z = -planarTwoFormCoeff η₀ z) :
    mextDeriv (RoughForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (RoughForm.ofFunction 𝓘(ℝ, ℂ) (planarVerticalPrimitive f a.im ∘ (Subtype.val : U → ℂ)))
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) SmoothForm.complexDx.val)) = η₀ := by
  have hp : ContDiffOn ℝ 1 (planarVerticalPrimitive f a.im) (U : Set ℂ) := by
    rw [hU]
    exact ContDiffOn.planarVerticalPrimitive (n := 1) hf
  apply planarTwoFormCoeff_injective
  funext z
  have hzero : RoughForm.ofFunction 𝓘(ℝ, ℂ) (0 : U → F) = 0 := by
    ext x v
    simp [RoughForm.ofFunction_apply]
  have hd := planarTwoFormCoeff_mextDeriv_wedgeWith_complexDx_add_complexDy
    (a := planarVerticalPrimitive f a.im ∘ Subtype.val) (a' := planarVerticalPrimitive f a.im)
    (b := 0) (b' := 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hp.contMDiff_comp_subtypeVal.mdifferentiable one_ne_zero z) mdifferentiableAt_const
  have hz : (z : ℂ) ∈ ball a r := hU ▸ z.property
  simpa [hzero, hf.fderiv_planarVerticalPrimitive_I hz, heq] using hd

/-- Every Banach-valued two-form of class `C^n`, `1 ≤ n ≤ ∞`, on a disk has a
`C^n` primitive of the form `p dx`, where `p` is the vertical integral from the
horizontal diameter. Only the values of the integrand on the disk are prescribed. -/
theorem IsSmoothForm.exists_planarVerticalPrimitive [CompleteSpace F] {n : ℕ∞}
    {η₀ : RoughForm 𝓘(ℝ, ℂ) U F 2} (hη₀ : IsSmoothForm 𝓘(ℝ, ℂ) n η₀)
    (hn : 1 ≤ n) (hU : (U : Set ℂ) = ball a r) :
    ∃ f : ℂ → F, ContDiffOn ℝ n f (ball a r) ∧ (∀ z : U, f z = -planarTwoFormCoeff η₀ z) ∧
      let η := RoughForm.wedgeWith (ContinuousLinearMap.lsmul ℝ ℝ).flip
        (RoughForm.ofFunction 𝓘(ℝ, ℂ) (planarVerticalPrimitive f a.im ∘ (Subtype.val : U → ℂ)))
        (TauCeti.mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) SmoothForm.complexDx.val)
      IsSmoothForm 𝓘(ℝ, ℂ) n η ∧ mextDeriv η = η₀ := by
  obtain ⟨f, hf, heq⟩ := hη₀.contMDiff_planarTwoFormCoeff.neg.exists_contDiffOn_extend
  rw [hU] at hf
  refine ⟨f, hf, heq, ?_, mextDeriv_planarVerticalPrimitive_wedgeWith_complexDx hU
    (hf.of_le (by exact_mod_cast hn)) heq⟩
  have hp := hf.planarVerticalPrimitive
  rw [← hU] at hp
  exact (isSmoothForm_ofFunction_iff.2 hp.contMDiff_comp_subtypeVal).wedgeWith _
    ((SmoothForm.complexDx_eq_const ▸ SmoothForm.isSmoothForm_const _ n).mpullback
      contMDiff_subtypeVal)

end TauCeti
