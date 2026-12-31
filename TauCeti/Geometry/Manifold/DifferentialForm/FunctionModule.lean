/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Differential forms as modules over the smooth functions

The smooth `k`-forms on a manifold `M`, with values in a vector bundle, are a module over the ring
`C^∞(M, ℝ)` of smooth real functions, `(g • φ)_x = g(x) φ_x`. The module structure is that of the
smooth sections of the bundle of `k`-forms, `ContMDiffSection.instModuleContMDiffMap`. For forms
with fixed coefficients the action of `g` is the real-linear map `TauCeti.SmoothForm.funSMulₗ g`.

Pullback along a smooth map `u : M → M'` is semilinear for the ring homomorphism `g ↦ g ∘ u`.

## Main declarations

* `TauCeti.SmoothBundleForm.instModuleContMDiffMap`: smooth bundle-valued forms are a module over
  the smooth functions.
* `TauCeti.SmoothForm.contMDiffMap_smul_eq_funSMulₗ`: for fixed coefficients, the action is
  `TauCeti.SmoothForm.funSMulₗ`.
* `TauCeti.SmoothForm.mpullback_contMDiffMap_smul`: pullback is semilinear.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapters 10 and 14.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

/-! ### Forms with values in a vector bundle -/

namespace SmoothBundleForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (Bundle.TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {k : ℕ}

/-- Smooth bundle-valued forms are a module over the ring of smooth real functions, as the smooth
sections of the bundle of alternating forms. -/
instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ (SmoothBundleForm I F V k) :=
  (toContMDiffSectionEquiv I F V k).toAddEquiv.module _

/-- The section underlying the product of a form with a smooth function is the product of the
underlying section with the function. -/
@[simp]
theorem contMDiffMap_smul_toContMDiffSection (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothBundleForm I F V k) :
    (g • φ).toContMDiffSection = g • φ.toContMDiffSection :=
  (toContMDiffSectionEquiv_apply _).symm.trans <|
    ((toContMDiffSectionEquiv I F V k).apply_symm_apply _).trans
      (congrArg (g • ·) (toContMDiffSectionEquiv_apply φ))

/-- The product of a form with a smooth function is the pointwise product. -/
@[simp]
theorem contMDiffMap_smul_val_apply (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothBundleForm I F V k) (x : M) :
    (g • φ).val x = g x • φ.val x := by
  rw [← toContMDiffSection_apply, contMDiffMap_smul_toContMDiffSection,
    ContMDiffSection.smul_apply, toContMDiffSection_apply]

/-- Real scalars act on smooth bundle-valued forms through the constant functions. -/
instance instIsScalarTowerContMDiffMap :
    IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (SmoothBundleForm I F V k) :=
  (toContMDiffSectionEquiv I F V k).isScalarTower _

end SmoothBundleForm

/-! ### Forms with fixed coefficients -/

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- For forms with fixed coefficients, the action of a smooth function `g` is the real-linear map
`TauCeti.SmoothForm.funSMulₗ g`. -/
theorem contMDiffMap_smul_eq_funSMulₗ (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M F k) :
    g • φ = funSMulₗ g φ :=
  Subtype.ext <| funext fun x ↦ by
    rw [coe_funSMulₗ, SmoothBundleForm.contMDiffMap_smul_val_apply]

/-- Pullback of forms along a smooth map `u` is semilinear for `g ↦ g ∘ u`. -/
@[simp]
theorem mpullback_contMDiffMap_smul {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] (u : C^∞⟮I, M; I', M'⟯) (g : C^∞⟮I', M'; ℝ⟯)
    (φ : SmoothForm I' M' F k) :
    mpullback u u.contMDiff (g • φ) = g.comp u • mpullback u u.contMDiff φ :=
  SmoothBundleForm.ext fun x v ↦ by
    simp only [contMDiffMap_smul_eq_funSMulₗ, coe_funSMulₗ, mpullback_apply,
      ContMDiffMap.comp_apply, _root_.smul_apply]

end SmoothForm

end TauCeti
