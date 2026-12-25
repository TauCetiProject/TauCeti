/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Scalar multiplication and the fibre metric as smooth bilinear sections

Let `V → M` be a smooth real vector bundle. Two fibrewise bilinear maps come with it:

* scalar multiplication `ℝ × V → V`, `(r, v) ↦ r v`, a smooth section of `Hom(ℝ, Hom(V, V))`
  (`TauCeti.smulSection`), where `ℝ` stands for the trivial line bundle; for `V` the trivial line
  this is the multiplication of functions;
* a smooth fibre metric `V × V → ℝ`, `(v, w) ↦ ⟪v, w⟫`, a smooth section of `Hom(V, Hom(V, ℝ))`
  (`TauCeti.innerSLSection`).

Constructions on sections that take a smooth fibrewise bilinear map as input, such as the products
of Sobolev sections `TauCeti.SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL`, apply to them.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]

section Smul

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] (n : ℕ∞ω)

/-- **Scalar multiplication** `(r, v) ↦ r v` on the fibres of a vector bundle `V`, as a `C^n`
section of `Hom(ℝ, Hom(V, V))`, where `ℝ` is the trivial line bundle. -/
def smulSection :
    Cₛ^n⟮I; ℝ →L[ℝ] F →L[ℝ] F, fun x : M ↦ Trivial M ℝ x →L[ℝ] V x →L[ℝ] V x⟯ where
  toFun x := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ (V x))
  contMDiff_toFun := by
    have h1 : ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) n fun x : M ↦
        TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun x : M ↦ Trivial M ℝ x →L[ℝ] ℝ) x
          (ContinuousLinearMap.id ℝ ℝ) :=
      contMDiff_id_endomorphism
    exact fun x ↦ (h1 x).clm_bundle_smulRight (contMDiff_id_endomorphism x)

/-- The section `TauCeti.smulSection` is scalar multiplication on each fibre. -/
@[simp]
theorem smulSection_apply (x : M) (r : ℝ) (v : V x) : smulSection I F V n x r v = r • v :=
  (rfl)

end Smul

section Inner

variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] (n : ℕ∞ω) [IsContMDiffRiemannianBundle I n F V]

/-- **The fibre metric** `(v, w) ↦ ⟪v, w⟫` of a `C^n` Riemannian vector bundle `V`, as a `C^n`
section of `Hom(V, Hom(V, ℝ))`, where `ℝ` is the trivial line bundle. -/
def innerSLSection :
    Cₛ^n⟮I; F →L[ℝ] F →L[ℝ] ℝ, fun x : M ↦ V x →L[ℝ] V x →L[ℝ] Trivial M ℝ x⟯ where
  toFun _ := innerSL ℝ
  contMDiff_toFun := IsContMDiffRiemannianBundle.contMDiff_innerSL

/-- The section `TauCeti.innerSLSection` is the inner product on each fibre. -/
@[simp]
theorem innerSLSection_apply (x : M) (v w : V x) : innerSLSection I F V n x v w = ⟪v, w⟫ :=
  (rfl)

end Inner

end TauCeti
