/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Regularity of frame coordinates in Riemannian vector bundles

In a `C^n` Riemannian vector bundle, the coordinates `⟪a, v⟫ + i ⟪j a, v⟫` (`TauCeti.frameCoord`)
of a map `v` into the fibres in the frame `(a, j a)` of maps `a` and `j a` into the same fibres are
as regular as `a`, `j a` and `v`:

* `ContMDiffAt.frameCoord_bundle` and `ContMDiff.frameCoord_bundle` for `C^n` maps;
* `MDifferentiableAt.frameCoord_bundle` for differentiable maps.

The maps are along an arbitrary base map `b`, and only the regularity of `j a` is needed, not that
of `j`. When `j` is itself regular, that of `j a` is Mathlib's `ContMDiffAt.clm_bundle_apply` or
`MDifferentiableAt.clm_bundle_apply`. No connection or complex structure on the bundle is involved.
The continuous counterpart is `Continuous.frameCoord_bundle`.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {j : Π m, E (b m) →L[ℝ] E (b m)} {a v : Π m, E (b m)} {x : M}

/-- If `a`, `j a` and `v` are maps into the fibres of a `C^n` Riemannian vector bundle along `b`,
then the coordinates of `v` in the frame `(a, j a)` are `C^n` at every point where `a`, `j a` and
`v` are. -/
theorem ContMDiffAt.frameCoord_bundle {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E]
    (ha : CMDiffAt n (fun m ↦ (a m : TotalSpace F E)) x)
    (hja : CMDiffAt n (fun m ↦ (j m (a m) : TotalSpace F E)) x)
    (hv : CMDiffAt n (fun m ↦ (v m : TotalSpace F E)) x) :
    ContMDiffAt IM 𝓘(ℝ, ℂ) n (fun m ↦ frameCoord (j m) (a m) (v m)) x :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    ((ha.inner_bundle hv).prodMk_space (hja.inner_bundle hv))).congr_of_eventuallyEq
      (.of_forall fun m ↦ by simp [frameCoord_def, Complex.equivRealProdCLM_symm_apply])

/-- **Frame coordinates along a `C^n` map are `C^n`.** If `a`, `j a` and `v` are `C^n` maps into the
fibres of a `C^n` Riemannian vector bundle along `b`, then so are the coordinates of `v` in the
frame `(a, j a)`. -/
theorem ContMDiff.frameCoord_bundle {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E]
    (ha : CMDiff n (fun m ↦ (a m : TotalSpace F E)))
    (hja : CMDiff n (fun m ↦ (j m (a m) : TotalSpace F E)))
    (hv : CMDiff n (fun m ↦ (v m : TotalSpace F E))) :
    ContMDiff IM 𝓘(ℝ, ℂ) n fun m ↦ frameCoord (j m) (a m) (v m) :=
  fun x ↦ (ha x).frameCoord_bundle (hja x) (hv x)

/-- If `a`, `j a` and `v` are maps into the fibres of a `C^1` Riemannian vector bundle along `b`,
then the coordinates of `v` in the frame `(a, j a)` are differentiable at every point where `a`,
`j a` and `v` are. -/
theorem MDifferentiableAt.frameCoord_bundle [IsContMDiffRiemannianBundle IB 1 F E]
    (ha : MDiffAt (fun m ↦ (a m : TotalSpace F E)) x)
    (hja : MDiffAt (fun m ↦ (j m (a m) : TotalSpace F E)) x)
    (hv : MDiffAt (fun m ↦ (v m : TotalSpace F E)) x) :
    MDifferentiableAt IM 𝓘(ℝ, ℂ) (fun m ↦ frameCoord (j m) (a m) (v m)) x :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.mdifferentiableAt.comp x
    ((ha.inner_bundle hv).prodMk_space (hja.inner_bundle hv))).congr_of_eventuallyEq
      (.of_forall fun m ↦ by simp [frameCoord_def, Complex.equivRealProdCLM_symm_apply])
