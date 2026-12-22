/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Topology.VectorBundle.Complex.Structure
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Polar

/-!
# Symplectic distributions

Let `σ` be a smooth two-form on a manifold `M` and let `D` be a smooth distribution of rank `k` on
`M`, a smooth subbundle of the tangent bundle with model fibre `Fin k → ℝ`
(`TauCeti.IsContMDiffDistribution.contMDiffVectorBundle`). The two-form `σ` need not be
nondegenerate on `TM`; this file is about its restrictions to the fibres of `D`. These are the
continuous bilinear forms `σ_x|D_x` (`TauCeti.SmoothTwoForm.restrictFlat`), and they form a smooth
section of the bundle of bilinear forms on `D`
(`TauCeti.SmoothTwoForm.contMDiff_restrictFlat`), as the pullback of `σ` along the smooth inclusion
of `D` into the tangent bundle (`TauCeti.SmoothTwoForm.contMDiff_precomp_comp_flat_comp`).

When `σ_x` is nondegenerate on `D_x` at every point, `D` is therefore a smooth symplectic vector
bundle, with fibrewise symplectic forms `TauCeti.SmoothTwoForm.restrictSymplecticForm`. The general
theory of smooth symplectic vector bundles then applies to it. In particular, over a σ-compact
Hausdorff manifold modelled on a finite-dimensional space, `D` carries a smooth complex structure
compatible with these forms
(`TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff`), the polar
normalization of `σ|D` for a smooth bundle metric on `D`
(`TauCeti.Bundle.exists_compatible_contMDiff`).

A typical example is the kernel of the differential of a submersion `p` along whose fibres `σ`
restricts to symplectic forms, such as the vertical tangent bundle of a symplectic mapping torus,
on which the fiber form is degenerate in the direction of the suspension vector field but
nondegenerate on the vertical spaces.

## Main definitions

* `TauCeti.SmoothTwoForm.restrictFlat σ D x`: the restriction of `σ_x` to `D_x`, as a continuous
  bilinear form.
* `TauCeti.SmoothTwoForm.restrictSymplecticForm σ x L h`: the restriction of `σ_x` to a subspace
  `L` of `T_xM` on which it is nondegenerate, as a symplectic form on `L`.

## Main results

* `TauCeti.SmoothTwoForm.contMDiff_restrictFlat`: the restrictions of `σ` to a smooth distribution
  form a smooth section of the bundle of bilinear forms on the distribution.
* `TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff`: a smooth
  distribution on which `σ` is nondegenerate carries a smooth complex structure compatible with
  `σ`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (symplectic vector bundles and their compatible complex
  structures).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-! ### The restriction of a two-form to a distribution -/

/-- The restriction of the two-form `σ` at `x` to the subspace `D x` of the tangent space, as a
continuous bilinear form on `D x`. -/
def restrictFlat (σ : SmoothTwoForm I M) (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    D x →L[ℝ] D x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (D x).subtypeL).comp ((σ.flat x).comp (D x).subtypeL)

/-- The restriction of `σ` to `D x` evaluates as `σ` on the underlying tangent vectors. -/
@[simp]
theorem restrictFlat_apply (σ : SmoothTwoForm I M) (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (x : M) (v w : D x) :
    σ.restrictFlat D x v w = σ.eval₂ x (v : TangentSpace I x) (w : TangentSpace I x) := by
  simp [restrictFlat]

/-- The restriction of `σ` at `x` to a subspace `L` of the tangent space on which it is
nondegenerate, as a symplectic form on `L`. The form `σ` itself may be degenerate. -/
def restrictSymplecticForm (σ : SmoothTwoForm I M) (x : M) (L : Submodule ℝ (TangentSpace I x))
    (h : ((σ.bilinFormAt x).restrict L).Nondegenerate) : SymplecticForm L where
  toBilinForm := (σ.bilinFormAt x).restrict L
  isAlt v := SmoothForm.isAlt_bilinFormAt σ x (v : TangentSpace I x)
  nondegenerate := h

/-- The restricted symplectic form evaluates as `σ` on the underlying tangent vectors. -/
@[simp]
theorem restrictSymplecticForm_apply (σ : SmoothTwoForm I M) (x : M)
    (L : Submodule ℝ (TangentSpace I x)) (h : ((σ.bilinFormAt x).restrict L).Nondegenerate)
    (v w : L) :
    σ.restrictSymplecticForm x L h v w =
      σ.eval₂ x (v : TangentSpace I x) (w : TangentSpace I x) := by
  simp [restrictSymplecticForm]

/-! ### Smoothness -/

/-- **The restriction of a two-form to a smooth distribution is smooth.** For a `C^m`
distribution `D` of rank `k`, with `m` finite or `∞`, the restrictions `σ_x|D_x` form a `C^m`
section of the bundle of bilinear forms on `D`, with `D` carrying its `C^m` vector bundle structure
as a subbundle of the tangent bundle. -/
theorem contMDiff_restrictFlat {m : ℕ∞ω} [ENat.LEInfty m] (σ : SmoothTwoForm I M)
    (hD : IsContMDiffDistribution I m k D) :
    letI := hD.fiberBundle
    letI := hD.vectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
        (E := fun x ↦ D x →L[ℝ] D x →L[ℝ] ℝ) x (σ.restrictFlat D x)) := by
  -- `C^(m + 1)` charts, for the `C^m` vector bundle structure of `D`.
  have : IsManifold I (m + 1) M := .of_le ENat.LEInfty.out
  let := hD.fiberBundle
  let := hD.vectorBundle
  have := hD.contMDiffVectorBundle
  exact σ.contMDiff_precomp_comp_flat_comp (f := id) (fun x ↦ (D x).subtypeL)
    hD.contMDiff_totalSpace_inclusion

/-- **A symplectic distribution carries a smooth compatible complex structure.** Let `D` be a
smooth distribution of rank `k` on a σ-compact Hausdorff manifold modelled on a finite-dimensional
space, and let the two-form `σ` be nondegenerate on every fibre `D x`. Then `D` carries a
continuous complex structure, compatible with the restriction of `σ` to every fibre, which is a
smooth section of the endomorphism bundle of `D`. -/
theorem exists_compatible_restrictSymplecticForm_contMDiff [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] (σ : SmoothTwoForm I M) (hD : IsContMDiffDistribution I ∞ k D)
    (h : ∀ x, ((σ.bilinFormAt x).restrict (D x)).Nondegenerate) :
    letI := hD.fiberBundle
    letI := hD.vectorBundle
    ∃ J : Bundle.ContinuousComplexStructure (Fin k → ℝ) (fun x ↦ D x),
      (∀ x, (σ.restrictSymplecticForm x (D x) (h x)).Compatible (J.almostComplexStructureAt x)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin k → ℝ))) ∞
        (fun x ↦ TotalSpace.mk' ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))
          (E := fun x ↦ D x →L[ℝ] D x) x (J x)) := by
  -- `C^(∞ + 1)` charts, for the smooth vector bundle structure of `D` at smoothness `∞`.
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := .of_le (n := ∞) (by simp)
  let := hD.fiberBundle
  let := hD.vectorBundle
  have := hD.contMDiffVectorBundle
  exact Bundle.exists_compatible_contMDiff (σ.contMDiff_restrictFlat hD)
    (fun x ↦ σ.restrictSymplecticForm x (D x) (h x)) fun x v w ↦ by simp

end TauCeti.SmoothTwoForm
