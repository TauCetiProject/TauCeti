/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Topology.VectorBundle.Complex.Structure
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Polar
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Symplectic distributions

Let `σ` be a smooth two-form on a manifold `M` and let `D` be a smooth distribution of rank `k` on
`M`, a smooth subbundle of the tangent bundle with model fibre `Fin k → ℝ`
(`TauCeti.IsContMDiffDistribution.contMDiffVectorBundle`). The two-form `σ` need not be
nondegenerate on `TM`; this file is about its restrictions to the fibres of `D`. These are the
continuous bilinear forms `σ_x|D_x` (`TauCeti.SmoothTwoForm.restrictFlat`), and they form a smooth
section of the bundle of bilinear forms on `D`
(`TauCeti.SmoothTwoForm.contMDiff_restrictFlat`): evaluated on a local frame of `D`, they are
values of `σ` on smooth tangent fields.

When `σ_x` is nondegenerate on `D_x` at every point, `D` is therefore a smooth symplectic vector
bundle, with fibrewise symplectic forms `TauCeti.SmoothTwoForm.restrictSymplecticForm`. The general
theory of smooth symplectic vector bundles then applies to it. In particular, over a σ-compact
Hausdorff manifold modelled on a finite-dimensional space, `D` carries a smooth complex structure
compatible with these forms (`TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm`),
the polar normalization of `σ|D` for a smooth bundle metric on `D`
(`TauCeti.Bundle.exists_compatible_contMDiff`).

A typical example is the kernel of the differential of a submersion `p` along whose fibres `σ`
restricts to symplectic forms, such as the vertical tangent bundle of a symplectic mapping torus,
on which the fiber form is degenerate in the direction of the suspension vector field but
nondegenerate on the vertical spaces.

## Main definitions

* `TauCeti.SmoothTwoForm.restrictFlat σ D x`: the restriction of `σ_x` to `D_x`, as a continuous
  bilinear form.
* `TauCeti.SmoothTwoForm.restrictSymplecticForm σ D x h`: the restriction of `σ_x` to `D_x`, as a
  symplectic form, when it is nondegenerate.

## Main results

* `TauCeti.SmoothTwoForm.contMDiff_restrictFlat`: the restrictions of `σ` to a smooth distribution
  form a smooth section of the bundle of bilinear forms on the distribution.
* `TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm`: a smooth distribution on which
  `σ` is nondegenerate carries a smooth complex structure compatible with `σ`.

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
    σ.restrictSymplecticForm x L h v w = σ.eval₂ x (v : TangentSpace I x) (w : TangentSpace I x) :=
  SmoothForm.bilinFormAt_apply σ x v w

/-! ### Smoothness -/

/-- **The restriction of a two-form to a smooth distribution is smooth.** For a smooth
distribution `D` of rank `k`, the restrictions `σ_x|D_x` form a smooth section of the bundle of
bilinear forms on `D`, with `D` carrying its smooth vector bundle structure as a subbundle of the
tangent bundle. -/
theorem contMDiff_restrictFlat (σ : SmoothTwoForm I M)
    (hD : IsContMDiffDistribution I ∞ k D) :
    letI := hD.fiberBundle
    letI := hD.vectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
        (E := fun x ↦ D x →L[ℝ] D x →L[ℝ] ℝ) x (σ.restrictFlat D x)) := by
  -- `C^(∞ + 1)` charts, for the smooth vector bundle structure of `D` at smoothness `∞`.
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := .of_le (n := ∞) (by simp)
  let := hD.fiberBundle
  let := hD.vectorBundle
  have := hD.contMDiffVectorBundle
  intro x
  let e := trivializationAt (Fin k → ℝ) (fun x ↦ D x) x
  let b := Pi.basisFun ℝ (Fin k)
  -- The members of a local frame of `D` are smooth tangent fields on its base set.
  have hframe (i : Fin k) : ContMDiffOn I I.tangent ∞
      (fun y ↦ TotalSpace.mk' E y ((e.localFrame b i y : D y) : TangentSpace I y)) e.baseSet :=
    hD.contMDiff_totalSpace_inclusion.comp_contMDiffOn (e.contMDiffOn_localFrame_baseSet ∞ b i)
  -- Test the bilinear section on two copies of the local frame: each evaluation is a value of `σ`
  -- on two smooth tangent fields.
  have hform := TauCeti.Manifold.contMDiffOn_bilinear_of_localFrame (I := I) (n := ∞) b
    (e := e) subset_rfl (A := σ.restrictFlat D) fun i j y hy ↦ by
    have hpair := (σ.contMDiffAt_eval₂ ((hframe i y hy).contMDiffAt
      (e.open_baseSet.mem_nhds hy)) ((hframe j y hy).contMDiffAt
      (e.open_baseSet.mem_nhds hy))).contMDiffWithinAt (s := e.baseSet)
    rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpair
    simpa [Trivial.fiberBundle_trivializationAt'] using hpair.2
  exact hform.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))

/-- **A symplectic distribution carries a smooth compatible complex structure.** Let `D` be a
smooth distribution of rank `k` on a σ-compact Hausdorff manifold modelled on a finite-dimensional
space, and let the two-form `σ` be nondegenerate on every fibre `D x`. Then `D` carries a
continuous complex structure, compatible with the restriction of `σ` to every fibre, which is a
smooth section of the endomorphism bundle of `D`. -/
theorem exists_compatible_restrictSymplecticForm [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (σ : SmoothTwoForm I M) (hD : IsContMDiffDistribution I ∞ k D)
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
