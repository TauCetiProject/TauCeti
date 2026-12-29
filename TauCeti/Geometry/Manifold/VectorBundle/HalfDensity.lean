/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.HalfDensity.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Density
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth half-density line bundles

The half-density line of a finite-dimensional real smooth vector bundle is smooth: its transition
functions are the square roots of the absolute determinants of invertible vector transitions, and
the square root is smooth away from zero. For tangent bundles this gives the real half-density
bundle `TauCeti.HalfDensityBundle` of a manifold, the positive square root of its density bundle
`TauCeti.DensityBundle`, without a choice of orientation or metric.

The bundle, its smoothness, its charts and the criterion for smoothness of sections
(`TauCeti.CharDensity.contMDiffAt_section_iff`) are those of the twisted densities of
`TauCeti.Geometry.Manifold.VectorBundle.CharDensity`, for the character `√|·|` of the determinant.
Moreover:

* the product of two `Cⁿ` half-density sections is a `Cⁿ` density section
  (`ContMDiffAt.halfDensity_mul`, `ContMDiff.halfDensity_mul`);
* the square root of a `Cⁿ` density section is `Cⁿ` wherever the density does not vanish
  (`ContMDiffAt.density_sqrt`), so a strictly positive density gives a nowhere vanishing reference
  half-density;
* on a chart overlap the preferred frames of the half-density line change by the square root of the
  absolute Jacobian (`TauCeti.HalfDensityBundle.coordChangeL_trivializationAt`).

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5 and equation (5.7).
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

noncomputable section

open Bundle Set FiberBundle
open scoped Manifold ContDiff Topology

variable {B F EB HB : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [ChartedSpace HB B] {I : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

open TauCeti

/-- The product of two half-density sections that are `Cⁿ` at a point is a density section that is
`Cⁿ` there. -/
theorem ContMDiffAt.halfDensity_mul {s t : ∀ x, HalfDensity (V x) (Module.finrank ℝ F)} {x₀ : B}
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)) x₀)
    (ht : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (t x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n
      (fun x ↦ TotalSpace.mk' ℝ x (HalfDensity.mul (s x) (t x))) x₀ := by
  refine (CharDensity.contMDiffAt_section_iff (F := F) (V := V) x₀).2 ?_
  simp only [HalfDensity.mul_apply]
  exact ((CharDensity.contMDiffAt_section_iff x₀).1 hs).mul
    ((CharDensity.contMDiffAt_section_iff x₀).1 ht)

/-- The product of two `Cⁿ` half-density sections is a `Cⁿ` density section. -/
theorem ContMDiff.halfDensity_mul {s t : ∀ x, HalfDensity (V x) (Module.finrank ℝ F)}
    (hs : ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (s x)))
    (ht : ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (t x))) :
    ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (HalfDensity.mul (s x) (t x))) :=
  fun x ↦ (hs x).halfDensity_mul (ht x)

/-- The square root of a density section that is `Cⁿ` at a point where it does not vanish is a
half-density section that is `Cⁿ` there. -/
theorem ContMDiffAt.density_sqrt {ρ : ∀ x, Density (V x) (Module.finrank ℝ F)} {x₀ : B}
    (hρ : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (ρ x)) x₀)
    (h₀ : ρ x₀ ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (ρ x).sqrt) x₀ := by
  refine (CharDensity.contMDiffAt_section_iff (F := F) (V := V) x₀).2 ?_
  simp only [Density.sqrt_apply]
  refine ((CharDensity.contMDiffAt_section_iff x₀).1 hρ).sqrt ?_
  -- The value on the frame at `x₀` is the coordinate of `ρ x₀` in the density chart there.
  have hx₀ : x₀ ∈ ((trivializationAt F V x₀).charDensity absHom).baseSet := by
    rw [Trivialization.charDensity_baseSet]
    exact mem_baseSet_trivializationAt F V x₀
  have h := (Trivialization.snd_apply_ne_zero_iff ℝ _ (v := ⟨x₀, ρ x₀⟩) hx₀).2 h₀
  rwa [Trivialization.charDensity_apply] at h

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The real half-density line of a manifold: the fibre at `x` is the space of top-dimensional
half-densities on its tangent space. -/
abbrev HalfDensityBundle (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  HalfDensity (TangentSpace I x) (Module.finrank ℝ E)

variable {I} in
/-- The base set of the preferred trivialization of the half-density line of `M` at `x` is the
source of the chart of `M` at `x`. -/
@[simp]
theorem HalfDensityBundle.baseSet_trivializationAt [IsManifold I 1 M] (x : M) :
    (trivializationAt ℝ (HalfDensityBundle I M) x).baseSet = (chartAt H x).source :=
  CharDensity.baseSet_trivializationAt sqrtAbsHom x

variable {I} in
/-- **Change of preferred frame of the half-density line.** On the overlap of the charts at `α'` and
at `α`, the change of the preferred frames of the half-density line of `M` from `α'` to `α` is
multiplication by the square root of the absolute determinant of the tangent coordinate change from
the chart at `α` to the chart at `α'`. -/
theorem HalfDensityBundle.coordChangeL_trivializationAt [IsManifold I 1 M] {α α' x : M}
    (hx : x ∈ (chartAt H α').source ∩ (chartAt H α).source) :
    ((trivializationAt ℝ (HalfDensityBundle I M) α').coordChangeL ℝ
        (trivializationAt ℝ (HalfDensityBundle I M) α) x : ℝ →L[ℝ] ℝ) =
      √|(tangentCoordChange I α α' x).det| • ContinuousLinearMap.id ℝ ℝ := by
  rw [← sqrtAbsHom_apply]
  exact CharDensity.coordChangeL_trivializationAt sqrtAbsHom hx

end TauCeti
