/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.Complex.Immersion
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Holomorphic embeddings

`isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable` characterizes
complex smooth embeddings into finite-dimensional manifolds using the underlying real smooth
embedding and complex manifold differentiability. The criterion uses injectivity of the
manifold differential under restriction of scalars and
`MDifferentiable.isSmoothEmbedding_of_isEmbedding_of_injective_mfderiv`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.1.
-/

public section

open Manifold
open scoped ContDiff

namespace TauCeti

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- Between complex manifolds with boundaryless models, with finite-dimensional target model,
a map is a complex smooth embedding exactly when it is a smooth embedding of the underlying
real manifolds and is complex `MDifferentiable`. -/
theorem isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable
    {f : M → N} :
    IsSmoothEmbedding I J ∞ f ↔
      IsSmoothEmbedding (I.restrictScalars ℝ) (J.restrictScalars ℝ) ∞ f ∧
        MDifferentiable I J f := by
  have : IsManifold (I.restrictScalars ℝ) ∞ M := I.isManifold_restrictScalars ℝ inferInstance
  have : IsManifold (J.restrictScalars ℝ) ∞ N := J.isManifold_restrictScalars ℝ inferInstance
  have hn : (1 : ℕ∞ω) ≤ ∞ := by simp
  constructor
  · intro hf
    have hd : MDifferentiable I J f := hf.contMDiff.mdifferentiable (by simp)
    have hdf x := ((hd x).injective_mfderiv_restrictScalars_iff ℝ).2
      (hf.isImmersion.mfderiv_injective (by simp) x)
    exact ⟨⟨(hf.contMDiff.restrictScalars ℝ).isImmersion_of_injective_mfderiv hn hdf,
      hf.isEmbedding⟩, hd⟩
  · rintro ⟨hf, hd⟩
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact ⟨isImmersion_iff_forall_isImmersionAt.2 fun x => isEmptyElim x, hf.isEmbedding⟩
    have hdf x := ((hd x).injective_mfderiv_restrictScalars_iff ℝ).1
      (hf.isImmersion.mfderiv_injective (by simp) x)
    have : FiniteDimensional ℂ E := finiteDimensional_of_injective_mfderiv (hdf x₀)
    exact hd.isSmoothEmbedding_of_isEmbedding_of_injective_mfderiv hf.isEmbedding hdf ∞

end TauCeti
