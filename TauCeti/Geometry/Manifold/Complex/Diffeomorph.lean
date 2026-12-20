/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Diffeomorphisms preserving the canonical almost complex structures

A diffeomorphism of the underlying real manifolds of two complex manifolds is a biholomorphism
exactly when it pulls back the target's canonical almost complex structure to the source's.

## Main declarations

* `Diffeomorph.pullback_ofComplexManifold_eq_iff`: the pullback test for holomorphicity.
* `Diffeomorph.ofComplexStructurePullback`: the resulting biholomorphism.
* `Diffeomorph.pullback_ofComplexManifold_restrictScalarsSelf`: a biholomorphism preserves the
  canonical almost complex structures.
* `Diffeomorph.restrictScalarsSelf_ofComplexStructurePullback` and
  `Diffeomorph.ofComplexStructurePullback_restrictScalarsSelf`: the two conversions are inverse.
* `Diffeomorph.symm_ofComplexStructurePullback`: the resulting biholomorphism respects inversion.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open TauCeti SmoothAlmostComplexStructure

namespace Diffeomorph

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

/-- A diffeomorphism of the underlying real manifolds is holomorphic exactly when it preserves
their canonical almost complex structures. -/
theorem pullback_ofComplexManifold_eq_iff (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N) :
    pullback e (ofComplexManifold E' N) = ofComplexManifold E M ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') e :=
  eq_comm.trans ((eq_pullback_iff_isPseudoholomorphic e _).trans
    isPseudoholomorphic_ofComplexManifold_iff)

/-- A diffeomorphism preserving the canonical almost complex structures is a biholomorphism. -/
def ofComplexStructurePullback (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N)
    (h : pullback e (ofComplexManifold E' N) = ofComplexManifold E M) :
    M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N where
  toEquiv := e.toEquiv
  contMDiff_toFun := by
    rw [coe_toEquiv]
    exact ((e.pullback_ofComplexManifold_eq_iff).1 h).contMDiff
  contMDiff_invFun := by
    rw [← symm_toEquiv, coe_toEquiv]
    exact ((e.symm.pullback_ofComplexManifold_eq_iff).1
      (pullback_symm_eq_of_pullback_eq h)).contMDiff

/-- Upgrading a real diffeomorphism to a biholomorphism preserves its underlying map. -/
@[simp]
theorem coe_ofComplexStructurePullback (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N)
    (h : pullback e (ofComplexManifold E' N) = ofComplexManifold E M) :
    ⇑(e.ofComplexStructurePullback h) = e :=
  (rfl)

/-- The inverse biholomorphism comes from the corresponding pullback by the inverse
diffeomorphism. -/
@[simp]
theorem symm_ofComplexStructurePullback (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N)
    (h : pullback e (ofComplexManifold E' N) = ofComplexManifold E M) :
    (e.ofComplexStructurePullback h).symm =
      e.symm.ofComplexStructurePullback (pullback_symm_eq_of_pullback_eq h) :=
  (rfl)

/-- A biholomorphism pulls back the canonical almost complex structure of its target to the
canonical almost complex structure of its source. -/
@[simp]
theorem pullback_ofComplexManifold_restrictScalarsSelf
    (e : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    pullback (e.restrictScalarsSelf ℝ) (ofComplexManifold E' N) = ofComplexManifold E M := by
  rw [pullback_ofComplexManifold_eq_iff, coe_restrictScalarsSelf]
  exact e.mdifferentiable (by simp)

/-- Restricting a diffeomorphism upgraded to a biholomorphism recovers the original
diffeomorphism. -/
@[simp]
theorem restrictScalarsSelf_ofComplexStructurePullback
    (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ N)
    (h : pullback e (ofComplexManifold E' N) = ofComplexManifold E M) :
    (e.ofComplexStructurePullback h).restrictScalarsSelf ℝ = e :=
  coeFn_injective (by simp only [coe_restrictScalarsSelf, coe_ofComplexStructurePullback])

/-- Upgrading the real restriction of a biholomorphism recovers the original biholomorphism. -/
@[simp]
theorem ofComplexStructurePullback_restrictScalarsSelf
    (e : M ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E')⟯ N) :
    (e.restrictScalarsSelf ℝ).ofComplexStructurePullback
      e.pullback_ofComplexManifold_restrictScalarsSelf = e :=
  coeFn_injective (by simp only [coe_ofComplexStructurePullback, coe_restrictScalarsSelf])

end Diffeomorph
