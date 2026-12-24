/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Elliptic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Quasiregular.Precomposition

/-!
# Quasiregular ellipticity does not depend on the orientation

An oriented Riemannian manifold `N` of dimension `n ≥ 1` with boundaryless model is
`K`-quasiregularly elliptic exactly when it is so for the opposite orientation, with the same
constant `K`.

A non-constant quasiregular map `f : ℝⁿ → N` is itself not quasiregular for the opposite orientation
of `N` (`TauCeti.IsQuasiregularMap.not_isQuasiregularMap_neg_right`). But `f` is `K`-quasiregular
from the opposite orientation of `ℝⁿ` to the opposite orientation of `N`, and a reflection `R` is
`1`-quasiregular from the standard orientation of `ℝⁿ` to the opposite one. So `f ∘ R` is a
non-constant `K`-quasiregular map from `ℝⁿ`, with its standard orientation, to `N` with the opposite
orientation.

## Main results

* `TauCeti.isKQuasiregularlyElliptic_neg_iff`, `TauCeti.isQuasiregularlyElliptic_neg_iff`:
  quasiregular ellipticity, with or without a fixed constant, does not depend on the orientation.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, p. 1.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oN : Manifold.Orientation J N (Fin n)} {K : ℝ}

/-- A `K`-quasiregularly elliptic manifold is `K`-quasiregularly elliptic for the opposite
orientation. -/
private theorem IsKQuasiregularlyElliptic.neg (h : IsKQuasiregularlyElliptic oN K) :
    IsKQuasiregularlyElliptic (-oN) K := by
  obtain ⟨f, hf, x, y, hxy⟩ := isKQuasiregularlyElliptic_iff.mp h
  have he : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ≠ 0 := by simp
  let R := (ℝ ∙ EuclideanSpace.single (0 : Fin n) (1 : ℝ))ᗮ.reflection
  have hR : LinearMap.det R.toLinearMap < 0 := by
    have hdet := linearEquiv_det_reflection_orthogonal_singleton (𝕜 := ℝ) he
    rw [LinearEquiv.coe_det] at hdet
    exact hdet.trans_lt neg_one_lt_zero
  refine isKQuasiregularlyElliptic_iff.mpr ⟨f ∘ R, ?_, R.symm x, R.symm y, by simpa using hxy⟩
  simpa using (isKQuasiregularMap_neg_neg_iff.mpr hf).comp_isLocalDiffeomorph
    (R.isKQuasiregularMap_one_neg_right hR _)
    R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (by simp)

/-- **Quasiregular ellipticity does not depend on the orientation**, and the constant is the
same for both orientations. -/
@[simp]
theorem isKQuasiregularlyElliptic_neg_iff :
    IsKQuasiregularlyElliptic (-oN) K ↔ IsKQuasiregularlyElliptic oN K :=
  ⟨fun h ↦ neg_neg oN ▸ h.neg, IsKQuasiregularlyElliptic.neg⟩

/-- **Quasiregular ellipticity does not depend on the orientation.** -/
@[simp]
theorem isQuasiregularlyElliptic_neg_iff :
    IsQuasiregularlyElliptic (-oN) ↔ IsQuasiregularlyElliptic oN := by
  simp only [isQuasiregularlyElliptic_iff_exists_isKQuasiregularlyElliptic,
    isKQuasiregularlyElliptic_neg_iff]

end TauCeti
