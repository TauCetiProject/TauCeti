/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Flat

/-!
# Flatness of projective spectra

Flatness of the graded pieces in all sufficiently high degrees implies flatness of the projective
spectrum over the coefficient ring. The proof uses the degree-zero localizations on the standard
affine cover.
-/

public section

namespace AlgebraicGeometry.Proj

open CategoryTheory HomogeneousLocalization

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The structure morphism is flat when all sufficiently high graded pieces are flat. -/
theorem flat_toSpecCoeff_of_eventually_flat (N : ℕ)
    (hflat : ∀ n, N ≤ n → Module.Flat R (𝒜 n)) : Flat (toSpecCoeff 𝒜) := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat) (affineOpenCover 𝒜).openCover ?_
  intro i
  change Σ n : PNat, 𝒜 n at i
  change Flat (awayι 𝒜 (i.2 : A) i.2.property i.1.pos ≫ toSpecCoeff 𝒜)
  rw [awayι_toSpecCoeff, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr
    (Away.flat_of_eventually_flat i.2.property i.1.pos N hflat)

end AlgebraicGeometry.Proj
