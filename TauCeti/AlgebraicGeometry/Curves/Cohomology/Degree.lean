/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Cohomology in degree one less than the genus

On a smooth proper geometrically connected curve, zeroth cohomology of a line bundle of
degree `g - 1` vanishes exactly when its first cohomology vanishes.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- A line bundle of degree one less than the genus has no sections precisely when its first
cohomology vanishes. -/
theorem subsingleton_cohomology_zero_iff_one_of_eulerDegree_eq_genus_sub_one
    (L : InvertibleSheaf X)
    (hdeg : let _ : FiniteDimensional k (Cohomology (trivial X).obj 1) :=
      finite_cohomology_of_isProper k (trivial X).obj 1
      L.eulerDegree k = (X.genus k : ℤ) - 1) :
    Subsingleton (Cohomology L.obj 0) ↔ Subsingleton (Cohomology L.obj 1) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : FiniteDimensional k (Cohomology (trivial X).obj 0) :=
    finite_cohomology_of_isProper k (trivial X).obj 0
  have : FiniteDimensional k (Cohomology (trivial X).obj 1) :=
    finite_cohomology_of_isProper k (trivial X).obj 1
  have : FiniteDimensional k (Cohomology L.obj 0) := finite_cohomology_of_isProper k L.obj 0
  have : FiniteDimensional k (Cohomology L.obj 1) := finite_cohomology_of_isProper k L.obj 1
  -- Use the local finite-dimensionality instance in the genus formula.
  change L.eulerDegree k = (X.genus k : ℤ) - 1 at hdeg
  rw [eulerDegree_eq_finrank_sub, finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral,
    Scheme.genus_def] at hdeg
  have heq : finrank k (Cohomology L.obj 0) = finrank k (Cohomology L.obj 1) := by omega
  calc
    Subsingleton (Cohomology L.obj 0) ↔ finrank k (Cohomology L.obj 0) = 0 :=
      Module.finrank_zero_iff.symm
    _ ↔ finrank k (Cohomology L.obj 1) = 0 := by rw [heq]
    _ ↔ Subsingleton (Cohomology L.obj 1) := Module.finrank_zero_iff

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
