/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.Family
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyConnected

/-!
# Nonspecial line bundles on a family of curves

Let `f : X ⟶ S` be a proper family of geometrically reduced and geometrically connected schemes of
genus `g`, over an arbitrary scheme `S`, for instance a smooth proper family of geometrically
connected curves, and let `L` be a line bundle on `X`. At each point of the rank-one nonspecial
locus of `L`, where the fibre of `L` has `h⁰ = 1` and `h¹ = 0`, the fibre of `L` has degree `g`
(`InvertibleSheaf.eulerDegree_fiber_eq_of_mem_rankOneNonspecialLocus`), by the Riemann–Roch
formula (`InvertibleSheaf.eulerDegree_eq_of_subsingleton`).

## References

* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [GeometricallyReduced f]
  [GeometricallyConnected f]

/-- On a proper family of geometrically reduced and geometrically connected schemes of genus `g`,
for instance a smooth proper family of geometrically connected curves, a line bundle has degree `g`
on each residue fibre over its rank-one nonspecial locus. -/
theorem eulerDegree_fiber_eq_of_mem_rankOneNonspecialLocus {g : ℕ} (hg : f.HasGenus g)
    (L : InvertibleSheaf X) {s : S} (hs : s ∈ L.rankOneNonspecialLocus f) :
    letI := f.fiberOverSpecResidueField s
    ((InvertibleSheaf.pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s) = g := by
  let K := S.residueField s
  let _ : (f.fiber s).Over (Spec (.of K)) := f.fiberOverSpecResidueField s
  have H : IsPullback (f.fiberι s) (f.fiber s ↘ Spec (.of K)) f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have : IsProper (f.fiber s ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyReduced (f.fiber s ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (f.fiber s ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial (f.fiber s)).obj 1) :=
    finite_cohomology_of_isProper K _ 1
  rw [InvertibleSheaf.mem_rankOneNonspecialLocus_iff] at hs
  have : Subsingleton (Cohomology ((InvertibleSheaf.pullback (f.fiberι s)).obj L).obj 1) := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact hs.2
  have h0 : finrank K (Cohomology ((InvertibleSheaf.pullback (f.fiberι s)).obj L).obj 0) = 1 := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact (Scheme.Modules.fiberCohomologyFinrank_def L.obj f 0 s).symm.trans hs.1
  rw [InvertibleSheaf.eulerDegree_eq_of_subsingleton K, h0,
    (Scheme.hasGenus_genus K (f.fiber s)).unique (hg.of_isPullback H)]
  simp

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
