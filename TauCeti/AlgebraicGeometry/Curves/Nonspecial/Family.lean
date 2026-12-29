/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.Family
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Nonspecial line bundles on a family of curves

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves of genus `g`, over an
arbitrary scheme `S`, and let `L` be a line bundle on `X`. At each point of the rank-one nonspecial
locus of `L`, where the fibre of `L` has `h⁰ = 1` and `h¹ = 0`, the fibre of `L` has degree `g`
(`InvertibleSheaf.eulerDegree_fiber_eq_of_mem_rankOneNonspecialLocus`), by the Riemann–Roch
formula.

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

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-- On a smooth proper family of geometrically connected curves of genus `g`, a line bundle has
degree `g` on each residue fibre over its rank-one nonspecial locus. -/
theorem eulerDegree_fiber_eq_of_mem_rankOneNonspecialLocus {g : ℕ} (hg : f.HasGenus g)
    (L : InvertibleSheaf X) {s : S} (hs : s ∈ L.rankOneNonspecialLocus f) :
    letI := f.fiberOverSpecResidueField s
    ((InvertibleSheaf.pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s) = g := by
  let K := S.residueField s
  let _ : (f.fiber s).Over (Spec (.of K)) := f.fiberOverSpecResidueField s
  have H : IsPullback (f.fiberι s) (f.fiber s ↘ Spec (.of K)) f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  have : IsProper (f.fiber s ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (f.fiber s ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (f.fiber s ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have hfib (M : InvertibleSheaf X) (n : ℕ) : fiberCohomologyFinrank M.obj f n s =
      finrank K (Cohomology ((InvertibleSheaf.pullback (f.fiberι s)).obj M).obj n) := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact Scheme.Modules.fiberCohomologyFinrank_def M.obj f n s
  rw [InvertibleSheaf.mem_rankOneNonspecialLocus_iff] at hs
  have h0 := (hfib L 0).symm.trans hs.1
  have h1 : finrank K (Cohomology ((InvertibleSheaf.pullback (f.fiberι s)).obj L).obj 1) = 0 := by
    rw [InvertibleSheaf.pullback_obj_obj]
    have := hs.2
    exact Module.finrank_zero_of_subsingleton
  have ht0 := finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K (X := f.fiber s)
  have ht1 : finrank K (Cohomology (InvertibleSheaf.trivial (f.fiber s)).obj 1) = g := by
    rw [← hg.fiberCohomologyFinrank_eq s, Scheme.Modules.fiberCohomologyFinrank_def]
    exact (finrank_cohomology_congr K (InvertibleSheaf.pullbackTrivialObjIso (f.fiberι s)) 1).symm
  refine (InvertibleSheaf.eulerDegree_eq_finrank_sub K _).trans ?_
  rw [h0, h1, ht0, ht1]
  omega

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
