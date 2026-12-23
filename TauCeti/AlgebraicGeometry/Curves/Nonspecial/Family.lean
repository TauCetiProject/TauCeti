/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonspecial
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Nonspecial line bundles on a constant family of curves

Let `X` be a smooth proper geometrically connected curve over a field `k`, `T` a scheme over `k`
and `L` a line bundle on `X_T = T ×ₖ X`. At each point of the rank-one nonspecial locus of `L`,
where the fibre of `L` has `h⁰ = 1` and `h¹ = 0`, the fibre of `L` has degree equal to the genus of
`X`
(`InvertibleSheaf.eulerDegree_fiber_eq_genus_of_mem_rankOneNonspecialLocus`), by the Riemann–Roch
formula and the invariance of the genus under extension of the ground field.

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

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

/-- On a smooth proper geometrically connected curve over a field, a line bundle has degree equal
to the genus on each residue fibre over its rank-one nonspecial locus. -/
theorem eulerDegree_fiber_eq_genus_of_mem_rankOneNonspecialLocus
    {T : Over (Spec (.of k))} (L : InvertibleSheaf (Limits.pullback T.hom f)) {t : T.left}
    (ht : t ∈ L.rankOneNonspecialLocus (pullback.fst T.hom f)) :
    letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
      (T.left.residueField t) = X.genus k := by
  let π := pullback.fst T.hom f
  let K := T.left.residueField t
  let _ : (π.fiber t).Over (Spec (.of K)) := π.fiberOverSpecResidueField t
  let _ : Algebra k K :=
    (Spec.preimage (T.left.fromSpecResidueField t ≫ T.hom)).hom.toAlgebra
  have hmap : Spec.algebraMap k K = T.left.fromSpecResidueField t ≫ T.hom := Spec.map_preimage _
  have H : IsPullback (π.fiberι t ≫ pullback.snd T.hom f) (π.fiber t ↘ Spec (.of K)) f
      (Spec.algebraMap k K) := by
    rw [hmap]
    exact (IsPullback.of_hasPullback π (T.left.fromSpecResidueField t)).paste_horiz
      (IsPullback.of_hasPullback T.hom f).flip
  have : IsProper (π.fiber t ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (π.fiber t ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (π.fiber t ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hg := finrank_cohomology_trivial_eq_of_isPullback (k := k) (K := K) (X := X)
    (Y := π.fiber t) H 1
  rw [InvertibleSheaf.mem_rankOneNonspecialLocus_iff] at ht
  have h0 : finrank K (Cohomology ((InvertibleSheaf.pullback (π.fiberι t)).obj L).obj 0) = 1 := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact (Scheme.Modules.fiberCohomologyFinrank_def L.obj π 0 t).symm.trans ht.1
  have h1 : finrank K (Cohomology ((InvertibleSheaf.pullback (π.fiberι t)).obj L).obj 1) = 0 := by
    rw [InvertibleSheaf.pullback_obj_obj]
    have := ht.2
    exact Module.finrank_zero_of_subsingleton
  have ht0 := finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral K (X := π.fiber t)
  refine (InvertibleSheaf.eulerDegree_eq_finrank_sub K _).trans ?_
  rw [h0, h1, ht0, Scheme.genus_def, hg]
  omega

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
