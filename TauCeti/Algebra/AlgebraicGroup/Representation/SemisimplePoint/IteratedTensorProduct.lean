/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor

/-!
# Semisimple points of a finite product of affine groups

Over a perfect field, a point of a finite product of affine groups is semisimple exactly when its
image in every factor is. This is the finite-family form of
`TauCeti.HopfAlgebra.isSemisimplePoint_pointsMulEquiv_iff`.

## Main results

* `TauCeti.HopfAlgebra.isSemisimplePoint_iteratedTensorProduct_iff`: semisimplicity is tested on the
  factors.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 9.
-/

public section

open CommHopfAlgCat WithConv

namespace TauCeti.HopfAlgebra

universe u w x

variable {k : Type u} [Field k] {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{max u w} k}
  {K : Type x} [Field K] [Algebra k K]

/-- Over a perfect field, a point of a finite product of affine groups is semisimple exactly when
its image in every factor is semisimple. -/
theorem isSemisimplePoint_iteratedTensorProduct_iff [PerfectField K]
    {g : WithConv (iteratedTensorProduct k H →ₐ[k] K)} :
    IsSemisimplePoint g ↔
      ∀ i, IsSemisimplePoint (BialgHom.mapDomain (includeFactor k H i).hom g) := by
  refine ⟨fun hg i ↦ hg.mapDomain _, fun hg ↦ ?_⟩
  refine iteratedTensorProduct_points_induction (A := CommAlgCat.of k K)
    (P := fun p ↦ IsSemisimplePoint p) isSemisimplePoint_one
    (fun _ _ hc h h' ↦ h.mul_of_commute h' hc) g fun i ↦ ?_
  rw [iteratedTensorProductPointsMulEquiv_apply,
    ← TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map]
  exact (hg i).mapDomain _

end TauCeti.HopfAlgebra
