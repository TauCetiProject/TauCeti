/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.GeometricSemisimplePoint
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Points of diagonalizable groups are semisimple

A representation of a diagonalizable group `D(G) = Spec R[G]` decomposes into weight submodules
(the internal direct sum of character spaces). Consequently, every point of `D(G)` acts on each
representation by scalar multiplication on each weight space, making the underlying linear
endomorphism diagonalizable and therefore semisimple.

This file proves that **every point of a diagonalizable group is semisimple**: for any commutative
semiring `R`, any commutative group `G`, and any field `K` equipped with an `R`-algebra structure,
every point `g : WithConv (R[G] →ₐ[R] K)` acts on every finitely generated comodule by a semisimple
linear automorphism.

As a consequence, over a perfect field `K`, the multiplicative Jordan decomposition of every point
`g` of a diagonalizable group is trivial: `g_s = g` and `g_u = 1`.

Moreover the product of a semisimple point of an affine group and a commuting point that comes from
a monoid algebra, for instance from a diagonalizable group, is semisimple, over any field.

The result applies immediately to split tori and the roots-of-unity groups `μ_n`. Using the generic
object property
`geometricallySemisimplePointsCommHopfAlgProperty`, this file also packages the geometric statement
for diagonalizable groups, which likewise applies directly to split tori.

## Main declarations

* `TauCeti.DiagonalizableGroup.isSemisimplePoint`: every point of a diagonalizable group is a
  semisimple point.
* `TauCeti.HopfAlgebra.IsSemisimplePoint.mul_mapDomain_monoidAlgebra`: multiplication by a commuting
  point that comes from a monoid algebra, for instance from a diagonalizable group, preserves
  semisimple points.
* `TauCeti.DiagonalizableGroup.semisimplePart_eq_self` and
  `TauCeti.DiagonalizableGroup.unipotentPart_eq_one`: the Jordan factors of a point of a
  diagonalizable group are the point itself and the identity.
* `TauCeti.DiagonalizableGroup.geometricallySemisimplePointsCommHopfAlgProperty`: diagonalizable
  groups have only semisimple geometric points.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u v x

namespace DiagonalizableGroup

variable {R : Type u} {G : Type v} {K : Type x}
variable [CommSemiring R] [CommGroup G] [Field K] [Algebra R K]

/-- **Every point of the diagonalizable group `D(G)` is semisimple.** -/
theorem isSemisimplePoint (g : WithConv (MonoidAlgebra R G →ₐ[R] K)) :
    HopfAlgebra.IsSemisimplePoint g := by
  rw [HopfAlgebra.isSemisimplePoint_iff_forall_isSemisimple_endOfPoint]
  intro M
  exact Comodule.isSemisimple_endOfPoint_monoidAlgebra g.ofConv

section JordanDecomposition

variable {k : Type u} {G : Type u} {K : Type u}
variable [Field k] [CommGroup G] [Field K] [Algebra k K] [PerfectField K]

/-- **The semisimple part of a point of a diagonalizable group is the point itself.** -/
@[simp]
theorem semisimplePart_eq_self (g : WithConv (MonoidAlgebra k G →ₐ[k] K)) :
    HopfAlgebra.Point.semisimplePart k (MonoidAlgebra k G) K g = g :=
  HopfAlgebra.Point.semisimplePart_eq_self k (MonoidAlgebra k G) K (fun M ↦ by
    have h := isSemisimplePoint (R := k) (G := G) (K := K) g
    exact (HopfAlgebra.isSemisimplePoint_def g).mp h M)

/-- **The unipotent part of a point of a diagonalizable group is trivial.** -/
@[simp]
theorem unipotentPart_eq_one (g : WithConv (MonoidAlgebra k G →ₐ[k] K)) :
    HopfAlgebra.Point.unipotentPart k (MonoidAlgebra k G) K g = 1 :=
  HopfAlgebra.Point.unipotentPart_eq_one_of_isSemisimple k (MonoidAlgebra k G) K (fun M ↦ by
    have h := isSemisimplePoint (R := k) (G := G) (K := K) g
    exact (HopfAlgebra.isSemisimplePoint_def g).mp h M)

end JordanDecomposition

end DiagonalizableGroup

/-- The product of a semisimple point and a commuting point that is the image of a point of a monoid
algebra `R[G]`, for instance of a diagonalizable group, is semisimple. Unlike
`TauCeti.HopfAlgebra.IsSemisimplePoint.mul_of_commute` this does not need a perfect field, because
the second factor is diagonalizable in every representation. -/
theorem HopfAlgebra.IsSemisimplePoint.mul_mapDomain_monoidAlgebra {R : Type u} {H : Type v}
    {K : Type x} {G : Type*} [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H] [Field K]
    [Algebra R K] [Monoid G] {g : WithConv (H →ₐ[R] K)} (hg : IsSemisimplePoint g)
    (l : H →ₐc[R] MonoidAlgebra R G) (t : WithConv (MonoidAlgebra R G →ₐ[R] K))
    (h : Commute g (BialgHom.mapDomain l t)) :
    IsSemisimplePoint (g * BialgHom.mapDomain l t) := by
  rw [isSemisimplePoint_iff_forall_isSemisimple_endOfPoint] at hg ⊢
  intro M
  let _ : Comodule R (MonoidAlgebra R G) M := Comodule.Corestrict l.toCoalgHom
  have ht := Comodule.iSup_eigenspace_endOfPoint_eq_top (V := M) t.ofConv
  rw [Comodule.endOfPoint_corestrict, ← ofConv_toConv (t.ofConv.comp _),
    ← BialgHom.mapDomain_apply] at ht
  have hc := h.map (Comodule.pointsRepresentation M)
  rw [Comodule.pointsRepresentation_apply, Comodule.pointsRepresentation_apply] at hc
  rw [← Comodule.pointsRepresentation_apply, map_mul, Comodule.pointsRepresentation_apply,
    Comodule.pointsRepresentation_apply]
  exact (hg M).mul_of_commute_of_iSup_eigenspace_eq_top hc ht

section ObjectPropertyExamples

variable (k : Type u) [Field k]

namespace DiagonalizableGroup

/-- **Every diagonalizable group has only semisimple geometric points.** -/
theorem geometricallySemisimplePointsCommHopfAlgProperty (G : Type v) [CommGroup G] :
    TauCeti.geometricallySemisimplePointsCommHopfAlgProperty k
      (CommHopfAlgCat.of k (MonoidAlgebra k G)) := by
  rw [TauCeti.geometricallySemisimplePointsCommHopfAlgProperty_iff]
  intro g
  exact isSemisimplePoint g

end DiagonalizableGroup

end ObjectPropertyExamples

end TauCeti
