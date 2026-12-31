/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimplicity of the adjoint action of a closed subgroup

Let `L` be a closed subgroup of an affine group `G` of finite type over an algebraically closed
field `k`. If `L` is reduced and linearly reductive, then `L(k)` acts semisimply on the Lie algebra
of `G` through the adjoint representation. The adjoint comodule is completely reducible over the
coordinate ring of `L`, and since `L` is reduced its rational points detect the subcomodules.

Over a field of characteristic zero, not necessarily algebraically closed, a group `Γ` of rational
points of `G` that acts semisimply on one faithful representation acts semisimply on the Lie algebra
of `G`, because it acts semisimply on every representation
(`TauCeti.Comodule.IsFaithful.isSemisimpleRepresentation_basePointsRepresentation_comp`).

## Main results

* `TauCeti.HopfIdeal.isSemisimpleRepresentation_adjointRepresentation_comp`: the rational points of
  a reduced linearly reductive closed subgroup act semisimply on the Lie algebra of the ambient
  group.
* `TauCeti.Comodule.IsFaithful.isSemisimpleRepresentation_adjointRepresentation_comp`: a group of
  rational points acting semisimply on a faithful representation acts semisimply on the Lie algebra.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10 and §22.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Over an algebraically closed field, the rational points of a reduced linearly reductive closed
subgroup act semisimply on the Lie algebra of the ambient group. -/
theorem isSemisimpleRepresentation_adjointRepresentation_comp (J : HopfIdeal k H)
    [IsReduced (FiniteTypeCommHopfAlgCat.quotient H J)]
    (hJ : linearlyReductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J).obj) :
    Representation.IsSemisimpleRepresentation ((Derivation.adjointRepresentation k H k).comp
      (CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k)).subtype) := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  let M := Module.Dual k (Bialgebra.CotangentSpace k H)
  let q := (CommHopfAlgCat.mkQuotient H.obj J).hom
  -- Restrict the adjoint comodule to the closed subgroup, where it is completely reducible.
  let _ : Comodule k (FiniteTypeCommHopfAlgCat.quotient H J) M := Comodule.Corestrict q.toCoalgHom
  have h := (((linearlyReductiveCommHopfAlgProperty_iff _ _).mp hJ).isCompletelyReducible
    (V := M)).isSemisimpleRepresentation_basePointsRepresentation
  let φ : WithConv ((CommHopfAlgCat.quotient H.obj J) →ₐ[k] k) →* WithConv (H →ₐ[k] k) :=
    BialgHom.mapDomain (A := k) q
  have hN : CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of k k) = φ.range :=
    SetLike.coe_injective (CommHopfAlgCat.range_mapDomain_mkQuotient H.obj J).symm
  rw [hN, ← φ.rangeRestrict.isSemisimpleRepresentation_comp_surjective_iff
    φ.rangeRestrict_surjective]
  let e : Representation.Equiv
      (Comodule.basePointsRepresentation (R := k) (H := CommHopfAlgCat.quotient H.obj J) M)
      (((Derivation.adjointRepresentation k H k).comp φ.range.subtype).comp φ.rangeRestrict) :=
    .mk (Derivation.cotangentLinearEquiv (B := k)) fun g ↦ by
      ext1 x
      have hg := LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := M) q g) x
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hg,
        Derivation.cotangentLinearEquiv_basePointsRepresentation, MonoidHom.comp_apply,
        MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.coe_rangeRestrict,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact e.isSemisimpleRepresentation_iff.mp h

end TauCeti.HopfIdeal

namespace TauCeti

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Over a field of characteristic zero, a group of rational points that acts semisimply on one
faithful representation acts semisimply on the Lie algebra through the adjoint representation. -/
theorem Comodule.IsFaithful.isSemisimpleRepresentation_adjointRepresentation_comp
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp Γ.subtype)) :
    Representation.IsSemisimpleRepresentation
      ((Derivation.adjointRepresentation k H k).comp Γ.subtype) := by
  have := hV.finiteType
  let _ := Derivation.adjointComodule (R := k) (H := H)
  let e : Representation.Equiv
      ((Comodule.basePointsRepresentation (R := k) (H := H)
        (Module.Dual k (Bialgebra.CotangentSpace k H))).comp Γ.subtype)
      ((Derivation.adjointRepresentation k H k).comp Γ.subtype) :=
    .mk (Derivation.cotangentLinearEquiv (B := k)) fun g ↦
      LinearMap.ext (Derivation.cotangentLinearEquiv_basePointsRepresentation g.val)
  exact e.isSemisimpleRepresentation_iff.mp
    (hV.isSemisimpleRepresentation_basePointsRepresentation_comp hΓ)

end TauCeti
