/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Fixed
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.Lie.Basic

/-!
# The invariant vectors of the adjoint representation

For a geometrically connected affine group over a field of characteristic zero,
the invariant vectors of its rational adjoint representation are exactly the center of
its tangent Lie algebra. Thus the entire group fixes each central tangent vector after
extension to any commutative value algebra, even one with nilpotents.

This is the comparison needed to show that Lie-central tangent vectors give central
dual-number points. If the field is algebraically closed, a tangent vector is fixed by all rational
points exactly when it is central. The action on the center as a subrepresentation is trivial.

Over any commutative ring for which the cotangent space at the identity is finite projective, the
differential of the adjoint representation is injective exactly when the center of the Lie algebra
is zero (`TauCeti.differential_adjointComodule_injective_iff`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 22.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open TauCeti
open scoped TensorProduct

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Derivation.adjointComodule

/-- The Lie algebra of an affine group acts faithfully on itself by the differential of the adjoint
representation exactly when its center is zero. -/
theorem differential_adjointComodule_injective_iff {R H : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] :
    Function.Injective (Comodule.differential (R := R) (H := H)
      (M := Module.Dual R (Bialgebra.CotangentSpace R H))) ↔
      LieAlgebra.center R (Module.Dual R (Bialgebra.CotangentSpace R H)) = ⊥ := by
  rw [← LieAlgebra.self_module_ker_eq_center, ← LieAlgebra.ad_ker_eq_self_module_ker,
    LieHom.ker_eq_bot, ← (Derivation.cotangentLinearEquiv (R := R) (A := H)).injective_comp]
  exact iff_of_eq (congrArg _ (funext differential_adjointComodule_cotangentLinearEquiv))

end TauCeti

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

attribute [local instance] Derivation.adjointComodule

/-- For a geometrically connected group over a field of characteristic zero, a tangent vector is
rationally fixed under the adjoint action exactly when it lies in the center of the tangent Lie
algebra. -/
theorem coact_adjointComodule_eq_tmul_one_iff_mem_center
    {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    Comodule.coact (R := k) (C := H) x = x ⊗ₜ[k] (1 : H) ↔
      x ∈ LieAlgebra.center k (Module.Dual k (Bialgebra.CotangentSpace k H)) := by
  rw [Comodule.coact_eq_tmul_one_iff_forall_differential_eq_zero_of_geometricallyConnected hH,
    LieModule.mem_maxTrivSubmodule]
  simp only [Derivation.differential_adjointComodule]
  constructor
  · intro hx y
    simpa only [LieEquiv.symm_apply_apply] using hx (Derivation.cotangentDualLieEquiv y)
  · intro hx d
    exact hx _

/-- Every algebra-valued point of a geometrically connected affine group over a field of
characteristic zero fixes the scalar extension of each central tangent vector. The value algebra may
be nonreduced. -/
theorem endOfPoint_tmul_of_mem_center
    {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {x : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ LieAlgebra.center k (Module.Dual k (Bialgebra.CotangentSpace k H)))
    {A : Type*} [CommSemiring A] [Algebra k A] (g : H →ₐ[k] A) (a : A) :
    Comodule.endOfPoint (Module.Dual k (Bialgebra.CotangentSpace k H)) g (a ⊗ₜ[k] x) =
      a ⊗ₜ[k] x :=
  Comodule.endOfPoint_tmul_of_coact_eq_tmul_one
    ((coact_adjointComodule_eq_tmul_one_iff_mem_center hH x).mpr hx) g a

/-- For a geometrically connected affine group over an algebraically closed field of characteristic
zero, the adjoint action of every rational point fixes a tangent vector exactly when the vector is
central in the tangent Lie algebra. -/
theorem forall_adjointRepresentation_eq_iff_mem_center
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    (∀ g, Derivation.adjointRepresentation k H k g d = d) ↔
      d ∈ LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have : IsReduced H := HopfAlgebra.isReduced_of_charZero k H
  obtain ⟨x, rfl⟩ := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).surjective d
  rw [LieEquiv.coe_toLieHom, LieEquiv.apply_mem_center_iff,
    ← coact_adjointComodule_eq_tmul_one_iff_mem_center hH,
    Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq]
  refine forall_congr' fun g ↦ ?_
  rw [Derivation.cotangentDualLieEquiv_apply,
    ← Derivation.cotangentLinearEquiv_basePointsRepresentation, EmbeddingLike.apply_eq_iff_eq]

end TauCeti.FiniteTypeCommHopfAlgCat
