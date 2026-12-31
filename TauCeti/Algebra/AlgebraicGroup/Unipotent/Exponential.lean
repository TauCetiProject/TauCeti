/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Comodule
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Local nilpotence of invariant vector fields on unipotent groups

Every tangent vector at the identity of a reduced finite-type affine group over an algebraically
closed field whose rational points are unipotent has a locally nilpotent invariant derivation on
its coordinate ring. By Kolchin's criterion such a group is unipotent in the comodule sense, and
the invariant derivations of a unipotent group are locally nilpotent
(`TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_eq_zero`).

The local-nilpotence statement holds in every characteristic. In characteristic zero,
Cartier's theorem removes the reducedness assumption, and every tangent vector consequently
defines the intrinsic polynomial exponential curve `Bialgebra.expPointPolynomial` and its
one-parameter homomorphisms `Bialgebra.expPointHom`. Local nilpotence is a conclusion here,
rather than an additional hypothesis on the tangent vector. No connectedness hypothesis or
choice of a matrix realization occurs in that conclusion.

The ground field need not be algebraically closed. Local nilpotence of an invariant vector field
is reflected by extension of the ground field, so it suffices that the points of the group in one
algebraically closed extension `K` are unipotent and that the base change to `K` is reduced. In
characteristic zero the second condition is automatic: every tangent vector of a finite-type
affine group with unipotent geometric points over a field of characteristic zero has an
intrinsic polynomial exponential curve over that field.

## Main declarations

* `TauCeti.HopfAlgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint`:
  automatic local nilpotence for reduced groups with unipotent points.
* `exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_of_charZero` in
  `TauCeti.HopfAlgebra`: the characteristic-zero form without a reducedness assumption.
* `exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_baseChange` in
  `TauCeti.HopfAlgebra`: local nilpotence over an arbitrary field, from unipotence of the points
  in an algebraically closed extension over which the group is reduced.
* `exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_baseChange_of_charZero`
  in `TauCeti.HopfAlgebra`: its characteristic-zero form, without a reducedness assumption.
* `TauCeti.HopfIdeal.isNilpotent_differential_of_mem_lieSubalgebra`: in characteristic zero, the Lie
  algebra of a closed subgroup with unipotent points acts nilpotently on every finite-dimensional
  representation of the ambient group.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §17.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
-/

public section

namespace TauCeti.HopfAlgebra

universe u v

section AlgClosed

variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- Every invariant tangent derivation on a reduced finite-type affine group over an
algebraically closed field with unipotent rational points is locally nilpotent. The group need
not be connected, and the field may have positive characteristic. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint
    [IsReduced H] (hH : ∀ g : WithConv (H →ₐ[k] k), IsUnipotentPoint g)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∀ h, ∃ m, (Bialgebra.leftInvariantDerivation d)^[m] h = 0 :=
  (unipotentCommHopfAlgProperty_of_forall_isUnipotentPoint
    hH).exists_iterate_leftInvariantDerivation_eq_zero d

/-- Invariant tangent derivations of a finite-type affine group over an algebraically closed
field of characteristic zero with unipotent rational points are locally nilpotent without any
reducedness assumption.
Thus every tangent vector is an admissible input to the intrinsic polynomial exponential. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_of_charZero
    [CharZero k] (hH : ∀ g : WithConv (H →ₐ[k] k), IsUnipotentPoint g)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∀ h, ∃ m, (Bialgebra.leftInvariantDerivation d)^[m] h = 0 := by
  have := isReduced_of_charZero k H
  exact exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint hH d

open Comodule in
/-- Over an algebraically closed field of characteristic zero, the Lie algebra of a closed subgroup
whose rational points are unipotent acts nilpotently on every finite-dimensional representation of
the ambient group. -/
theorem _root_.TauCeti.HopfIdeal.isNilpotent_differential_of_mem_lieSubalgebra [CharZero k]
    {I : HopfIdeal k H} (hI : ∀ g : WithConv ((H ⧸ I.toIdeal) →ₐ[k] k), IsUnipotentPoint g)
    (V : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k H V]
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hd : d ∈ I.lieSubalgebra (B := k)) :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) d) := by
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hd
  obtain ⟨d, rfl⟩ := hd
  let _ : Comodule k (H ⧸ I.toIdeal) V :=
    Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom I.toIdeal).toCoalgHom
  have h := exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_of_charZero
    hI d
  convert
    isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
      (M := V) h using 1
  rw [LinearMap.ext (Comodule.differential_corestrict V
    (Bialgebra.Quotient.mkBialgHom I.toIdeal) d), ← HopfIdeal.quotientLieHom_apply]

end AlgClosed

section FieldDescent

open scoped TensorProduct

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]

/-- Every invariant tangent derivation of a finite-type affine group `G` over a field `k` is
locally nilpotent, as soon as the points of `G` in one algebraically closed extension `K` of `k`
are unipotent and the base change `G_K` is reduced. The field `k` need not be algebraically closed
or perfect, and may have positive characteristic. Reducedness cannot be dropped: the points of
`μ_p` in characteristic `p` are trivial, while its invariant vector field `x ∂/∂x` is not
nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_baseChange
    [IsReduced (K ⊗[k] H)] (hH : ∀ g : WithConv (H →ₐ[k] K), IsUnipotentPoint g)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∀ h, ∃ m, (Bialgebra.leftInvariantDerivation d)^[m] h = 0 := by
  refine (Derivation.exists_iterate_baseChange_eq_zero_iff (S := K)
    (Bialgebra.leftInvariantDerivation d) (Module.Flat.tensorProduct_mk_injective k H K)).mp ?_
  rw [← Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue]
  refine exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint (fun g ↦ ?_) _
  simpa only [MulEquiv.apply_symm_apply] using
    (hH ((AlgHom.baseChangePointsMulEquiv (K := K)).symm g)).baseChangePointsMulEquiv (K := K)

/-- **Tangent vectors of unipotent groups in characteristic zero are locally nilpotent, over
every field.** If `k` has characteristic zero and the points of the finite-type affine group `G`
in one algebraically closed extension of `k` are unipotent, then every invariant tangent
derivation of `G` is locally nilpotent, with no reducedness assumption. Thus every tangent vector
of `G` is an admissible input to the intrinsic polynomial exponential over `k` itself. -/
theorem
    exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_baseChange_of_charZero
    [CharZero k] (hH : ∀ g : WithConv (H →ₐ[k] K), IsUnipotentPoint g)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∀ h, ∃ m, (Bialgebra.leftInvariantDerivation d)^[m] h = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := isReduced_of_charZero K (K ⊗[k] H)
  exact exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isUnipotentPoint_baseChange hH d

end FieldDescent

end TauCeti.HopfAlgebra
