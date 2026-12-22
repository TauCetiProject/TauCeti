/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Comodule
import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent

/-!
# The Lie algebra of a unipotent subgroup acts nilpotently

Let `U` be a unipotent closed subgroup of an affine group `G` over a field, and let `V` be a
finite-dimensional representation of `G`. Every element of the Lie algebra of `U` acts on `V` by a
nilpotent endomorphism: the left-invariant vector fields of `U` are locally nilpotent, and the
action of a tangent vector of `U` on `V` is that of its image in the Lie algebra of `G`.

The characteristic is arbitrary, and neither `U` nor `G` need be reduced or of finite type.

## Main results

* `TauCeti.HopfIdeal.isNilpotent_differential_of_mem_lieSubalgebra`: the Lie algebra of a unipotent
  closed subgroup acts nilpotently on the finite-dimensional representations of the ambient group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.3 and §14.d.
-/

public section

namespace TauCeti.HopfIdeal

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

open Comodule in
/-- **The Lie algebra of a unipotent closed subgroup acts nilpotently** on every
finite-dimensional representation of the ambient group. -/
theorem isNilpotent_differential_of_mem_lieSubalgebra {J : HopfIdeal k H}
    (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] [FiniteDimensional k V]
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hd : d ∈ J.lieSubalgebra (B := k)) :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) d) := by
  rw [lieSubalgebra_eq_range] at hd
  obtain ⟨e, rfl⟩ := hd
  let _ : Comodule k (H ⧸ J.toIdeal) V :=
    Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  have heq : Comodule.differential (R := k) (H := H) (M := V) (J.quotientLieHom e) =
      Comodule.differential (R := k) (H := H ⧸ J.toIdeal) (M := V) e := by
    ext v
    rw [Comodule.differential_corestrict, quotientLieHom_apply]
  rw [LieHom.coe_toLinearMap, heq]
  exact
    isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
      (hJ.exists_iterate_leftInvariantDerivation_eq_zero e)

end TauCeti.HopfIdeal
