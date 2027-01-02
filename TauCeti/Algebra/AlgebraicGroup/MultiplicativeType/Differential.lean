/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Differentiated actions of groups of multiplicative type

Over an arbitrary field, a tangent vector coming from a group of multiplicative type acts
semisimply on every rational representation, because it acts diagonally over an algebraic closure.
The representation can have arbitrary dimension, the characteristic is arbitrary, and the
homomorphism from the group of multiplicative type need not be a closed immersion. Tori are the main
example, by `TauCeti.torusCommHopfAlgProperty.multiplicativeType`.

## Main results

* `TauCeti.multiplicativeTypeCommHopfAlgProperty.isSemisimple_differential`: tangent vectors coming
  from a group of multiplicative type act semisimply.
* `TauCeti.multiplicativeTypeCommHopfAlgProperty.isSemisimple_differential_of_mem_lieSubalgebra`:
  the same for the Lie algebra of a closed subgroup of multiplicative type.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable {k : Type u} [Field k]

open scoped TensorProduct in
/-- **Tangent vectors of a group of multiplicative type act semisimply.** Over any field, a tangent
vector coming from a group of multiplicative type, for example from a torus that need not be split,
acts semisimply on every rational representation. -/
theorem multiplicativeTypeCommHopfAlgProperty.isSemisimple_differential
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : multiplicativeTypeCommHopfAlgProperty k T)
    {H : Type v} [CommRing H] [Bialgebra k H]
    (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V] (f : H →ₐc[k] T)
    (d : Derivation k T (Bialgebra.CounitAlgebra k T k)) :
    (Comodule.differential (R := k) (H := H) (M := V) (derivationComp f d)).IsSemisimple := by
  -- The action becomes diagonalizable over an algebraic closure.
  let K := AlgebraicClosure k
  obtain ⟨G, ⟨i⟩⟩ := (multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing k T).mp hT
  let _ := Comodule.baseChange (R := k) (H := H) (M := V) K
  refine .of_baseChange K ?_
  rw [← Comodule.differential_tangentBaseChangeLieEquiv_mapValue,
    Derivation.mapValue_derivationComp,
    BialgHom.tangentBaseChangeLieEquiv_derivationComp]
  exact isSemisimple_of_iSup_eigenspace_eq_top
    (DiagonalizableGroup.iSup_eigenspace_differential_eq_top_of_equiv (K ⊗[k] V)
      (_root_.CommHopfAlgCat.ofIso
        ((forget₂ (FiniteTypeCommHopfAlgCat K) (_root_.CommHopfAlgCat K)).mapIso i)) _ _)

/-- **The Lie algebra of a closed subgroup of multiplicative type acts semisimply** on every
rational representation of the ambient affine group, over any field. -/
theorem multiplicativeTypeCommHopfAlgProperty.isSemisimple_differential_of_mem_lieSubalgebra
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {V : Type w} [AddCommGroup V] [Module k V]
    [Comodule k G V] {I : HopfIdeal k G}
    (hI : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I))
    {d : Derivation k G (Bialgebra.CounitAlgebra k G k)} (hd : d ∈ I.lieSubalgebra (B := k)) :
    (Comodule.differential (R := k) (H := G) (M := V) d).IsSemisimple := by
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hd
  obtain ⟨e, rfl⟩ := hd
  rw [HopfIdeal.quotientLieHom_apply]
  exact hI.isSemisimple_differential V _ e

end TauCeti
