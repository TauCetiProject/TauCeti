/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Finite
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic

/-!
# Finite restriction of class functions to groups of multiplicative type

Over a field, a closed immersion of a group of multiplicative type into a finite-type affine
group induces a finite map of conjugacy quotients. This applies to nonsplit tori in arbitrary
characteristic. Over an algebraic closure the subgroup itself is diagonalizable.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, §5.3.2.
-/

public section

open CategoryTheory

namespace BialgHom

open TauCeti TauCeti.HopfAlgebra

universe u

/-- A closed immersion of a group of multiplicative type into a finite-type affine group over
a field induces a finite map of conjugacy quotients. -/
theorem finite_classFunctionsMap_of_multiplicativeType {k : Type u} [Field k]
    {H : Type*} [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k}
    (φ : H →ₐc[k] T) (hφ : Function.Surjective φ) (hT : multiplicativeTypeCommHopfAlgProperty k T) :
    (classFunctionsMap φ).Finite := by
  let K := AlgebraicClosure k
  obtain ⟨X, ⟨i⟩⟩ := (multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing k T).mp hT
  let π := FiniteTypeCommHopfAlgCat.toBialgHom i.inv
  have hi : Function.Bijective π := ConcreteCategory.bijective_of_isIso i.inv
  apply finite_classFunctionsMap_of_injective_restrict_baseChange φ (K := K) π
  · exact hi.surjective.comp (Algebra.TensorProduct.map_surjective (AlgHom.id K K) φ.toAlgHom
      Function.surjective_id hφ)
  · intro f g h
    exact Subtype.ext <| hi.injective <| by simpa using congrArg Subtype.val h

end BialgHom
