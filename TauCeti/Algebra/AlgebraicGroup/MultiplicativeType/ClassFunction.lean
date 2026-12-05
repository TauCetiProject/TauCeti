/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Descent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Finite
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding

/-!
# Finite restriction of class functions to groups of multiplicative type

Let `G → H` be a morphism of affine groups over a field, with `H` of finite type. Suppose
that over a field extension there is a diagonalizable group `D → G` on which restriction of
class functions is injective, and that the composite `D → H` is a closed immersion. Then
`C(H) → C(G)` is finite. For a maximal torus the injectivity condition is the injective
half of Chevalley restriction.

In particular, every closed immersion of a group of multiplicative type into a finite-type
affine group induces a finite map of conjugacy quotients. This applies to nonsplit tori in
arbitrary characteristic. Over an algebraic closure the subgroup itself is diagonalizable.

The proof uses the affine group embedding theorem
`TauCeti.Comodule.exists_coordinateBialgHom_surjective` and the weight-integrality theorem
`TauCeti.GeneralLinear.finite_classFunctionsMap_of_injective`.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, §5.3.2.
-/

public section

open CategoryTheory TensorProduct

namespace BialgHom

open TauCeti TauCeti.HopfAlgebra

universe u

variable {k : Type*} {K H L : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing L] [_root_.HopfAlgebra k L]

/-- Finiteness on conjugacy quotients can be detected on a diagonalizable subgroup after
extending the ground field: the composite into the ambient group must be a closed immersion
and restriction of class functions to the subgroup must be injective. -/
theorem finite_classFunctionsMap_of_injective_restrict_baseChange
    (φ : H →ₐc[k] L) {X : Type*} [CommGroup X]
    (π : K ⊗[k] L →ₐc[K] MonoidAlgebra K X)
    (hπφ : Function.Surjective
      (π.comp (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K) φ)))
    (hπ : Function.Injective (classFunctionsMap π)) : (classFunctionsMap φ).Finite := by
  apply (finite_classFunctionsMap_baseChange_iff (S := K) φ).mp
  let φK := _root_.Bialgebra.TensorProduct.map (BialgHom.id K K) φ
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := K) (H := K ⊗[k] H)
  -- Factor through a closed linear embedding of the ambient group over the extension.
  let ρ := Comodule.coordinateBialgHom (H := K ⊗[k] H) b
  apply AlgHom.Finite.of_comp_finite (f := classFunctionsMap ρ)
  rw [← classFunctionsMap_comp]
  exact GeneralLinear.finite_classFunctionsMap_of_injective (φK.comp ρ) π (hπφ.comp hb) hπ

/-- A closed immersion of a group of multiplicative type into a finite-type affine group over
a field induces a finite map of conjugacy quotients. -/
theorem finite_classFunctionsMap_of_multiplicativeType {k : Type u} [Field k]
    {H : Type u} [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k}
    (φ : H →ₐc[k] T) (hφ : Function.Surjective φ) (hT : multiplicativeTypeCommHopfAlgProperty k T) :
    (classFunctionsMap φ).Finite := by
  let K := AlgebraicClosure k
  obtain ⟨X, ⟨i⟩⟩ := (multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing k T).mp hT
  let π := FiniteTypeCommHopfAlgCat.toBialgHom i.inv
  have hi : Function.Bijective π := ConcreteCategory.bijective_of_isIso i.inv
  apply finite_classFunctionsMap_of_injective_restrict_baseChange φ (K := K) π
  · exact hi.surjective.comp (TauCeti.CommHopfAlgCat.baseChangeMap_surjective (K := K)
      (_root_.CommHopfAlgCat.ofHom φ) hφ)
  · intro f g h
    exact Subtype.ext <| hi.injective <| by simpa using congrArg Subtype.val h

end BialgHom
