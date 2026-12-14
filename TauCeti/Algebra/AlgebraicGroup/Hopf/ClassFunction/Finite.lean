/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Descent
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Finite
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding

/-!
# Finiteness of restriction of class functions

Let `G → H` be a morphism of affine groups over a field, with `H` of finite type. Suppose
that over a field extension there is a diagonalizable group `D → G` on which restriction of
class functions is injective, and that the composite `D → H` is a closed immersion. Then
`C(H) → C(G)` is finite. For a maximal torus the injectivity condition is the injective
half of Chevalley restriction.

The proof uses the affine group embedding theorem
`TauCeti.Comodule.exists_coordinateBialgHom_surjective` and the weight-integrality theorem
`TauCeti.GeneralLinear.finite_classFunctionsMap_of_injective`.

## References

* M. Kisin and R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, §5.3.2.
-/

public section

open TensorProduct

namespace BialgHom

open TauCeti TauCeti.HopfAlgebra

variable {k H L : Type*} [Field k]
  [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing L] [_root_.HopfAlgebra k L]

/-- A map of conjugacy quotients is finite if restriction of class functions to a diagonalizable
subgroup is injective and the composite into the ambient group is a closed immersion. -/
theorem finite_classFunctionsMap_of_injective_restrict
    (φ : H →ₐc[k] L) {X : Type*} [CommGroup X] (π : L →ₐc[k] MonoidAlgebra k X)
    (hπφ : Function.Surjective (π.comp φ)) (hπ : Function.Injective (classFunctionsMap π)) :
    (classFunctionsMap φ).Finite := by
  obtain ⟨M, n, b, hb⟩ := Comodule.exists_coordinateBialgHom_surjective (k := k) (H := H)
  let ρ := Comodule.coordinateBialgHom (H := H) b
  apply AlgHom.Finite.of_comp_finite (f := classFunctionsMap ρ)
  rw [← classFunctionsMap_comp]
  exact GeneralLinear.finite_classFunctionsMap_of_injective (φ.comp ρ) π (hπφ.comp hb) hπ

variable {K : Type*} [Field K] [Algebra k K]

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
  exact finite_classFunctionsMap_of_injective_restrict _ π hπφ hπ

end BialgHom
