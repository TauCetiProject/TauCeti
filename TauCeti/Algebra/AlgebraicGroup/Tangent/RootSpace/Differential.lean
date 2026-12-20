/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# Adjoint weight vectors shift the weights of a representation

Let `G = Spec H` be an affine group scheme whose augmentation cotangent space is finite
projective, `π : H →ₐc[R] R[M]` the coordinate morphism of a homomorphism `D(M) → G` from a
diagonalizable group, and `V` a representation of `G`. A vector `x` of the adjoint weight space
`𝔤_α` acts through the differentiated representation by a map sending the weight space `V_μ`
into `V_{μα}` (characters written multiplicatively). This is the weight shift by which root
vectors raise and lower weights in highest weight theory.

It follows from the equivariance of the differentiated action, a morphism of comodules
`𝔤 ⊗ V → V` (`TauCeti.Comodule.differentialHom`), because weights multiply on tensor products and
morphisms of comodules preserve weight spaces. The base ring `R` is any commutative ring, `M` any
commutative group, and `V` any comodule, of any rank.

## Main results

* `Derivation.differential_mem_weightSpace_mul`: a vector of `𝔤_α` sends a vector of weight `μ`
  to one of weight `μ * α`.
* `Derivation.map_differential_weightSpace_le`: the same statement for the weight submodules.
* `Derivation.differential_mem_weightSpace_of_mem_adjointWeightSpace_one`: a vector of the
  trivial adjoint weight space preserves every weight space.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §20.1.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
-/

public section

namespace Derivation

open TauCeti

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {M : Type*} [CommGroup M]
variable {V : Type*} [AddCommGroup V] [Module R V] [Comodule R H V]

/-- **Adjoint weight vectors shift weights.** A vector `x` of the adjoint weight space `𝔤_α`
acts through the differentiated representation by sending a vector of weight `μ` to a vector of
weight `μ * α`. -/
theorem differential_mem_weightSpace_mul {π : H →ₐc[R] MonoidAlgebra R M} {α μ : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α)
    {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom μ) :
    Comodule.differential (R := R) (H := H) (M := V)
        (cotangentLinearEquiv (R := R) (A := H) (B := R) x) v ∈
      DiagonalizableGroup.weightSpace V π.toCoalgHom (μ * α) := by
  let := adjointComodule (R := R) (H := H)
  let := Comodule.tensor (R := R) (C := H) (M := Module.Dual R (Bialgebra.CotangentSpace R H))
    (N := V)
  rw [adjointWeightSpace_eq_weightSpace] at hx
  rw [mul_comm, ← Comodule.differentialHom_tmul]
  exact DiagonalizableGroup.map_mem_weightSpace π.toCoalgHom Comodule.differentialHom
    (DiagonalizableGroup.tmul_mem_weightSpace_tensor π hx hv)

/-- A vector `x` of the adjoint weight space `𝔤_α` maps the weight submodule `V_μ` into
`V_{μα}` under the differentiated representation. -/
theorem map_differential_weightSpace_le {π : H →ₐc[R] MonoidAlgebra R M} {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α)
    (μ : M) :
    (DiagonalizableGroup.weightSpace V π.toCoalgHom μ).map
        (Comodule.differential (R := R) (H := H) (M := V)
          (cotangentLinearEquiv (R := R) (A := H) (B := R) x)) ≤
      DiagonalizableGroup.weightSpace V π.toCoalgHom (μ * α) := by
  rintro _ ⟨v, hv, rfl⟩
  exact differential_mem_weightSpace_mul hx hv

/-- A vector of the trivial adjoint weight space `𝔤_1`, on which the diagonalizable group acts
trivially, preserves every weight space under the differentiated representation. -/
theorem differential_mem_weightSpace_of_mem_adjointWeightSpace_one
    {π : H →ₐc[R] MonoidAlgebra R M} {μ : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π 1)
    {v : V} (hv : v ∈ DiagonalizableGroup.weightSpace V π.toCoalgHom μ) :
    Comodule.differential (R := R) (H := H) (M := V)
        (cotangentLinearEquiv (R := R) (A := H) (B := R) x) v ∈
      DiagonalizableGroup.weightSpace V π.toCoalgHom μ := by
  simpa only [mul_one] using differential_mem_weightSpace_mul hx hv

end Derivation
