/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Multiplication
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Multiplication of subcomodules

Let `A` be a comodule algebra over a flat bialgebra `H`. Multiplication is a morphism of comodules
`A ⊗ A ⟶ A`. Consequently, if `N` and `P` are subcomodules of `A` and a third subcomodule `Q`
contains all products `n * p`, multiplication corestricts to a comodule morphism `N ⊗ P ⟶ Q`. The
case `A = H` is that of the subcomodules of the regular comodule.

When `H` is projective over the base semiring and `N` and `P` are finite submodules, the products
of their elements lie in some finite regular subcomodule. This packages the multiplication
map needed to compare tensor-compatible natural transformations on finite regular
subcomodules: in Tannakian reconstruction, `TauCeti.Tannaka.localFunctional_mul` applies the
tensor naturality of a tensor automorphism to these multiplication morphisms to show that its
local functionals preserve products.

## Main declarations

* `TauCeti.Subcomodule.mulHom`: multiplication corestricted to a containing subcomodule.
* `TauCeti.Subcomodule.exists_finite_mul_le_of_exists_mem`: pairwise products lie in a
  finite regular subcomodule whenever every element does.
* `TauCeti.Subcomodule.exists_finite_mul_le`: two finite submodules have all
  their pairwise products in a third finite regular subcomodule.

## References

For the regular comodule, compatibility of the multiplication with the coactions is one of the
bialgebra axioms; see Sweedler, *Hopf Algebras*, Chapter 2. The finite containment argument uses
the finite-subcomodule theorem from the same chapter.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

namespace Subcomodule

variable {R : Type u} {H : Type v} {A : Type w}
variable [CommSemiring R]

attribute [local instance] Comodule.tensor

section MulMap

variable [AddCommMonoid H] [Module R H] [Coalgebra R H] [Semiring A] [Algebra R A] [Comodule R H A]

/-- If a subcomodule `Q` of an algebra contains every pairwise product from `N` and `P`, it contains
every value of `Submodule.mulMap N.toSubmodule P.toSubmodule`. -/
theorem mulMap_mem (N P Q : Subcomodule R H A)
    (h : ∀ (n : N) (p : P), (n : A) * (p : A) ∈ Q) (x : N ⊗[R] P) :
    Submodule.mulMap N.toSubmodule P.toSubmodule x ∈ Q := by
  have hmul : N.toSubmodule * P.toSubmodule ≤ Q.toSubmodule :=
    Submodule.mul_le.2 fun n hn p hp ↦ h ⟨n, hn⟩ ⟨p, hp⟩
  rw [← Submodule.mulMap_range] at hmul
  exact hmul (LinearMap.mem_range_self _ x)

end MulMap

section MulHom

variable [Semiring H] [Bialgebra R H] [Module.Flat R H] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R H A]

/-- Multiplication from `N ⊗ P`, corestricted to a subcomodule `Q` containing every
product `n * p`. -/
noncomputable def mulHom (N P Q : Subcomodule R H A)
    (h : ∀ (n : N) (p : P), (n : A) * (p : A) ∈ Q) :
    Comodule.Hom R H (N ⊗[R] P) Q :=
  let ambient : Comodule.Hom R H (N ⊗[R] P) A :=
    Comodule.Hom.comp (ComoduleAlgebra.mulHom R H A)
      (Comodule.Hom.tensorMap (Subcomodule.subtype N) (Subcomodule.subtype P))
  have hambient : ambient.toLinearMap = Submodule.mulMap N.toSubmodule P.toSubmodule := by
    rw [Submodule.mulMap_eq_mul'_comp_mapIncl]
    simp only [ambient, Comodule.Hom.comp_toLinearMap, ComoduleAlgebra.mulHom_toLinearMap,
      Comodule.Hom.tensorMap_toLinearMap, Subcomodule.subtype_toLinearMap]
    -- `TensorProduct.mapIncl` is by definition the tensor product of the two inclusions.
    rfl
  have hmem : ∀ x, ambient x ∈ Q := by
    intro x
    rw [← Comodule.Hom.coe_toLinearMap ambient, hambient]
    exact mulMap_mem N P Q h x
  Comodule.Hom.codRestrict ambient Q hmem

private theorem mulHom_tmul_def (N P Q : Subcomodule R H A)
    (h : ∀ (n : N) (p : P), (n : A) * (p : A) ∈ Q) (n : N) (p : P) :
    ((mulHom N P Q h) (n ⊗ₜ[R] p) : A) = (n : A) * (p : A) := by
  simp only [mulHom, Comodule.Hom.codRestrict_apply, Comodule.Hom.comp_apply,
    Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply, ComoduleAlgebra.mulHom_tmul]

/-- Corestricted multiplication sends a pure tensor to the product of its factors. -/
@[simp]
theorem mulHom_tmul (N P Q : Subcomodule R H A)
    (h : ∀ (n : N) (p : P), (n : A) * (p : A) ∈ Q) (n : N) (p : P) :
    ((mulHom N P Q h) (n ⊗ₜ[R] p) : A) = (n : A) * (p : A) := by
  exact mulHom_tmul_def N P Q h n p

/-- The underlying linear map of corestricted multiplication is Mathlib's
`Submodule.mulMap`, with codomain restricted to `Q`. -/
@[simp]
theorem mulHom_toLinearMap (N P Q : Subcomodule R H A)
    (h : ∀ (n : N) (p : P), (n : A) * (p : A) ∈ Q) :
    (mulHom N P Q h).toLinearMap =
      (Submodule.mulMap N.toSubmodule P.toSubmodule).codRestrict Q.toSubmodule
        (mulMap_mem N P Q h) := by
  apply TensorProduct.ext'
  intro n p
  exact Subtype.ext (mulHom_tmul N P Q h n p)

end MulHom

section FiniteContainment

variable [Semiring H] [Algebra R H] [Coalgebra R H]

/-- If every element of `H` belongs to a finite regular subcomodule, then pairwise products
from two finite submodules lie in a finite regular subcomodule. -/
theorem exists_finite_mul_le_of_exists_mem
    (hH : ∀ h : H, ∃ Q : Subcomodule R H H, Module.Finite R Q.toSubmodule ∧ h ∈ Q)
    (N P : Submodule R H)
    [Module.Finite R N] [Module.Finite R P] :
    ∃ Q : Subcomodule R H H, Module.Finite R Q.toSubmodule ∧
      ∀ (n : N) (p : P), (n : H) * (p : H) ∈ Q := by
  let f := Submodule.mulMap N P
  obtain ⟨Q, hQfinite, hQ⟩ :=
    exists_finite_subcomodule_of_fg_of_exists_mem hH
      f.range (Submodule.fg_range f)
  refine ⟨Q, hQfinite, fun n p ↦ hQ ?_⟩
  exact ⟨n ⊗ₜ[R] p, rfl⟩

/-- If `H` is projective over `R`, pairwise products from two finite submodules lie in a finite
regular subcomodule. -/
theorem exists_finite_mul_le [Module.Projective R H] (N P : Submodule R H)
    [Module.Finite R N] [Module.Finite R P] :
    ∃ Q : Subcomodule R H H, Module.Finite R Q.toSubmodule ∧
      ∀ (n : N) (p : P), (n : H) * (p : H) ∈ Q :=
  exists_finite_mul_le_of_exists_mem
    (exists_finite_subcomodule_mem (R := R) (C := H) (M := H)) N P

end FiniteContainment

end Subcomodule

end TauCeti
