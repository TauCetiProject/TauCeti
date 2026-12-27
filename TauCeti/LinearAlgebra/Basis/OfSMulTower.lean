/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.OfTriangular

/-!
# Recognizing a basis over a larger ring

Let `R` act on a ring `S`, and let `S` act on `M` compatibly. If `b` is a basis of `S` over `R` and
`v` is a basis of `M` over `S`, then the products `b j • v i` form a basis of `M` over `R`
(`Module.Basis.smulTower'`). This file proves the converse: if these products form a basis of `M`
over `R`, then `v` is a basis of `M` over `S`. It is enough that the products are related to a basis
of `M` over `R` by a unitriangular change of coordinates. Neither ring has to be commutative.

## Main definitions

* `Module.Basis.ofSMulTower'`: the family `v`, as a basis of `M` over `S`.
* `Module.Basis.ofSMulTowerOfTriangular`: the same, if the products `b j • v i` are a unitriangular
  modification of a basis of `M` over `R`.
-/

public section

namespace Module.Basis

variable {R S M ι κ : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R S]
  [Module S M] [Module R M] [IsScalarTower R S M]
  (b : Basis κ R S) (c : Basis (ι × κ) R M) (v : ι → M)

/-- If the products `b j • v i` form a basis of `M` over `R`, then every element of `M` is a unique
finite combination of the `v i` with coefficients in `S`. -/
private theorem bijective_linearCombination (h : ∀ i j, c (i, j) = b j • v i) :
    Function.Bijective (Finsupp.linearCombination S v) := by
  -- Over `R`, the map carries the basis of `ι →₀ S` built from `b` to the basis `c`.
  let d : Basis (ι × κ) R (ι →₀ S) :=
    (Finsupp.basis fun _ ↦ b).reindex (Equiv.sigmaEquivProd ι κ)
  have hd : (Finsupp.linearCombination S v).restrictScalars R =
      (d.equiv c (.refl _)).toLinearMap := d.ext fun ⟨i, j⟩ ↦ by
    rw [LinearEquiv.coe_toLinearMap, equiv_apply, Equiv.refl_apply, h]
    simp [d]
  rw [← LinearMap.coe_restrictScalars R, hd]
  exact LinearEquiv.bijective _

/-- **The converse of `Module.Basis.smulTower'`.** Let `b` be a basis of `S` over `R`. If the
products `b j • v i` form a basis `c` of `M` over `R`, then the family `v` is a basis of `M` over
`S`. -/
noncomputable def ofSMulTower' (h : ∀ i j, c (i, j) = b j • v i) : Basis ι S M :=
  .ofRepr (LinearEquiv.ofBijective _ (bijective_linearCombination b c v h)).symm

@[simp]
theorem ofSMulTower'_apply (h : ∀ i j, c (i, j) = b j • v i) (i : ι) :
    b.ofSMulTower' c v h i = v i := by
  simp [ofSMulTower']

section Triangular

variable {R S M ι κ α : Type*} [Ring R] [Semiring S] [AddCommGroup M] [Module R S] [Module S M]
  [Module R M] [IsScalarTower R S M] [Preorder α] [WellFoundedLT α]
  (b : Basis κ R S) (c : Basis (ι × κ) R M) (v : ι → M) (f : ι × κ → α)

/-- **A triangular form of `Module.Basis.ofSMulTower'`.** Let `b` be a basis of `S` over `R` and `c`
a basis of `M` over `R` indexed by pairs, and let `f` rank the pairs by a well-founded preorder. If
each product `b j • v i` is `c (i, j)` plus a combination of basis vectors of smaller rank, then the
family `v` is a basis of `M` over `S`. -/
noncomputable def ofSMulTowerOfTriangular
    (h : ∀ i j x, ¬ f x < f (i, j) → c.repr (b j • v i) x = Finsupp.single (i, j) 1 x) :
    Basis ι S M :=
  b.ofSMulTower' (c.ofTriangular (u := fun _ ↦ 1) (v := fun x ↦ b x.2 • v x.1) f
    (fun _ ↦ isUnit_one) fun x ↦ by
      rw [mem_span_image_iff_repr_eq_zero]
      intro y hy
      rw [one_smul, map_sub, sub_apply, repr_self, h _ _ _ hy, sub_self]) v
    fun _ _ ↦ ofTriangular_apply ..

@[simp]
theorem ofSMulTowerOfTriangular_apply
    (h : ∀ i j x, ¬ f x < f (i, j) → c.repr (b j • v i) x = Finsupp.single (i, j) 1 x) (i : ι) :
    b.ofSMulTowerOfTriangular c v f h i = v i :=
  ofSMulTower'_apply ..

end Triangular

end Module.Basis
