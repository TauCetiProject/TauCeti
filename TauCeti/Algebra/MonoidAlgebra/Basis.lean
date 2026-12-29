/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The coordinates of the standard basis of a monoid algebra

Mathlib defines the standard basis `MonoidAlgebra.basis X k` of `k[X]` by
`repr := MonoidAlgebra.coeffLinearEquiv _` but records no lemma for the resulting `repr`. This
file is that missing bridge: the coordinates in the standard basis are the coefficients.

It is all that is needed for the generic basis API -- `Module.Basis.coe_sumCoords`,
`Module.Basis.sumCoords_self_apply`, `LinearMap.toMatrix_apply` -- to compute in terms of
`MonoidAlgebra.coeff`.

## Main statements

* `MonoidAlgebra.basis_repr`: the coordinates of `k[X]` in the standard basis are the
  coefficients.
* `Module.Dual.coeff_basis_toDualEquiv_symm_apply`: the coefficients under the
  standard-basis dual equivalence are evaluations on basis vectors.
* `MonoidAlgebra.span_single_one_eq_span_single_one_iff`: distinct basis vectors `single i 1`
  over a nontrivial semiring span distinct lines.
* `LinearMap.map_monoidAlgebra_single`: `T (single g r) = r • T (single g 1)` for a linear map `T`.
* `MonoidAlgebra.basis_constr_single`: the linear extension of `τ` along the standard basis takes
  `single g r` to `r • τ g`.
* `MonoidAlgebra.coeff_apply_of_apply_basis`: the coefficients of the values of a linear map to
  `R[G]` that sends the elements of a basis to monomials with distinct exponents.
-/

public section

/-- The coordinates of `k[X]` in the standard basis are the coefficients. -/
@[to_additive (attr := simp)]
theorem MonoidAlgebra.basis_repr {k : Type*} [Semiring k] {X : Type*} (v : MonoidAlgebra k X) :
    (MonoidAlgebra.basis X k).repr v = v.coeff :=
  rfl

/-- The coefficients of the vector corresponding to a functional under the standard-basis
identification `k[X] ≃ Hom_k(k[X], k)` are the values of the functional on the basis. -/
@[simp]
theorem Module.Dual.coeff_basis_toDualEquiv_symm_apply {k : Type*} [CommSemiring k]
    {X : Type*} [Finite X] [DecidableEq X] (f : Module.Dual k (MonoidAlgebra k X)) (x : X) :
    ((MonoidAlgebra.basis X k).toDualEquiv.symm f).coeff x =
      f (MonoidAlgebra.single x 1) := by
  simpa using (MonoidAlgebra.basis X k).coord_toDualEquiv_symm_apply x f

/-- Over a nontrivial semiring, the basis vectors `single i 1` and `single j 1` of a monoid
algebra span the same line exactly when `i = j`. -/
@[simp]
theorem MonoidAlgebra.span_single_one_eq_span_single_one_iff {R : Type*} [Semiring R]
    [Nontrivial R] {ι : Type*} {i j : ι} :
    R ∙ MonoidAlgebra.single i (1 : R) = R ∙ MonoidAlgebra.single j (1 : R) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi := h.le (Submodule.mem_span_singleton_self (MonoidAlgebra.single i (1 : R)))
  simpa using (MonoidAlgebra.single_mem_span_single (s := {j})).mp (by simpa using hi)

/-- A linear map on a monoid algebra takes `single g r` to `r` times its value on `single g 1`. -/
theorem LinearMap.map_monoidAlgebra_single {R M N : Type*} [Semiring R] [AddCommMonoid N]
    [Module R N] (T : MonoidAlgebra R M →ₗ[R] N) (g : M) (r : R) :
    T (MonoidAlgebra.single g r) = r • T (MonoidAlgebra.single g 1) := by
  rw [← T.map_smul, MonoidAlgebra.smul_single', mul_one]

/-- If a linear map `f` to a monoid algebra sends the element `b i` of a basis to the monomial
`single (e i) (c i)`, for an injective map `e`, then the coefficient of `f u` at `e i` is the
coordinate of `u` at `i`, times `c i`. -/
@[to_additive (dont_translate := R)]
theorem MonoidAlgebra.coeff_apply_of_apply_basis {R M ι G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) (f : M →ₗ[R] MonoidAlgebra R G) {e : ι → G}
    (he : Function.Injective e) (c : ι → R) (hf : ∀ i, f (b i) = single (e i) (c i)) (u : M)
    (i : ι) : (f u).coeff (e i) = b.repr u i * c i := by
  classical
  conv_lhs => rw [← b.linearCombination_repr u]
  simp +contextual [Finsupp.linearCombination_apply, Finsupp.sum, hf, Finsupp.single_apply,
    he.eq_iff]

section Constr

namespace MonoidAlgebra

variable {R M N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
  {S : Type*} [Semiring S] [Module S N] [SMulCommClass R S N]

/-- The linear extension of a function `τ : M → N` to `R[M]` along the standard basis takes
`single g r` to `r • τ g`. -/
@[simp]
theorem basis_constr_single (τ : M → N) (g : M) (r : R) :
    (basis M R).constr S τ (single g r) = r • τ g := by
  rw [LinearMap.map_monoidAlgebra_single, ← basis_apply R g, Module.Basis.constr_basis]

end MonoidAlgebra

end Constr
