/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The quotient of a module by the span of part of a basis

Let `b` be a basis of an `R`-module `M`, indexed by `ι`, and let `s` be a set of indices. The
classes of the `b i` with `i ∉ s` form a basis of the quotient of `M` by the span of the `b i` with
`i ∈ s`, and the coordinates of the class of `x` are those of `x` at the indices outside `s`.

This is the quotient by the kernel of the map that keeps the coordinates outside `s`
(`Module.Basis.ker_lsubtypeDomain_comp_repr`).

Let `A` be a semiring that acts on `M` through `R`, and let `L` be the `A`-span of `b`. The image of
`L` in the quotient is the `A`-span of the quotient basis. The `A`-span of the `b i` with `i ∈ s` is
the intersection of `L` with their `R`-span, by `LinearIndependent.span_range_inf_span_image`, and a
direct summand of `L`, by `LinearIndependent.isCompl_submoduleOf_span_image`.

These are the statements on lattices behind the quotient of a based module of a quantum group by a
based submodule: there `R = ℚ(v)`, `A` is `ℤ[v, v⁻¹]`, and `L` is the integral form of the module.

Special cases are `AddMonoidAlgebra.quotientSpanOf'ImageBasis`, for the monomials of an additive
monoid algebra, `TauCeti.pathQuotientBasis`, for the paths of a path algebra,
`TauCeti.TruncatedMagnusAlgebra.basisWords`, for the words of a free algebra,
`TauCeti.PointedMonoidAlgebra.basis`, for the elements of a monoid with zero,
`TauCeti.MvPolynomial.truncatedBasis`, for the monomials of a truncated polynomial algebra, and
`Module.Basis.weightedPBWQuotientBasis`, for the ordered monomials of an enveloping algebra.

## Main definitions

* `Module.Basis.quotientSpanImage`: the basis of `M ⧸ span R (b '' s)` indexed by `sᶜ`.

## Main results

* `Module.Basis.quotientSpanImage_apply`, `Module.Basis.quotientSpanImage_repr_mk`: the vectors and
  the coordinates of the quotient basis.
* `Module.Basis.map_mkQ_span_range`: the image of `L` in the quotient.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §27.1.4.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (b : Basis ι R M) (s : Set ι)

/-- The coordinates at the indices outside `s`, as a linear equivalence from the quotient by the
span of the `b i` with `i ∈ s`. -/
private noncomputable def quotientSpanImageRepr :
    (M ⧸ span R (b '' s)) ≃ₗ[R] ((sᶜ : Set ι) →₀ R) :=
  (Submodule.quotEquivOfEq _ _ <| by rw [ker_lsubtypeDomain_comp_repr, compl_compl]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (b.lsubtypeDomain_comp_repr_surjective sᶜ)

/-- The classes of the `b i` with `i ∉ s`, as a basis of the quotient of `M` by the span of the
`b i` with `i ∈ s`. -/
noncomputable def quotientSpanImage : Basis (sᶜ : Set ι) R (M ⧸ span R (b '' s)) :=
  .ofRepr (b.quotientSpanImageRepr s)

/-- The coordinates of the class of `x` are the coordinates of `x` at the indices outside `s`. -/
@[simp]
theorem quotientSpanImage_repr_mk (x : M) (i : (sᶜ : Set ι)) :
    (b.quotientSpanImage s).repr (Submodule.Quotient.mk x) i = b.repr x i := by
  rw [quotientSpanImage, quotientSpanImageRepr, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  refine (DFunLike.congr_fun (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x) i).trans ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsubtypeDomain_apply,
    Finsupp.subtypeDomain_apply]

/-- The basis vector at an index `i ∉ s` is the class of `b i`. -/
@[simp]
theorem quotientSpanImage_apply (i : (sᶜ : Set ι)) :
    b.quotientSpanImage s i = Submodule.Quotient.mk (b i) := by
  refine (b.quotientSpanImage s).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [repr_self, quotientSpanImage_repr_mk, repr_self]
  exact (Finsupp.single_apply_left Subtype.val_injective i j (1 : R)).symm

/-! ### Lattices -/

variable {A : Type*} [Semiring A] [SMul A R] [Module A M] [IsScalarTower A R M]

/-- The image of the `A`-span of `b` in the quotient by the `R`-span of the `b i` with `i ∈ s` is
the `A`-span of the quotient basis. -/
theorem map_mkQ_span_range :
    (span A (Set.range b)).map ((span R (b '' s)).mkQ.restrictScalars A) =
      span A (Set.range (b.quotientSpanImage s)) := by
  have h (i) (hi : i ∉ Set.range (Subtype.val : (sᶜ : Set ι) → ι)) :
      ((span R (b '' s)).mkQ.restrictScalars A ∘ b) i = 0 := by
    rw [Subtype.range_coe, Set.notMem_compl_iff] at hi
    simpa using subset_span (Set.mem_image_of_mem b hi)
  rw [map_span, ← Set.range_comp, span_range_eq_span_range_comp_of_eq_zero _ h]
  congr 2
  ext i
  simp

end Module.Basis
