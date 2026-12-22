/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Span.ComplementaryImage

/-!
# The quotient of a module by the span of part of a basis

Let `b` be a basis of an `R`-module `M`, indexed by `ι`, and let `s` be a set of indices. The
classes of the `b i` with `i ∉ s` form a basis of the quotient of `M` by the span of the `b i` with
`i ∈ s`, and the coordinates of the class of `x` are those of `x` at the indices outside `s`.

Suppose that `R` is an algebra over a commutative semiring `A`, and let `L` be the `A`-span of `b`.
Then the `A`-span of the `b i` with `i ∈ s` is the intersection of `L` with their `R`-span, and the
image of `L` in the quotient is the `A`-span of the quotient basis. The `A`-span of the `b i` with
`i ∈ s` is a direct summand of `L` by `LinearIndependent.isCompl_submoduleOf_span_image`.

These are the statements on lattices behind the quotient of a based module of a quantum group by a
based submodule: there `R = ℚ(v)`, `A` is `ℤ[v, v⁻¹]`, and `L` is the integral form of the module.

## Main definitions

* `Module.Basis.quotientSpanImage`: the basis of `M ⧸ span R (b '' s)` indexed by `sᶜ`.

## Main results

* `Module.Basis.quotientSpanImage_apply`, `Module.Basis.quotientSpanImage_repr_mk`: its vectors and
  its coordinates.
* `Module.Basis.mem_span_image_iff_forall_repr_mem`: the `A`-span of part of a basis in coordinates.
* `Module.Basis.span_range_inf_span_image`: the `A`-span of part of a basis is the intersection of
  `L` with the `R`-span.
* `Module.Basis.map_mkQ_span_range`: the image of `L` in the quotient.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §27.1.4.
-/

public section

open Submodule

namespace Module.Basis

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (b : Basis ι R M) (s : Set ι)

/-- The coordinates at the indices outside `s`, as a linear map on the quotient by the span of the
`b i` with `i ∈ s`. -/
private noncomputable def quotientSpanImageRepr :
    (M ⧸ span R (b '' s)) ≃ₗ[R] ((sᶜ : Set ι) →₀ R) :=
  (Submodule.quotEquivOfEq _ _ <| by
    ext x
    rw [b.mem_span_image, LinearMap.mem_ker, DFunLike.ext_iff, Subtype.forall]
    simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff]
    exact forall_congr' fun i ↦ not_imp_comm) ≪≫ₗ
  ((Finsupp.lsubtypeDomain sᶜ).comp (b.repr : M →ₗ[R] ι →₀ R)).quotKerEquivOfSurjective
    fun y ↦ ⟨b.repr.symm (y.embDomain (.subtype _)), by
      ext i
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.repr.apply_symm_apply,
        Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply]
      exact y.embDomain_apply_self (.subtype _) i⟩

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

@[simp]
theorem quotientSpanImage_apply (i : (sᶜ : Set ι)) :
    b.quotientSpanImage s i = Submodule.Quotient.mk (b i) := by
  classical
  refine (b.quotientSpanImage s).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [repr_self, quotientSpanImage_repr_mk, repr_self, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]

end Module.Basis

/-! ### Lattices -/

namespace Module.Basis

section Semiring

variable {A R M ι : Type*} [CommSemiring A] [Semiring R] [Algebra A R] [AddCommMonoid M]
  [Module R M] [Module A M] [IsScalarTower A R M] (b : Basis ι R M) (s : Set ι)

/-- A vector is in the `A`-span of the `b i` with `i ∈ s` if and only if its coordinates are in the
image of `A` and those outside `s` are `0`. -/
theorem mem_span_image_iff_forall_repr_mem {x : M} :
    x ∈ span A (b '' s) ↔
      ∀ i, b.repr x i ∈ Set.range (algebraMap A R) ∧ (i ∉ s → b.repr x i = 0) := by
  have hsupp {t : Set ι} {y : M} (hy : y ∈ span A (b '' t)) : ∀ i ∉ t, b.repr y i = 0 :=
    Finsupp.support_subset_iff.1 (b.mem_span_image.1 (span_le_restrictScalars A R _ hy))
  rw [forall_and, ← b.mem_span_range_iff_forall_repr_mem, ← span_image_sup_span_image_compl b s]
  refine ⟨fun hx ↦ ⟨mem_sup_left hx, hsupp hx⟩, fun ⟨hx, h0⟩ ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
  have hz0 : z = 0 := b.repr.map_eq_zero_iff.1 <| Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ s
    · simpa using hsupp hz i (not_not.2 hi)
    · simpa [hsupp hy i hi] using h0 i hi
  rwa [hz0, add_zero]

/-- The `A`-span of part of a basis `b` is the intersection of the `A`-span of `b` with the `R`-span
of that part. -/
theorem span_range_inf_span_image :
    span A (Set.range b) ⊓ (span R (b '' s)).restrictScalars A = span A (b '' s) := by
  ext x
  rw [mem_inf, restrictScalars_mem, b.mem_span_range_iff_forall_repr_mem, b.mem_span_image,
    Finsupp.support_subset_iff, mem_span_image_iff_forall_repr_mem, forall_and]

end Semiring

variable {A R M ι : Type*} [CommSemiring A] [Ring R] [Algebra A R] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower A R M] (b : Basis ι R M) (s : Set ι)

/-- The image of the `A`-span of `b` in the quotient by the `R`-span of the `b i` with `i ∈ s` is
the `A`-span of the quotient basis. -/
theorem map_mkQ_span_range :
    (span A (Set.range b)).map ((span R (b '' s)).mkQ.restrictScalars A) =
      span A (Set.range (b.quotientSpanImage s)) := by
  rw [← span_image_sup_span_image_compl b s, Submodule.map_sup, map_span, map_span]
  have h : ((span R (b '' s)).mkQ.restrictScalars A) '' (b '' sᶜ) =
      Set.range (b.quotientSpanImage s) := by
    ext y
    simp [Set.mem_image]
  rw [h, sup_eq_right, span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : (span R (b '' s)).mkQ x = 0 := by simpa using subset_span hx
  simp [hx0]

end Module.Basis
