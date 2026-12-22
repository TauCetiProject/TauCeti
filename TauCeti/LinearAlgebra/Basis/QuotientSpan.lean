/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# The quotient of a module by the span of part of a basis

Let `b` be a basis of an `R`-module `M`, indexed by `ι`, and let `s` be a set of indices. The
classes of the `b i` with `i ∉ s` form a basis of the quotient of `M` by the span of the `b i` with
`i ∈ s`, and the coordinates of the class of `x` are those of `x` at the indices outside `s`.

Suppose that `R` is an algebra over a commutative semiring `A`, and let `L` be the `A`-span of `b`.
Then the `A`-span of the `b i` with `i ∈ s` is the intersection of `L` with their `R`-span. It is a
direct summand of `L`, with the `A`-span of the other `b i` as a complement, and the image of `L` in
the quotient is the `A`-span of the quotient basis.

These are the statements on lattices behind the quotient of a based module of a quantum group by a
based submodule: there `R = ℚ(v)`, `A` is `ℤ[v, v⁻¹]`, and `L` is the integral form of the module.

## Main definitions

* `Module.Basis.quotientSpanImage`: the basis of `M ⧸ span R (b '' s)` indexed by `sᶜ`.

## Main results

* `Module.Basis.quotientSpanImage_apply`, `Module.Basis.quotientSpanImage_repr_mk`: its vectors and
  its coordinates.
* `Module.Basis.span_range_inf_span_image`: the `A`-span of part of a basis is the intersection of
  `L` with the `R`-span.
* `Module.Basis.map_mkQ_span_range`: the image of `L` in the quotient.
* `Module.Basis.isCompl_submoduleOf_span_image`: the two complementary summands of `L`.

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
    (b.quotientSpanImage s).repr (Submodule.Quotient.mk x) i = b.repr x i :=
  (rfl)

@[simp]
theorem quotientSpanImage_apply (i : (sᶜ : Set ι)) :
    b.quotientSpanImage s i = Submodule.Quotient.mk (b i) := by
  classical
  refine (b.quotientSpanImage s).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [repr_self, quotientSpanImage_repr_mk, repr_self, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Subtype.ext_iff]

/-! ### Lattices -/

/-- The spans of the `b i` with `i ∈ s` and with `i ∉ s` together are the span of `b`, over every
semiring that acts on the module. -/
theorem span_image_sup_span_image_compl {A : Type*} [Semiring A] [Module A M] :
    span A (b '' s) ⊔ span A (b '' sᶜ) = span A (Set.range b) := by
  rw [← span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]

variable {A : Type*} [CommSemiring A] [Algebra A R] [Module A M] [IsScalarTower A R M]

/-- The `A`-spans of the `b i` with `i ∈ s` and with `i ∉ s` meet in `0`. -/
theorem disjoint_span_image_compl : Disjoint (span A (b '' s)) (span A (b '' sᶜ)) := by
  refine disjoint_def.2 fun x hx hx' ↦ ?_
  exact disjoint_def.1 (b.linearIndependent.disjoint_span_image disjoint_compl_right) x
    (span_le_restrictScalars A R _ hx) (span_le_restrictScalars A R _ hx')

/-- **The span of part of a basis is a direct summand of the lattice.** Inside the `A`-span of `b`,
the `A`-spans of the `b i` with `i ∈ s` and with `i ∉ s` are complementary submodules. -/
theorem isCompl_submoduleOf_span_image :
    IsCompl ((span A (b '' s)).submoduleOf (span A (Set.range b)))
      ((span A (b '' sᶜ)).submoduleOf (span A (Set.range b))) := by
  refine ⟨disjoint_def.2 fun x hx hx' ↦
    Subtype.ext (disjoint_def.1 (b.disjoint_span_image_compl s) x hx hx'), ?_⟩
  rw [codisjoint_iff, ← submoduleOf_sup_of_le (span_mono (Set.image_subset_range b s))
    (span_mono (Set.image_subset_range b sᶜ)), span_image_sup_span_image_compl, submoduleOf_self]

/-- The `A`-span of part of a basis `b` is the intersection of the `A`-span of `b` with the `R`-span
of that part. -/
theorem span_range_inf_span_image :
    span A (Set.range b) ⊓ (span R (b '' s)).restrictScalars A = span A (b '' s) := by
  refine le_antisymm (fun x ⟨hx, hxs⟩ ↦ ?_)
    (le_inf (span_mono (Set.image_subset_range b s)) (span_le_restrictScalars A R _))
  have hxA := (b.mem_span_range_iff_forall_repr_mem x).1 hx
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  refine sum_mem fun i hi ↦ ?_
  obtain ⟨a, ha⟩ := hxA i
  beta_reduce
  rw [← ha, algebraMap_smul]
  exact smul_mem _ _ (subset_span ⟨i, b.mem_span_image.1 hxs hi, rfl⟩)

/-- The image of the `A`-span of `b` in the quotient by the `R`-span of the `b i` with `i ∈ s` is
the `A`-span of the quotient basis. -/
theorem map_mkQ_span_range :
    (span A (Set.range b)).map ((span R (b '' s)).mkQ.restrictScalars A) =
      span A (Set.range (b.quotientSpanImage s)) := by
  rw [← b.span_image_sup_span_image_compl s, Submodule.map_sup, map_span, map_span]
  have h : ((span R (b '' s)).mkQ.restrictScalars A) '' (b '' sᶜ) =
      Set.range (b.quotientSpanImage s) := by
    ext y
    simp [Set.mem_image]
  rw [h, sup_eq_right, span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : (span R (b '' s)).mkQ x = 0 := by simpa using subset_span hx
  simp [hx0]

end Module.Basis
