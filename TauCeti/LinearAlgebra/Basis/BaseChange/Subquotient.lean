/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.Basis.Subquotient

/-!
# Base change of the spans of parts of a basis and of their subquotients

Let `b` be a basis of a module `M` over a commutative ring `A`, indexed by `ι`, and let `R` be an
`A`-algebra. Then the `1 ⊗ b i` form the basis `b.baseChange R` of `R ⊗[A] M`. For a set `s` of
indices let `M_s` be the span of the `b i` with `i ∈ s`, and `(R ⊗[A] M)_s` that of the `1 ⊗ b i`
with `i ∈ s`.

This file shows that `(R ⊗[A] M)_s` is the `R`-span of `M_s`, and that `R ⊗[A] (M_t / M_s)` is
`(R ⊗[A] M)_t / (R ⊗[A] M)_s` for all sets `s` and `t` of indices, compatibly with the bases
`Module.Basis.subquotientSpanImage` and with the maps induced by linear maps. The algebra `R` need
not be flat over `A`, and `M_s` need not be contained in `M_t`. For submodules that are not spanned
by parts of one basis see `Submodule.baseChangeSubquotientEquiv`, which needs both an injectivity
hypothesis and that one of the submodules contains the other.

## Main definitions

* `Module.Basis.baseChangeSubquotientSpanImageEquiv`: the equivalence of `R ⊗[A] (M_t / M_s)` with
  `(R ⊗[A] M)_t / (R ⊗[A] M)_s`.

## Main results

* `Module.Basis.baseChange_span_image`: the `R`-span of `M_s` is `(R ⊗[A] M)_s`.
* `Module.Basis.span_baseChange_image_le_comap`: if a linear map sends `M_s` into `N_t`, then its
  base change sends `(R ⊗[A] M)_s` into `(R ⊗[A] N)_t`.
* `Module.Basis.map_baseChange_subquotientSpanImage`: the equivalence sends basis to basis.
* `Module.Basis.map_baseChangeSubquotientSpanImageEquiv`: the equivalence is compatible with the
  maps induced on subquotients.
-/

public section

open Submodule TensorProduct

namespace Module.Basis

section Span

variable {A M N ι κ : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M] [AddCommMonoid N]
  [Module A N] (b : Basis ι A M) (R : Type*) [Semiring R] [Algebra A R]

/-- The `R`-span of the span of the `b i` with `i ∈ s` is the span of the `1 ⊗ b i` with
`i ∈ s`. -/
theorem baseChange_span_image (s : Set ι) :
    (span A (b '' s)).baseChange R = span R (b.baseChange R '' s) := by
  rw [Submodule.baseChange_span, Set.image_image]
  simp only [baseChange_apply, TensorProduct.mk_apply]

/-- If `x` is a combination of the `b i` with `i ∈ s`, then `r ⊗ x` is a combination of the
`1 ⊗ b i` with `i ∈ s`. -/
theorem tmul_mem_span_baseChange_image {s : Set ι} {x : M} (hx : x ∈ span A (b '' s)) (r : R) :
    r ⊗ₜ[A] x ∈ span R (b.baseChange R '' s) :=
  b.baseChange_span_image R s ▸ tmul_mem_baseChange_of_mem r hx

variable {b} in
/-- If `F` maps the span of the `b i` with `i ∈ s` into that of the `b' j` with `j ∈ t`, then its
base change maps the span of the `1 ⊗ b i` with `i ∈ s` into that of the `1 ⊗ b' j` with
`j ∈ t`. -/
theorem span_baseChange_image_le_comap {b' : Basis κ A N} {F : M →ₗ[A] N} {s : Set ι} {t : Set κ}
    (h : span A (b '' s) ≤ (span A (b' '' t)).comap F) :
    span R (b.baseChange R '' s) ≤ (span R (b'.baseChange R '' t)).comap (F.baseChange R) := by
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [SetLike.mem_coe, mem_comap, baseChange_apply, LinearMap.baseChange_tmul]
  exact b'.tmul_mem_span_baseChange_image R (h (subset_span (Set.mem_image_of_mem b hi))) 1

end Span

section Subquotient

variable {A M N ι κ : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N] (b : Basis ι A M) (R : Type*) [Ring R] [Algebra A R] (s t : Set ι)

/-- **The base change of a subquotient by spans of parts of a basis.** The base change of the
subquotient of the span of the `b i` with `i ∈ t` by the span of the `b i` with `i ∈ s` is the
subquotient of the span of the `1 ⊗ b i` with `i ∈ t` by the span of the `1 ⊗ b i` with `i ∈ s`. The
equivalence identifies the coordinates in the bases `Module.Basis.subquotientSpanImage`, and sends
`r ⊗ [x]` to `[r ⊗ x]`. -/
noncomputable def baseChangeSubquotientSpanImageEquiv :
    R ⊗[A] (span A (b '' t)).Subquotient (span A (b '' s)) ≃ₗ[R]
      (span R (b.baseChange R '' t)).Subquotient (span R (b.baseChange R '' s)) :=
  ((b.subquotientSpanImage s t).baseChange R).repr ≪≫ₗ
    ((b.baseChange R).subquotientSpanImage s t).repr.symm

/-- The equivalence sends `r ⊗ [x]` to `[r ⊗ x]`. -/
@[simp]
theorem baseChangeSubquotientSpanImageEquiv_tmul_mk (r : R) (x : span A (b '' t)) :
    b.baseChangeSubquotientSpanImageEquiv R s t (r ⊗ₜ[A] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨r ⊗ₜ[A] (x : M), b.tmul_mem_span_baseChange_image R x.property r⟩ := by
  refine ((b.baseChange R).subquotientSpanImage s t).ext_elem fun i ↦ ?_
  rw [baseChangeSubquotientSpanImageEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    baseChange_repr_tmul, subquotientSpanImage_repr_mk, subquotientSpanImage_repr_mk,
    baseChange_repr_tmul]

/-- The equivalence sends the base change of the basis of the subquotient to the basis of the
subquotient after base change. -/
theorem map_baseChange_subquotientSpanImage :
    ((b.subquotientSpanImage s t).baseChange R).map (b.baseChangeSubquotientSpanImageEquiv R s t) =
      (b.baseChange R).subquotientSpanImage s t := by
  refine eq_of_apply_eq fun i ↦ ?_
  rw [map_apply, baseChange_apply, subquotientSpanImage_apply,
    baseChangeSubquotientSpanImageEquiv_tmul_mk, subquotientSpanImage_apply]
  simp only [baseChange_apply]

variable {b s t} in
/-- The equivalences are natural: they identify the base change of the map that `F` induces on
subquotients with the map induced by the base change of `F`. -/
theorem map_baseChangeSubquotientSpanImageEquiv {b' : Basis κ A N} {F : M →ₗ[A] N} {s' t' : Set κ}
    (ht : span A (b '' t) ≤ (span A (b' '' t')).comap F)
    (hs : span A (b '' s) ≤ (span A (b' '' s')).comap F)
    (z : R ⊗[A] (span A (b '' t)).Subquotient (span A (b '' s))) :
    Subquotient.map (F.baseChange R) (span_baseChange_image_le_comap R ht)
        (span_baseChange_image_le_comap R hs) (b.baseChangeSubquotientSpanImageEquiv R s t z) =
      b'.baseChangeSubquotientSpanImageEquiv R s' t'
        ((Subquotient.map F ht hs).baseChange R z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul r y =>
    induction y using Submodule.Quotient.induction_on with | _ x
    simp only [baseChangeSubquotientSpanImageEquiv_tmul_mk, Subquotient.map_mk,
      LinearMap.baseChange_tmul]

end Subquotient

end Module.Basis
