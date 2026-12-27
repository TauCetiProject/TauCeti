/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.QuotientSpan
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Submodules over a larger ring that are spanned by part of a basis

Let `S` be a ring over a ring `R`, let `M` be an `S`-module with an `R`-basis `b`, and let `N` be an
`S`-submodule of `M` that is the `R`-span of the `b i` with `i ∈ s`, for a set `s` of indices. The
`b i` with `i ∈ s` are an `R`-basis of `N`, and the classes of the other `b i` are an `R`-basis of
`M ⧸ N`. The typical `S` is an `R`-algebra, for instance the enveloping algebra of a Lie algebra or
of a quantum group.

The case `S = R` of the quotient is `Module.Basis.quotientSpanImage`.

A semilinear map of the underlying `R`-modules that maps `N` into itself restricts to `N` and
induces a map of `M ⧸ N`. This applies to `N` as above and a map that fixes the `b i` with `i ∈ s`.

## Main definitions

* `Module.Basis.adaptedSubmodule`: the basis of `N`, indexed by `s`.
* `Module.Basis.adaptedQuotient`: the basis of `M ⧸ N`, indexed by `sᶜ`.
* `LinearMap.restrictOfTower`, `LinearMap.mapQOfTower`: restriction to `S`-submodules, and the
  induced map of quotients, for a map that is semilinear over `R`.

## Main results

* `Module.Basis.adaptedSubmodule_repr_apply`, `Module.Basis.adaptedQuotient_repr_mk`: the
  coordinates in these bases are coordinates in `b`.
* `Module.Basis.mkQ_eq_zero_or_mem_range_adaptedQuotient`: the class of each `b i` is `0` or a
  vector of the basis of `M ⧸ N`.
* `Submodule.map_mem_of_restrictScalars_eq_span`: a semilinear map that fixes vectors which span `N`
  over `R` maps `N` into itself.
-/

public section

open Submodule

/-- The equivalence `Submodule.restrictScalarsEquiv` does not change the vector of the ambient
module. -/
@[simp]
theorem Submodule.coe_restrictScalarsEquiv_apply {R S M : Type*} [Semiring R] [Semiring S]
    [SMul R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    (N : Submodule S M) (x : N.restrictScalars R) :
    (N.restrictScalarsEquiv R S M x : M) = x := (rfl)

/-! ### Semilinear maps over the smaller ring -/

/-- Let `N` be an `S`-submodule that is the `R`-span of the `v i` with `i ∈ s`. A map that is
semilinear over `R` and fixes these `v i` maps `N` into itself. -/
theorem Submodule.map_mem_of_restrictScalars_eq_span {ι R S M : Type*} [Semiring R] [Semiring S]
    [SMul R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] {σ : R →+* R}
    {ψ : M →ₛₗ[σ] M} {v : ι → M} {s : Set ι} {N : Submodule S M}
    (hN : N.restrictScalars R = span R (v '' s)) (hψ : ∀ i ∈ s, ψ (v i) = v i) :
    ∀ x ∈ N, ψ x ∈ N := by
  intro x hx
  rw [← restrictScalars_mem R, hN] at hx ⊢
  refine mapsTo_span ?_ hx
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, (hψ i hi).symm⟩

namespace LinearMap

section Restrict

variable {R R' S S' M M' : Type*} [Semiring R] [Semiring R'] [Semiring S] [Semiring S'] [SMul R S]
  [SMul R' S'] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid M']
  [Module R' M'] [Module S' M'] [IsScalarTower R' S' M'] {σ : R →+* R'} {N : Submodule S M}
  {N' : Submodule S' M'}

/-- The restriction to an `S`-submodule `N` and an `S'`-submodule `N'` of a map that is semilinear
over the smaller rings and maps `N` into `N'`. -/
def restrictOfTower (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') : N →ₛₗ[σ] N' :=
  ψ.restrict (p := N.restrictScalars R) (q := N'.restrictScalars R') h

/-- The restriction `LinearMap.restrictOfTower` has the values of the original map. -/
@[simp]
theorem coe_restrictOfTower_apply (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') (x : N) :
    (ψ.restrictOfTower h x : M') = ψ x :=
  coe_restrict_apply (p := N.restrictScalars R) (q := N'.restrictScalars R') h x

end Restrict

section Quotient

variable {R R' S S' M M' : Type*} [Ring R] [Ring R'] [Ring S] [Ring S'] [SMul R S] [SMul R' S']
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup M'] [Module R' M']
  [Module S' M'] [IsScalarTower R' S' M'] {σ : R →+* R'} {N : Submodule S M} {N' : Submodule S' M'}

/-- The map from the quotient by an `S`-submodule `N` to the quotient by an `S'`-submodule `N'`
induced by a map that is semilinear over the smaller rings and maps `N` into `N'`. -/
def mapQOfTower (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') : (M ⧸ N) →ₛₗ[σ] M' ⧸ N' :=
  ((Submodule.Quotient.restrictScalarsEquiv R' N').toLinearMap.comp
    ((N.restrictScalars R).mapQ (N'.restrictScalars R') ψ
      fun x hx => mem_comap.2 (h x hx))).comp
      (Submodule.Quotient.restrictScalarsEquiv R N).symm.toLinearMap

/-- The induced map `LinearMap.mapQOfTower` sends the class of `x` to the class of `ψ x`. -/
@[simp]
theorem mapQOfTower_mk (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') (x : M) :
    ψ.mapQOfTower h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ψ x) := by
  simp [mapQOfTower]

end Quotient

end LinearMap

/-! ### Bases -/

namespace Module.Basis

section Submodule

variable {ι R S M : Type*} [Semiring R] [Semiring S] [SMul R S] [AddCommMonoid M] [Module R M]
  [Module S M] [IsScalarTower R S M] (b : Basis ι R M) {s : Set ι} {N : Submodule S M}
  (hN : N.restrictScalars R = span R (b '' s))

/-- The `b i` with `i ∈ s`, as an `R`-basis of an `S`-submodule that is their `R`-span. -/
noncomputable def adaptedSubmodule : Basis s R N :=
  (ofSpanEq (b.linearIndependent.comp ((↑) : s → ι) Subtype.val_injective)
    (by rw [hN, Set.range_comp, Subtype.range_coe])).map
      ((N.restrictScalarsEquiv R S M).restrictScalars R)

/-- The vector of `Module.Basis.adaptedSubmodule` at `i` is `b i`. -/
@[simp]
theorem coe_adaptedSubmodule (i : s) : (b.adaptedSubmodule hN i : M) = b i := by
  rw [adaptedSubmodule, map_apply, LinearEquiv.restrictScalars_apply,
    coe_restrictScalarsEquiv_apply, coe_ofSpanEq, Function.comp_apply]

/-- The coordinates in `Module.Basis.adaptedSubmodule` are the coordinates in `b`. -/
@[simp]
theorem adaptedSubmodule_repr_apply (x : N) (i : s) :
    (b.adaptedSubmodule hN).repr x i = b.repr x i := by
  classical
  refine LinearMap.congr_fun ((b.adaptedSubmodule hN).ext
    (f₁ := (b.adaptedSubmodule hN).coord i)
    (f₂ := b.coord i ∘ₗ N.subtype.restrictScalars R) fun j => ?_) x
  simp [Finsupp.single_apply, Subtype.ext_iff]

end Submodule

section Quotient

variable {ι R S M : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower R S M] (b : Basis ι R M) {s : Set ι} {N : Submodule S M}
  (hN : N.restrictScalars R = span R (b '' s))

/-- The classes of the `b i` with `i ∉ s`, as an `R`-basis of the quotient of `M` by an
`S`-submodule that is the `R`-span of the `b i` with `i ∈ s`. -/
noncomputable def adaptedQuotient : Basis (sᶜ : Set ι) R (M ⧸ N) :=
  (b.quotientSpanImage s).map <|
    (Submodule.quotEquivOfEq _ _ hN.symm).trans (Submodule.Quotient.restrictScalarsEquiv R N)

/-- The vector of `Module.Basis.adaptedQuotient` at `i` is the class of `b i`. -/
@[simp]
theorem adaptedQuotient_apply (i : (sᶜ : Set ι)) :
    b.adaptedQuotient hN i = Submodule.Quotient.mk (b i) := by
  simp [adaptedQuotient]

/-- The coordinates of the class of `x` in `Module.Basis.adaptedQuotient` are the coordinates of `x`
at the indices outside `s`. -/
@[simp]
theorem adaptedQuotient_repr_mk (x : M) (i : (sᶜ : Set ι)) :
    (b.adaptedQuotient hN).repr (Submodule.Quotient.mk x) i = b.repr x i := by
  have h : (Submodule.quotEquivOfEq _ _ hN.symm).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := (LinearEquiv.symm_apply_eq _).2 (by simp)
  simp [adaptedQuotient, h]

/-- The class of each `b i` in `M ⧸ N` is `0` or a vector of `Module.Basis.adaptedQuotient`. -/
theorem mkQ_eq_zero_or_mem_range_adaptedQuotient (i : ι) :
    N.mkQ (b i) = 0 ∨ N.mkQ (b i) ∈ Set.range (b.adaptedQuotient hN) := by
  by_cases hi : i ∈ s
  · refine .inl ?_
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, ← restrictScalars_mem R, hN]
    exact subset_span ⟨i, hi, rfl⟩
  · exact .inr ⟨⟨i, hi⟩, by simp⟩

end Quotient

end Module.Basis
