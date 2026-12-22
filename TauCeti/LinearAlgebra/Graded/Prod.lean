/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Product gradings

For families of submodules `𝒜 : ι → Submodule R M` and `ℬ : ι → Submodule R N`, the product grading
`TauCeti.Graded.prod 𝒜 ℬ` of `M × N` has in degree `p` the pairs `(x, y)` with `x ∈ 𝒜 p` and
`y ∈ ℬ p`. As for `LinearMap.IsHomogeneous`, the grading is a containment condition and no
direct-sum decomposition is assumed. When `𝒜` and `ℬ` are the pieces of internal gradings, these
are the pieces of their product `TauCeti.InternalGrading.prod`
(`TauCeti.InternalGrading.prod_piece`); the containment gradings of hypercubes of chain complexes
are not internal in general, which is why the pieces are defined here on their own.

The projections and inclusions of the product have degree zero for the product grading
(`LinearMap.isHomogeneous_fst`, `LinearMap.isHomogeneous_snd`, `LinearMap.isHomogeneous_inl`,
`LinearMap.isHomogeneous_inr`), a map into the product has degree `q` exactly when both of its
components do (`LinearMap.isHomogeneous_prod_iff`), and a product of maps of degree `q` has degree
`q` (`LinearMap.IsHomogeneous.prodMap`). Combined with the shifts of
`TauCeti.LinearAlgebra.Graded.Shift`, this grades mapping cones: the cone `M × N` of a degree-zero
map between complexes whose differentials have degree `q` is graded by the product of the shift of
the grading of `M` by `q` and the grading of `N` (`LinearMap.IsHomogeneous.mappingCone`).

## Main definitions

* `TauCeti.Graded.prod`: the product grading of `M × N`.

## Main results

* `LinearMap.isHomogeneous_prod_iff`: a map into a product has degree `q` exactly when its two
  components do.
* `LinearMap.IsHomogeneous.prodMap`: a product of maps of degree `q` has degree `q`.
-/

public section

namespace TauCeti.Graded

variable {R ι M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The **product grading** of `M × N`: its degree-`p` piece consists of the pairs `(x, y)` with
`x` in the degree-`p` piece of `𝒜` and `y` in the degree-`p` piece of `ℬ`. -/
def prod (𝒜 : ι → Submodule R M) (ℬ : ι → Submodule R N) : ι → Submodule R (M × N) :=
  fun p ↦ (𝒜 p).prod (ℬ p)

theorem prod_apply (𝒜 : ι → Submodule R M) (ℬ : ι → Submodule R N) (p : ι) :
    prod 𝒜 ℬ p = (𝒜 p).prod (ℬ p) :=
  (rfl)

@[simp]
theorem mem_prod {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {p : ι} {x : M × N} :
    x ∈ prod 𝒜 ℬ p ↔ x.1 ∈ 𝒜 p ∧ x.2 ∈ ℬ p :=
  Submodule.mem_prod

end TauCeti.Graded

namespace LinearMap

open TauCeti

variable {R ι M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}
  {𝒞 : ι → Submodule R P}

/-- A map into a product is homogeneous of degree `q` for the product grading exactly when both of
its components are. -/
theorem isHomogeneous_prod_iff [Add ι] {f : P →ₗ[R] M} {g : P →ₗ[R] N} {q : ι} :
    IsHomogeneous (f.prod g) 𝒞 (Graded.prod 𝒜 ℬ) q ↔
      IsHomogeneous f 𝒞 𝒜 q ∧ IsHomogeneous g 𝒞 ℬ q := by
  simp only [isHomogeneous_def, prod_apply, Graded.mem_prod]
  exact ⟨fun h ↦ ⟨fun p x hx ↦ (h p x hx).1, fun p x hx ↦ (h p x hx).2⟩,
    fun h p x hx ↦ ⟨h.1 p x hx, h.2 p x hx⟩⟩

/-- Two maps of degree `q` give a map of degree `q` into the product. -/
theorem IsHomogeneous.prod [Add ι] {f : P →ₗ[R] M} {g : P →ₗ[R] N} {q : ι}
    (hf : IsHomogeneous f 𝒞 𝒜 q) (hg : IsHomogeneous g 𝒞 ℬ q) :
    IsHomogeneous (f.prod g) 𝒞 (Graded.prod 𝒜 ℬ) q :=
  isHomogeneous_prod_iff.2 ⟨hf, hg⟩

/-- The product of two maps of degree `q` has degree `q` for the product gradings. The maps may be
linear over a semiring `S` other than the semiring `R` of the gradings. -/
theorem IsHomogeneous.prodMap [Add ι] {S M' N' : Type*} [Semiring S] [AddCommMonoid M']
    [AddCommMonoid N'] [Module R M'] [Module R N'] [Module S M] [Module S N] [Module S M']
    [Module S N'] {𝒜' : ι → Submodule R M'} {ℬ' : ι → Submodule R N'} {f : M →ₗ[S] M'}
    {g : N →ₗ[S] N'} {q : ι} (hf : IsHomogeneous f 𝒜 𝒜' q) (hg : IsHomogeneous g ℬ ℬ' q) :
    IsHomogeneous (f.prodMap g) (Graded.prod 𝒜 ℬ) (Graded.prod 𝒜' ℬ') q :=
  isHomogeneous_def.2 fun _ _ hx ↦ Graded.mem_prod.2
    ⟨hf.map_mem (Graded.mem_prod.1 hx).1, hg.map_mem (Graded.mem_prod.1 hx).2⟩

variable [AddZeroClass ι]

variable (𝒜 ℬ) in
/-- The first projection has degree zero for the product grading. -/
theorem isHomogeneous_fst : IsHomogeneous (fst R M N) (Graded.prod 𝒜 ℬ) 𝒜 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using (Graded.mem_prod.1 hx).1

variable (𝒜 ℬ) in
/-- The second projection has degree zero for the product grading. -/
theorem isHomogeneous_snd : IsHomogeneous (snd R M N) (Graded.prod 𝒜 ℬ) ℬ 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using (Graded.mem_prod.1 hx).2

variable (𝒜 ℬ) in
/-- The first inclusion has degree zero for the product grading. -/
theorem isHomogeneous_inl : IsHomogeneous (inl R M N) 𝒜 (Graded.prod 𝒜 ℬ) 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using hx

variable (𝒜 ℬ) in
/-- The second inclusion has degree zero for the product grading. -/
theorem isHomogeneous_inr : IsHomogeneous (inr R M N) ℬ (Graded.prod 𝒜 ℬ) 0 := by
  rw [isHomogeneous_def]
  intro p x hx
  simpa using hx

end LinearMap
