/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Finite sums of linear maps

Composition of linear maps is additive in each argument, so it distributes over finite sums:
`(∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g` and `g ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, g ∘ₗ f i`.

An infinite family of semilinear maps `g i : M → N` also has a sum if for every `x` only finitely
many of the vectors `g i x` are nonzero: then `x ↦ ∑ᶠ i, g i x` is a semilinear map. If infinitely
many of the maps `g i` are nonzero, it is not the sum `∑ᶠ i, g i` in the module of linear maps,
which is `0` by convention.

## Main definitions

* `LinearMap.pointwiseFinsum`: the semilinear map `x ↦ ∑ᶠ i, g i x`.

## Main results

* `LinearMap.finsetSum_comp`: composition on the right distributes over a finite sum.
* `LinearMap.comp_finsetSum`: composition on the left distributes over a finite sum.
* `LinearMap.pointwiseFinsum_apply`: the values of a pointwise finite sum.
* `LinearMap.pointwiseFinsum_apply_eq_sum`: its value at `x` is the sum over any finite set outside
  of which the vectors `g i x` are zero.
* `LinearMap.sum_smul_eq_sub_of_coordinates`: a difference of two semilinear images in terms of the
  difference of their coefficients.
-/

public section

namespace LinearMap

section Comp

variable {R M N P ι : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- Composition on the right distributes over a finite sum of linear maps. -/
theorem finsetSum_comp (s : Finset ι) (f : ι → N →ₗ[R] P) (g : M →ₗ[R] N) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g :=
  LinearMap.ext fun x ↦ by simp only [comp_apply, LinearMap.sum_apply]

/-- Composition on the left distributes over a finite sum of linear maps. -/
theorem comp_finsetSum (s : Finset ι) (f : ι → M →ₗ[R] N) (g : N →ₗ[R] P) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i :=
  LinearMap.ext fun x ↦ by simp only [comp_apply, LinearMap.sum_apply, map_sum]

end Comp

section PointwiseFinsum

variable {ι R S M N : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module S N]

/-- **Pointwise finite sum of semilinear maps.** For a family `g` such that for every `x` only
finitely many of the vectors `g i x` are nonzero, this is the semilinear map `x ↦ ∑ᶠ i, g i x`. -/
noncomputable def pointwiseFinsum (g : ι → M →ₛₗ[σ] N)
    (hg : ∀ x, (fun i ↦ g i x).HasFiniteSupport) : M →ₛₗ[σ] N where
  toFun x := ∑ᶠ i, g i x
  map_add' x y := by simp only [map_add, finsum_add_distrib (hg x) (hg y)]
  map_smul' a x := by simp only [map_smulₛₗ, smul_finsum' _ (hg x)]

variable (g : ι → M →ₛₗ[σ] N) (hg : ∀ x, (fun i ↦ g i x).HasFiniteSupport)

@[simp]
theorem pointwiseFinsum_apply (x : M) : pointwiseFinsum g hg x = ∑ᶠ i, g i x := by
  rfl

/-- The value of a pointwise finite sum at `x` is the sum over any finite set of indices outside of
which the vectors `g i x` are zero. -/
theorem pointwiseFinsum_apply_eq_sum {x : M} {s : Finset ι} (hs : ∀ i ∉ s, g i x = 0) :
    pointwiseFinsum g hg x = ∑ i ∈ s, g i x :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦ by_contra fun h ↦ hi (hs i h)

end PointwiseFinsum

end LinearMap

/-- Subtracting two semilinear images with a common family of target vectors amounts
to subtracting their transported coefficients. -/
theorem LinearMap.sum_smul_eq_sub_of_coordinates
    {A A' B M M' N κ : Type*} [Semiring A] [Semiring A']
    [Ring B] [AddCommMonoid M] [AddCommMonoid M'] [AddCommGroup N] [Module A M] [Module A' M']
    [Module B N] [Fintype κ] {σ : A →+* B} {σ' : A' →+* B} (φ : M →ₛₗ[σ] N) (φ' : M' →ₛₗ[σ'] N)
    {c : κ → A} {c' : κ → A'} {d : κ → B} {m : κ → M} {m' : κ → M'} {n : κ → N}
    (hd : ∀ a, d a = σ' (c' a) - σ (c a)) (h : ∀ a, φ (m a) = n a)
    (h' : ∀ a, φ' (m' a) = n a) :
    ∑ a, d a • n a = φ' (∑ a, c' a • m' a) - φ (∑ a, c a • m a) := by
  simp only [map_sum, LinearMap.map_smulₛₗ, h, h', hd, sub_smul, Finset.sum_sub_distrib]
