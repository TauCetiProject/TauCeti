/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.Submodule.Ker

import TauCeti.LinearAlgebra.End.OrderTwoThree

/-!
# Anti-invariant vectors along an intertwining map

Let `f : M → N` be a linear map intertwining an endomorphism `σ` of `M` with an endomorphism `τ`
of `N`, so `f ∘ σ = τ ∘ f`. Then `f` maps the anti-invariant vectors `ker (1 + σ)` into
`ker (1 + τ)`. When `2` is invertible, `σ` is an involution and `f` is surjective, this restriction
is surjective; when moreover every vector killed by `f` is fixed by `σ`, it is bijective. This is
the linear algebra behind the passage to minus parts in Iwasawa theory: a surjection whose kernel
lies in the plus part restricts to an isomorphism of minus parts, for instance the valuation map
from the `S`-units of a CM field, whose kernel consists of the ordinary units, to the free module
on the primes in `S`.

## Main results

* `TauCeti.End.apply_mem_ker_one_add`: an intertwining map sends anti-invariant vectors to
  anti-invariant vectors.
* `TauCeti.End.exists_mem_ker_one_add_apply_eq`: if `2` is invertible, `σ ^ 2 = 1` and `f` is
  surjective, every anti-invariant vector of `N` is the image of an anti-invariant vector of `M`.
* `TauCeti.End.disjoint_ker_ker_one_add`: if `2` is invertible and `ker f ≤ ker (1 - σ)`, then `f`
  is injective on `ker (1 + σ)`.
* `TauCeti.End.bijective_restrict_ker_one_add`: under all these hypotheses, the restriction of `f`
  is a bijection `ker (1 + σ) → ker (1 + τ)`.
-/

public section

namespace TauCeti.End

open Module LinearMap

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {f : M →ₗ[R] N} {σ : End R M} {τ : End R N}

/-- A linear map intertwining `σ` with `τ` sends a vector of `ker (1 + σ)` into `ker (1 + τ)`. -/
theorem apply_mem_ker_one_add (h : f ∘ₗ σ = τ ∘ₗ f) {x : M} (hx : x ∈ ker (1 + σ)) :
    f x ∈ ker (1 + τ) := by
  have hfx : τ (f x) = f (σ x) := (LinearMap.congr_fun h x).symm
  simp only [mem_ker, LinearMap.add_apply, one_apply_eq_self] at hx ⊢
  rw [hfx, ← map_add, hx, map_zero]

/-- If `2` is invertible, `σ` is an involution and `f` is a surjection intertwining `σ` with `τ`,
then every vector of `ker (1 + τ)` is the image of a vector of `ker (1 + σ)`. -/
theorem exists_mem_ker_one_add_apply_eq [Invertible (2 : R)] (hσ : σ ^ 2 = 1)
    (h : f ∘ₗ σ = τ ∘ₗ f) (hf : Function.Surjective f) {y : N} (hy : y ∈ ker (1 + τ)) :
    ∃ x ∈ ker (1 + σ), f x = y := by
  obtain ⟨v, rfl⟩ := hf y
  refine ⟨(⅟2 : R) • (1 - σ) v,
    (ker (1 + σ)).smul_mem _ (range_one_sub_le_ker_one_add hσ (mem_range_self _ v)), ?_⟩
  have hfv : f (σ v) = τ (f v) := LinearMap.congr_fun h v
  have hy' : τ (f v) = -f v := by
    rw [mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_neg_eq] at hy
    exact hy.symm
  rw [map_smul, LinearMap.sub_apply, one_apply_eq_self, map_sub, hfv, hy', sub_neg_eq_add,
    ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- If `2` is invertible and every vector killed by `f` is fixed by `σ`, then `f` kills no nonzero
vector of `ker (1 + σ)`. -/
theorem disjoint_ker_ker_one_add [Invertible (2 : R)] (hker : ker f ≤ ker (1 - σ)) :
    Disjoint (ker f) (ker (1 + σ)) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h₁ : σ x = x := (sub_eq_zero.1 (by simpa using hker hx)).symm
  have h₂ : (2 : R) • x = 0 := by
    rw [two_smul]
    simpa [h₁] using hx'
  simpa [smul_smul] using congrArg ((⅟2 : R) • ·) h₂

/-- **A surjection whose kernel is fixed by an involution is bijective on anti-invariants.** If
`2` is invertible, `σ ^ 2 = 1`, `f` is a surjection intertwining `σ` with `τ` and every vector
killed by `f` is fixed by `σ`, then `f` restricts to a bijection `ker (1 + σ) → ker (1 + τ)`. -/
theorem bijective_restrict_ker_one_add [Invertible (2 : R)] (hσ : σ ^ 2 = 1)
    (h : f ∘ₗ σ = τ ∘ₗ f) (hf : Function.Surjective f) (hker : ker f ≤ ker (1 - σ)) :
    Function.Bijective (f.restrict fun _ ↦ apply_mem_ker_one_add h) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · intro x y hxy
    have hx : (x : M) - y ∈ ker f := by
      simpa [sub_eq_zero] using congrArg Subtype.val hxy
    exact Subtype.ext <| sub_eq_zero.1 <| Submodule.disjoint_def.1 (disjoint_ker_ker_one_add hker)
      _ hx (mem_ker.2 (by rw [map_sub, mem_ker.1 x.property, mem_ker.1 y.property, sub_zero]))
  · obtain ⟨x, hx, hxy⟩ := exists_mem_ker_one_add_apply_eq hσ h hf y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end TauCeti.End
