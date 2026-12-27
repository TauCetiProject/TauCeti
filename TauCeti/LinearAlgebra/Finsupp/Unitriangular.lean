/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Basis.OfTriangular

/-!
# Unitriangular linear maps between free modules

Let `f : (K →₀ R) →ₗ[R] (L →₀ R)` be a linear map over a ring `R`, commutative or not, with `K`
finite and in bijection with `L` by `J`, and let `r` be a strict order on `K`. Suppose that `f` is
*unitriangular* for `r`: the coefficient of `J k` in `f (single k 1)` is a unit for every `k`, and
the coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless `r k k'`. Then `f` is
bijective (`Finsupp.bijective_of_isUnit_of_lt`). In particular `f` is bijective when it lowers a
ranking `v : K → α` with values in a preorder: the coefficient of `J k'` in `f (single k 1)`
vanishes for `k' ≠ k` unless `v k' < v k` (`Finsupp.bijective_of_isUnit_of_apply_lt`).

The images `f (single k 1)` form a triangular family against the basis `single (J k) 1` of
`L →₀ R`, ranked by the set `{k' | r k k'}` of points above `k`, so they form a basis
(`Module.Basis.ofTriangular`), and `f` sends the standard basis of `K →₀ R` to it. No determinant
is involved, so the ring need not be commutative.
-/

public section

namespace Finsupp

variable {R K L : Type*} [Ring R] {r : K → K → Prop} [IsTrans K r] [Std.Irrefl r] [Finite K]
  {f : (K →₀ R) →ₗ[R] (L →₀ R)}

/-- **A unitriangular map between free modules is bijective.** Let `K` be finite and in bijection
with `L` by `J`, and `r` a strict order on `K`. If the coefficient of `J k` in `f (single k 1)` is a
unit for every `k`, and the coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless
`r k k'`, then `f` is bijective. -/
theorem bijective_of_isUnit_of_lt (J : K ≃ L) (hunit : ∀ k : K, IsUnit (f (single k 1) (J k)))
    (hlt : ∀ k k' : K, k ≠ k' → f (single k 1) (J k') ≠ 0 → r k k') : Function.Bijective f := by
  classical
  -- The basis `single (J k) 1` of `L →₀ R`, indexed by `K`.
  let b : Module.Basis K R (L →₀ R) := Finsupp.basisSingleOne.reindex J.symm
  -- Rank `k` by the set of points above it; `r k k'` makes the rank of `k'` strictly smaller.
  let rank : K → Set K := fun k ↦ {k' | r k k'}
  have hrank {k k' : K} (h : r k k') : rank k' < rank k :=
    (Set.ssubset_iff_of_subset fun _ h' ↦ _root_.trans h h').2 ⟨k', h, irrefl k'⟩
  have hv (k : K) : f (single k 1) - f (single k 1) (J k) • b k ∈
      Submodule.span R (b '' {k' | rank k' < rank k}) := by
    refine b.mem_span_image.2 fun k' hk' ↦ ?_
    have hne : k ≠ k' := by
      rintro rfl
      simp [b] at hk'
    refine hrank (hlt k k' hne fun h0 ↦ ?_)
    simp [b, h0, hne.symm] at hk'
  let B := b.ofTriangular rank hunit hv
  have hf : f = (Finsupp.basisSingleOne.equiv B (Equiv.refl K)).toLinearMap :=
    Finsupp.basisSingleOne.ext fun k ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp [B]
  rw [hf]
  exact LinearEquiv.bijective _

/-- **A map between free modules which lowers a ranking, with units on the diagonal, is
bijective.** Let `K` be finite and in bijection with `L` by `J`, and `v : K → α` a function to a
preorder. If the coefficient of `J k` in `f (single k 1)` is a unit for every `k`, and the
coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless `v k' < v k`, then `f` is
bijective. -/
theorem bijective_of_isUnit_of_apply_lt {α : Type*} [Preorder α] (v : K → α) (J : K ≃ L)
    (hunit : ∀ k : K, IsUnit (f (single k 1) (J k)))
    (hlt : ∀ k k' : K, k ≠ k' → f (single k 1) (J k') ≠ 0 → v k' < v k) :
    Function.Bijective f :=
  haveI : IsTrans K (InvImage (· > ·) v) := ⟨fun _ _ _ h h' ↦ lt_trans h' h⟩
  haveI : Std.Irrefl (InvImage (· > ·) v) := ⟨fun _ h ↦ lt_irrefl _ h⟩
  bijective_of_isUnit_of_lt (r := InvImage (· > ·) v) J hunit hlt

end Finsupp
