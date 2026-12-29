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

Let `f : (K →₀ R) →ₗ[R] (L →₀ R)` be a linear map over a ring `R`, commutative or not, with `K` in
bijection with `L` by `J`. Suppose that the coefficient of `J k` in `f (single k 1)` is a unit for
every `k`. Then `f` is bijective in each of the following cases, where `k' ≠ k` throughout.

* `f` lowers a ranking `v : K → α` with values in a well-founded preorder: the coefficient of `J k'`
  in `f (single k 1)` vanishes unless `v k' < v k`
  (`Finsupp.bijective_of_isUnit_of_apply_lt_of_wellFoundedLT`).
* `K` is finite and `f` is *unitriangular* for a strict order `r` on `K`: the coefficient of `J k'`
  in `f (single k 1)` vanishes unless `r k k'` (`Finsupp.bijective_of_isUnit_of_lt`).
* `K` is finite and `f` lowers a ranking `v : K → α` with values in any preorder
  (`Finsupp.bijective_of_isUnit_of_apply_lt`).

In the first case the images `f (single k 1)` form a triangular family against the basis
`single (J k) 1` of `L →₀ R`, so they form a basis (`Module.Basis.ofTriangular`), and `f` sends the
standard basis of `K →₀ R` to it. The second case is the first for the ranking of `k` by the set
`{k' | r k k'}` of points above `k`, and the third is a special case of the second. No determinant
is involved, so the ring need not be commutative.
-/

public section

namespace Finsupp

variable {R K L : Type*} [Ring R] {f : (K →₀ R) →ₗ[R] (L →₀ R)}

/-- **A map between free modules which lowers a well-founded ranking, with units on the diagonal, is
bijective.** Let `K` be in bijection with `L` by `J`, and `v : K → α` a function to a well-founded
preorder. If the coefficient of `J k` in `f (single k 1)` is a unit for every `k`, and the
coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless `v k' < v k`, then `f` is
bijective. For `K` finite, `Finsupp.bijective_of_isUnit_of_apply_lt` needs no condition on the
preorder. -/
theorem bijective_of_isUnit_of_apply_lt_of_wellFoundedLT {α : Type*} [Preorder α] [WellFoundedLT α]
    (v : K → α) (J : K ≃ L) (hunit : ∀ k : K, IsUnit (f (single k 1) (J k)))
    (hlt : ∀ k k' : K, k ≠ k' → f (single k 1) (J k') ≠ 0 → v k' < v k) :
    Function.Bijective f := by
  classical
  -- The basis `single (J k) 1` of `L →₀ R`, indexed by `K`.
  let b : Module.Basis K R (L →₀ R) := Finsupp.basisSingleOne.reindex J.symm
  have hv (k : K) : f (single k 1) - f (single k 1) (J k) • b k ∈
      Submodule.span R (b '' {k' | v k' < v k}) := by
    refine b.mem_span_image.2 fun k' hk' ↦ ?_
    have hne : k ≠ k' := by
      rintro rfl
      simp [b] at hk'
    refine hlt k k' hne fun h0 ↦ ?_
    simp [b, h0, hne.symm] at hk'
  let B := b.ofTriangular v hunit hv
  have hf : f = (Finsupp.basisSingleOne.equiv B (Equiv.refl K)).toLinearMap :=
    Finsupp.basisSingleOne.ext fun k ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
      simp [B]
  rw [hf]
  exact LinearEquiv.bijective _

variable [Finite K]

/-- **A unitriangular map between free modules is bijective.** Let `K` be finite and in bijection
with `L` by `J`, and `r` a strict order on `K`. If the coefficient of `J k` in `f (single k 1)` is a
unit for every `k`, and the coefficient of `J k'` in `f (single k 1)` vanishes for `k' ≠ k` unless
`r k k'`, then `f` is bijective. -/
theorem bijective_of_isUnit_of_lt {r : K → K → Prop} [IsTrans K r] [Std.Irrefl r] (J : K ≃ L)
    (hunit : ∀ k : K, IsUnit (f (single k 1) (J k)))
    (hlt : ∀ k k' : K, k ≠ k' → f (single k 1) (J k') ≠ 0 → r k k') : Function.Bijective f :=
  -- Rank `k` by the set of points above it; `r k k'` makes the rank of `k'` strictly smaller.
  bijective_of_isUnit_of_apply_lt_of_wellFoundedLT (fun k ↦ {k' | r k k'}) J hunit
    fun k k' hne h0 ↦ have h := hlt k k' hne h0
      (Set.ssubset_iff_of_subset fun _ h' ↦ _root_.trans h h').2 ⟨k', h, irrefl k'⟩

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
