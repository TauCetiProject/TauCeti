/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Semilinear maps sending every vector to a multiple of itself

Mathlib's `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent` says that a linear
endomorphism `f` for which `v` and `f v` are linearly dependent for every `v` is a homothety. For
a map that is semilinear along a ring endomorphism `σ` of a field `K` other than the identity, the
same hypothesis forces `f = 0` once the dimension is at least two: if `f x = t x` and `f y = t y`
for independent `x` and `y`, then `f (e x + y) = σ(e) t x + t y` is a multiple of `e x + y` only
when `σ(e) t = t e`, and some `e` has `σ(e) ≠ e`.

Equivalently, a nonzero such map has a vector `v` with `v` and `f v` linearly independent. This is
how a conjugate-linear operator `L` with `L ∘ L` a nonzero scalar produces free submodules over the
quaternion algebra it generates with the scalars.

## Main results

* `LinearMap.eq_zero_of_forall_notLinearIndependent`: a `σ`-semilinear endomorphism, `σ ≠ id`,
  of a space of dimension at least two with `v` and `f v` dependent for all `v` is zero.
* `LinearMap.exists_linearIndependent_pair_apply`: a nonzero such map has a vector `v` with `v`
  and `f v` linearly independent.
-/

public section

open Module

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}

/-- **Semilinear maps with collinear images.** Let `σ` be a ring endomorphism of a field `K`
other than the identity, and `f` a `σ`-semilinear endomorphism of a `K`-vector space of dimension
at least two. If `v` and `f v` are linearly dependent for every `v`, then `f = 0`. For `σ = id`
such an `f` is a homothety instead (`LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`).
-/
theorem eq_zero_of_forall_notLinearIndependent (hσ : σ ≠ RingHom.id K)
    (hV : 1 < Module.rank K V) {f : V →ₛₗ[σ] V} (h : ∀ v, ¬LinearIndependent K ![v, f v]) :
    f = 0 := by
  have key (v : V) : ∃ t : K, f v = t • v := by
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    · have := h v
      rw [LinearIndependent.pair_iff' hv] at this
      push Not at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, ht.symm⟩
  obtain ⟨e, he⟩ : ∃ e, σ e ≠ e := by
    by_contra! h'
    exact hσ (RingHom.ext h')
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hx
  rw [LinearIndependent.pair_iff] at hxy
  obtain ⟨l, hl⟩ := key x
  obtain ⟨m, hm⟩ := key y
  obtain ⟨n, hn⟩ := key (x + y)
  obtain ⟨r, hr⟩ := key (e • x + y)
  rw [map_add, hl, hm] at hn
  rw [map_add, map_smulₛₗ, hl, hm] at hr
  -- Comparing coefficients in `f (x + y)` and `f (e x + y)` gives `l = m = r` and `σ(e) l = r e`.
  obtain ⟨h₁, h₂⟩ := hxy (l - n) (m - n) (by linear_combination (norm := module) hn)
  obtain ⟨h₃, h₄⟩ := hxy (σ e * l - r * e) (m - r) (by linear_combination (norm := module) hr)
  have hl0 : l * (σ e - e) = 0 := by linear_combination h₃ - e * h₄ + e * h₂ - e * h₁
  rw [mul_eq_zero, sub_eq_zero] at hl0
  rw [hl, hl0.resolve_right he, zero_smul, LinearMap.zero_apply]

/-- A nonzero map that is semilinear along a ring endomorphism `σ ≠ id` of a field, on a space of
dimension at least two, has a vector `v` with `v` and `f v` linearly independent. -/
theorem exists_linearIndependent_pair_apply (hσ : σ ≠ RingHom.id K)
    (hV : 1 < Module.rank K V) {f : V →ₛₗ[σ] V} (hf : f ≠ 0) :
    ∃ v, LinearIndependent K ![v, f v] := by
  by_contra! h
  exact hf (eq_zero_of_forall_notLinearIndependent hσ hV h)

end LinearMap
