/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.LinearMap.Proportional

/-!
# Semilinear maps sending every vector to a multiple of itself

Mathlib's `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent` says that a linear
endomorphism `f` for which `v` and `f v` are linearly dependent for every `v` is a homothety. For
a map that is semilinear along a ring endomorphism `σ` of a field `K` other than the identity, the
same hypothesis forces `f = 0` once the dimension is at least two. By
`LinearMap.exists_smul_eq_of_forall_exists_smul` (module
`TauCeti.LinearAlgebra.LinearMap.Proportional`), one scalar `t` gives `f v = t v` for every `v`.
Then `f (e x) = σ(e) t x` equals `t e x` only when `σ(e) t = t e`, and some `e` has `σ(e) ≠ e`.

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
  -- One scalar `t` works for every vector (`LinearMap.exists_smul_eq_of_forall_exists_smul`).
  obtain ⟨t, ht⟩ := exists_smul_eq_of_forall_exists_smul hV (f := LinearMap.id) (g := f)
    Function.injective_id key
  simp only [LinearMap.id_apply] at ht
  obtain ⟨e, he⟩ : ∃ e, σ e ≠ e := by
    by_contra! h'
    exact hσ (RingHom.ext h')
  have : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  -- Comparing `f (e x) = σ(e) t x` with `f (e x) = t e x` gives `t (σ(e) - e) = 0`.
  have h₀ : (t * (σ e - e)) • x = 0 := by
    have := ht (e • x)
    rw [map_smulₛₗ, ht x, smul_smul, smul_smul] at this
    rw [mul_sub, sub_smul, mul_comm, this, sub_self]
  have ht0 : t = 0 := by
    simpa [smul_eq_zero, hx, sub_eq_zero, he] using h₀
  ext v
  simp [ht, ht0]

/-- A nonzero map that is semilinear along a ring endomorphism `σ ≠ id` of a field, on a space of
dimension at least two, has a vector `v` with `v` and `f v` linearly independent. -/
theorem exists_linearIndependent_pair_apply (hσ : σ ≠ RingHom.id K)
    (hV : 1 < Module.rank K V) {f : V →ₛₗ[σ] V} (hf : f ≠ 0) :
    ∃ v, LinearIndependent K ![v, f v] := by
  by_contra! h
  exact hf (eq_zero_of_forall_notLinearIndependent hσ hV h)

end LinearMap
