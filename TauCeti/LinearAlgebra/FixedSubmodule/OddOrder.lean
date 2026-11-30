/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Fixed vectors of endomorphisms of odd order over a real closed field

Let `K` be a real closed field, such as `ℝ`, and `f` an endomorphism of a
finite-dimensional `K`-vector space `V` with `f ^ n = 1` for an odd `n`. Then the fixed submodule
of `f` has the dimension of `V` modulo `2`
(`LinearMap.finrank_fixedSubmodule_modEq_of_pow_eq_one`).

An eigenvalue `x ∈ K` of `f` satisfies `x ^ n = 1`, so `x = 1` since `n` is odd and `K` admits
an ordering. If `f` fixes no nonzero vector, `f` has no eigenvalue in `K`. Its characteristic
polynomial, of degree `dim V`, then has no root in `K`, so `dim V` is even, since odd-degree
polynomials over a real closed field have roots
(`LinearMap.even_finrank_of_pow_eq_one_of_fixedSubmodule_eq_bot`). In general `f` induces an
endomorphism of `V ⧸ fixedSubmodule f` of the same order without nonzero fixed vectors, because
the order `n` is invertible in `K`.

Over `ℂ` the conclusion fails: multiplication by a primitive cube root of unity is an
endomorphism of order `3` of the line `ℂ` without nonzero fixed vectors. For covers of odd degree
of a torus, this replaces the complex structure that a translation of order `4` gives on the
twisted maps of a double cover (`TauCeti.even_finrank_signTwisted_domRestrict_ker_inf`).

## Main results

* `LinearMap.even_finrank_of_pow_eq_one_of_fixedSubmodule_eq_bot`: an endomorphism of odd order
  with no nonzero fixed vector lives on a space of even dimension.
* `LinearMap.fixedSubmodule_mapQ_fixedSubmodule_eq_bot`: an endomorphism of finite order over a
  field of characteristic zero fixes no nonzero vector modulo its fixed submodule.
* `LinearMap.finrank_fixedSubmodule_modEq_of_pow_eq_one`: the fixed submodule of an endomorphism
  of odd order has the dimension of the space modulo `2`.
-/

public section

open Module Polynomial

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {n : ℕ}

/-- **Odd order without fixed vectors forces even dimension.** Over a real closed field such as
`ℝ`, an endomorphism `f` with `f ^ n = 1` for an odd `n` and no nonzero fixed vector acts
on a space of even dimension. (An infinite-dimensional space has `finrank` zero.) -/
theorem even_finrank_of_pow_eq_one_of_fixedSubmodule_eq_bot [IsRealClosed K] (hn : Odd n)
    (hf : f ^ n = 1) (hfix : f.fixedSubmodule = ⊥) : Even (finrank K V) := by
  by_cases hV : FiniteDimensional K V
  swap
  · rw [finrank_of_not_finite hV]
    exact ⟨0, rfl⟩
  by_contra hodd
  -- The characteristic polynomial has odd degree, hence a root, which is an eigenvalue.
  have hdeg : Odd (LinearMap.charpoly f).natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Nat.not_even_iff_odd.1 hodd
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hdeg
  obtain ⟨v, hv⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly f x).2 hx).exists_hasEigenvector
  -- Its `n`-th power is `1`, so it is `1` itself in an ordering of `K`, and its eigenvectors are
  -- fixed.
  have hxn : x ^ n = 1 := by
    have h := hv.pow_apply n
    rw [hf, one_apply_eq_self] at h
    have h₀ : (x ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h₀).resolve_right hv.2)
  obtain ⟨o, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have hx₁ : x = 1 := hn.strictMono_pow.injective (by simp [hxn])
  have hmem : v ∈ f.fixedSubmodule := by
    rw [mem_fixedSubmodule_iff, hv.apply_eq_smul, hx₁, one_smul]
  rw [hfix] at hmem
  exact hv.2 ((Submodule.mem_bot K).1 hmem)

/-- An endomorphism with `f ^ n = 1`, `n ≠ 0` invertible in `K`, induces on
`V ⧸ fixedSubmodule f` an endomorphism without nonzero fixed vectors: if `f v - v` is fixed, the
powers `f ^ k v = v + k (f v - v)` return to `v` at `k = n` only when `f v = v`. -/
theorem fixedSubmodule_mapQ_fixedSubmodule_eq_bot [CharZero K] (hn : n ≠ 0) (hf : f ^ n = 1) :
    (f.fixedSubmodule.mapQ f.fixedSubmodule f
      f.fixedSubmodule_le_comap_fixedSubmodule).fixedSubmodule = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun q hq ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [mem_fixedSubmodule_iff, Submodule.mapQ_apply, Submodule.Quotient.eq] at hq
  have hw : f (f v - v) = f v - v := mem_fixedSubmodule_iff.1 hq
  have hpow : ∀ k : ℕ, (f ^ k) v = v + (k : K) • (f v - v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hw, Nat.cast_succ, add_smul,
        one_smul]
      abel
  have h₀ : (n : K) • (f v - v) = 0 := by
    have := hpow n
    rwa [hf, one_apply_eq_self, left_eq_add] at this
  have hfix : f v = v := sub_eq_zero.1 ((smul_eq_zero.1 h₀).resolve_left (Nat.cast_ne_zero.2 hn))
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_fixedSubmodule_iff.2 hfix)

/-- **Fixed vectors of an endomorphism of odd order.** Over a real closed field such as `ℝ`, if
`f ^ n = 1` for an odd `n`, the fixed submodule of `f` has the dimension of `V` modulo `2`. -/
theorem finrank_fixedSubmodule_modEq_of_pow_eq_one [IsRealClosed K] [FiniteDimensional K V]
    (hn : Odd n) (hf : f ^ n = 1) :
    finrank K f.fixedSubmodule ≡ finrank K V [MOD 2] := by
  have h := f.fixedSubmodule_le_comap_fixedSubmodule
  have hfq : f.fixedSubmodule.mapQ f.fixedSubmodule f h ^ n = 1 := by
    rw [← Submodule.mapQ_pow (h := h) (k := n)]
    ext v
    simp [hf]
  obtain ⟨k, hk⟩ := even_finrank_of_pow_eq_one_of_fixedSubmodule_eq_bot hn hfq
    (fixedSubmodule_mapQ_fixedSubmodule_eq_bot hn.pos.ne' hf)
  have := Submodule.finrank_quotient_add_finrank f.fixedSubmodule
  rw [Nat.ModEq]
  omega

end LinearMap
