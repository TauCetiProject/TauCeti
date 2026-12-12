/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.ArtinApproximation.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Submodule

/-!
# Examples: the Artin approximation property

* Every field has the Artin approximation property: its maximal ideal is zero, so a formal
  solution is already a solution, at every order. This is proved in
  `TauCeti.RingTheory.ArtinApproximation.Basic` as `TauCeti.hasArtinApproximation_of_field`; this
  file supplies the counterexample below.
* The local ring `K[t]_(t)` of a field `K` of characteristic different from `2` does not have
  it (`TauCeti.ArtinApproximationExample.not_hasArtinApproximation`). In its completion the
  equation `z² = 1 + t` has a solution `z ≡ 1` modulo `t`, by Hensel's lemma, since the
  derivative `2z` is a unit there. But `1 + t` is not a square in `K[t]_(t)`
  (`TauCeti.ArtinApproximationExample.not_isSquare_one_add_X`): a relation `p² = (1 + t) q²` in
  `K[t]` with `q ≠ 0` is impossible, because the two sides have degrees of different parity. So
  this formal solution cannot be approximated even to order `0`. This is why the approximation
  theorem for nonhenselian rings produces solutions in a pointed étale extension (Stacks,
  Tag 07QZ) rather than in the ring itself.
-/

public section

universe u

open IsLocalRing Polynomial

namespace TauCeti.ArtinApproximationExample

variable (K : Type u) [Field K]

local instance : (Ideal.span {(X : K[X])}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime prime_X

/-- `1 + t` is not a square in the local ring `K[t]_(t)`. -/
theorem not_isSquare_one_add_X :
    ¬ IsSquare (algebraMap K[X] (Localization.AtPrime (Ideal.span {(X : K[X])})) (1 + X)) := by
  rintro ⟨a, ha⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {(X : K[X])}).primeCompl a
  have hq : (q : K[X]) ≠ 0 := fun h ↦ q.prop (h ▸ Ideal.zero_mem _)
  -- Clearing denominators gives `(1 + X) q² = p²` in `K[X]`.
  have hpq : (1 + X) * (q : K[X]) ^ 2 = p ^ 2 := by
    rw [← sq, ← IsLocalization.mk'_pow, IsLocalization.eq_mk'_iff_mul_eq] at ha
    refine IsLocalization.injective (Localization.AtPrime (Ideal.span {(X : K[X])}))
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(X : K[X])})) ?_
    simpa using ha
  have h1X : (1 + X : K[X]) ≠ 0 := by
    rw [add_comm]
    exact X_add_C_ne_zero 1
  have hdeg := congrArg natDegree hpq
  rw [natDegree_mul h1X (pow_ne_zero 2 hq), natDegree_pow, natDegree_pow,
    show (1 + X : K[X]).natDegree = 1 by compute_degree!] at hdeg
  omega

/-- If `2 ≠ 0` in `K`, the local ring `K[t]_(t)` does not have the Artin approximation property:
the solution of `z² = 1 + t` in its completion is not approximated by any solution in
`K[t]_(t)`, since there is none. -/
theorem not_hasArtinApproximation (h2 : (2 : K) ≠ 0) :
    ¬ HasArtinApproximation (Localization.AtPrime (Ideal.span {(X : K[X])})) := by
  set A := Localization.AtPrime (Ideal.span {(X : K[X])})
  set Â := AdicCompletion (maximalIdeal A) A
  set c : A := algebraMap K[X] A (1 + X)
  intro h
  rw [hasArtinApproximation_iff] at h
  -- Hensel's lemma in the complete local ring `Â` gives a square root of `1 + t` there.
  have hc : algebraMap A Â c - 1 ∈ maximalIdeal Â := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← map_one (algebraMap A Â), ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal,
      show c - 1 = algebraMap K[X] A X by simp [c]]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self X)
  have h2Â : IsUnit (2 : Â) := by
    have := (IsUnit.mk0 _ h2).map (algebraMap K Â)
    rwa [map_ofNat] at this
  obtain ⟨z, hz, -⟩ := HenselianRing.is_henselian (I := maximalIdeal Â)
    (X ^ 2 - Polynomial.C (algebraMap A Â c)) (monic_X_pow_sub_C _ two_ne_zero) 1
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, one_pow, ← neg_sub]
      exact neg_mem hc)
    (by
      rw [show eval (1 : Â) (derivative (X ^ 2 - Polynomial.C (algebraMap A Â c))) = 2 by
        norm_num]
      exact h2Â.map _)
  -- The formal solution is an `A`-algebra map from `A[z] ⧸ (z² - c)` to `Â`.
  let g : A[X] := X ^ 2 - Polynomial.C c
  let φ : AdjoinRoot g →ₐ[A] Â := AdjoinRoot.liftAlgHom g (Algebra.ofId A Â) z (by
    simpa [g, eval₂_sub, sub_eq_zero] using hz)
  -- An approximation of it to order `0` would be a square root of `c` in `A`.
  obtain ⟨ψ, -⟩ := h (AdjoinRoot g) φ 0
  have hψ := AdjoinRoot.aeval_algHom_eq_zero g ψ
  simp only [g, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hψ
  rw [Algebra.algebraMap_self_apply] at hψ
  exact not_isSquare_one_add_X K ⟨_, hψ.symm.trans (sq _)⟩

end TauCeti.ArtinApproximationExample
