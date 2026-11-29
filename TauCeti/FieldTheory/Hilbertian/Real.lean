/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Hilbertian.Basic
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The real field is not Hilbertian

`TauCeti.not_isHilbertian_real` uses the quadratic `Y ^ 2 - (T ^ 2 + 1)`: irreducibility
of `T ^ 2 + 1` in `ℝ[T]` and `IsIntegrallyClosed.isSquare_algebraMap_iff` show that it is
not a square in `ℝ(T)`, but every real specialization has a root given by `Real.sqrt`.
-/

public section

open Polynomial

namespace TauCeti

/-- The real field is not Hilbertian: the irreducible quadratic `Y ^ 2 - (T ^ 2 + 1)`
becomes reducible at every real parameter. See Fried and Jarden, *Field Arithmetic*,
3rd ed., §12.1 for the definition of a Hilbertian field. -/
theorem not_isHilbertian_real : ¬ IsHilbertian ℝ := by
  classical
  intro h
  let q : ℝ[X] := X ^ 2 + 1
  let a : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) q
  let p : (RatFunc ℝ)[X] := X ^ 2 - C a
  have hq : Irreducible q := Polynomial.irreducible_X_sq_add_one ℝ
  have ha : ¬ IsSquare a := fun hs ↦
    hq.not_isSquare ((IsIntegrallyClosed.isSquare_algebraMap_iff (RatFunc ℝ)).mp hs)
  have hp : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
    ha ⟨b, by rw [← sq, hb]⟩
  obtain ⟨t, ht⟩ := isHilbertian_iff.mp h {p} (by
    simpa only [Finset.mem_singleton, forall_eq] using
      (⟨hp, hp.separable⟩ : Irreducible p ∧ p.Separable))
  have htirr : Irreducible (RationalSpecialization.specialize t p) :=
    ((RationalSpecialization.mem_hilbertSet.mp ht) p (by simp)).2.2
  have hpmap : (X ^ 2 - C q).map (algebraMap ℝ[X] (RatFunc ℝ)) = p := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, a, p]
  have hspec : RationalSpecialization.specialize t p = X ^ 2 - C (t ^ 2 + 1) := by
    rw [← hpmap, RationalSpecialization.specialize_map_algebraMap]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coe_evalRingHom,
      q, eval_add, eval_pow, eval_X, eval_one]
  rw [hspec] at htirr
  exact (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mp htirr _
    (Real.sq_sqrt (by positivity))

end TauCeti
