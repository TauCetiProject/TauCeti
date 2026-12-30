/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.NumberTheory.ArithmeticStatistics.Cubic.StrongDivisibility
import TauCeti.NumberTheory.GeometricSieve.Ekedahl

/-!
# The geometric sieve for maximal binary cubics

In the large-prime tail for irreducible cubic forms, one counts forms divisible
by `p` by dividing all coefficients by `p`. For the other forms nonmaximal at `p`,
one switches to overrings of index `p`. Among forms maximal at `p`, divisibility
of the discriminant by `p²` is always strong. The quantitative Ekedahl sieve bounds
their number in any bounded coefficient region dilated by `X ^ (1/4)`.

This counts integral forms, with each form counted once even if several primes
qualify. Passing to orbit counts also requires control of the cusp.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, Theorem 3.3 and Lemma 3.6.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and
  second order terms*, §8.2, Proposition 29 (the separation of the nonmaximal part).
-/

public section

open MvPolynomial
open scoped Pointwise

namespace TauCeti.Cubic

/-- A uniform bound for integral binary cubics whose discriminant is divisible by
`p²` for some prime above `M` at which the form passes the Davenport–Heilbronn test. -/
theorem exists_ncard_exists_prime_mem_davenportHeilbronnSet_sq_dvd_discr_le
    {B : Set (Fin 4 → ℝ)} (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X M : ℝ, 1 ≤ X → 1 < M →
      ({P : Cubic ℤ | ![(P.a : ℝ), P.b, P.c, P.d] ∈ X ^ (1 / 4 : ℝ) • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ P ∈ davenportHeilbronnSet p ∧
          (p : ℤ) ^ 2 ∣ P.discr}.ncard : ℝ) ≤
        C * (X / (M * Real.log M) + X ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := GeometricSieve.exists_ncard_exists_prime_stronglyDvdAt_le_of_isRelPrime
    (discrPoly ℤ) (Fin.last 3) (by
      rw [map_discrPoly]
      exact isRelPrime_discrPoly_pderiv (by norm_num) (by norm_num)) hB
  refine ⟨C, hC, fun X M hX hM ↦ ?_⟩
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hs := h (X ^ (1 / 4 : ℝ)) M (Real.one_le_rpow hX (by norm_num)) hM
  rw [Fintype.card_fin, ← Real.rpow_mul_natCast hX0, ← Real.rpow_mul hX0] at hs
  norm_num at hs
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn
    (fun P : Cubic ℤ ↦ ![P.a, P.b, P.c, P.d]) ?_ ?_ ?_)).trans hs
  · rintro P ⟨hP, p, hp, hMp, hmax, hd⟩
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨?_, p, hp, hMp, ?_⟩
    · have he : (fun i ↦ (![P.a, P.b, P.c, P.d] i : ℝ)) = ![(P.a : ℝ), P.b, P.c, P.d] :=
        (FinVec.map_eq (fun x : ℤ ↦ (x : ℝ)) ![P.a, P.b, P.c, P.d]).symm
      rwa [he]
    · refine Or.resolve_right (dvd_eval_iff_stronglyDvdAt_or_weaklyDvdAt.mp ?_)
        (fun hw ↦ notMem_davenportHeilbronnSet_of_weaklyDvdAt_discrPoly hw hmax)
      simpa using hd
  · intro P _ Q _ he
    exact Cubic.ext (congrFun he 0) (congrFun he 1) (congrFun he 2) (congrFun he 3)
  · exact (hB.smul₀ _).finite_setOf_intCast_mem.subset fun _ ha ↦ ha.1

end TauCeti.Cubic
