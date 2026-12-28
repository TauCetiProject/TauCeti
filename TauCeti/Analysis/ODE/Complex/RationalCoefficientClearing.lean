/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.MeromorphicBasis
public import TauCeti.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Rational coefficients and polynomial coefficients for meromorphic solution bases

This file is the standalone denominator-clearing step (0.6b-2a) of Layer 0.6 of
`ConformalMappingPartII`.  It does **not** import the 0.6a/0.6b-1 pole-clearing files and is
independent of them.

Let `K = algebraicClosure ℚ ℂ` and let `a : Fin (n+1) → RatFunc K` be rational coefficients
modelling `ℚ̄(x)`.  Write `den_i = RatFunc.denom (a i)`, `num_i = RatFunc.num (a i)`,
`D = ∏ i, den_i` and `p_i = num_i * ∏_{j≠i} den_j`.  On the punctured neighbourhood of `α`
where `D` does not vanish, the rational equation `∑ a_i(z) y⁽ⁱ⁾ = 0` is equivalent to the
polynomial-coefficient equation `∑ p_i(z) y⁽ⁱ⁾ = 0` (multiplication/division by `D(z) ≠ 0`).
Consequently the `HasMeromorphicSolutionBasisAt` condition for the rational coefficients is
equivalent to the polynomial-coefficient condition of main
`hasMeromorphicSolutionBasisAt_ofPolynomial_iff`.

## Main results

* `TauCeti.commonDenominator`, `TauCeti.commonNumerator`;
* `TauCeti.ratCoeff`, `TauCeti.ratCoeff_meromorphicAt`;
* `TauCeti.ratCoeff_mul_commonDenominator_eq_at`;
* `TauCeti.rational_basis_iff_polynomial_basis`: the rational/polynomial basis-condition
  equivalence.

## Remaining (0.6b-2)

The final `q(p(x))` clearing for rational-coefficient equations composes this equivalence with
0.6a/0.6b-1 once those PRs are merged; the full equation-level clearing is not in this file.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), p. 636, Corollary 2.0.5.
-/

public noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped Topology

namespace TauCeti

open meromorphicGerms

/-- The field of algebraic numbers inside `ℂ`, used to model `ℚ̄`. -/
abbrev Qbar : Type := algebraicClosure ℚ ℂ

/-- The rational function `p`, evaluated as `num(z)/den(z)` (totalized to `0` at poles).
This is the local meromorphic coefficient function used in the equation. -/
noncomputable def ratCoeff (p : RatFunc Qbar) (z : ℂ) : ℂ :=
  Polynomial.aeval z (RatFunc.num p) / Polynomial.aeval z (RatFunc.denom p)

/-- A common denominator for a finite family of rational coefficients. -/
noncomputable def commonDenominator (a : Fin (n + 1) → RatFunc Qbar) : Qbar[X] :=
  ∏ i, RatFunc.denom (a i)

/-- The polynomial coefficient obtained by multiplying `a_i` by the common denominator. -/
noncomputable def commonNumerator (a : Fin (n + 1) → RatFunc Qbar) (i : Fin (n + 1)) : Qbar[X] :=
  RatFunc.num (a i) * ∏ j ∈ Finset.univ.erase i, RatFunc.denom (a j)

/-- The common denominator is a nonzero polynomial. -/
theorem commonDenominator_ne_zero (a : Fin (n + 1) → RatFunc Qbar) :
    commonDenominator a ≠ 0 := by
  unfold commonDenominator
  exact Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (a i)

/-- A rational coefficient function is meromorphic at every point (`num/den` of analytic
polynomials; the totalized value at a pole is irrelevant for meromorphy). -/
theorem ratCoeff_meromorphicAt (p : RatFunc Qbar) (α : ℂ) :
    MeromorphicAt (ratCoeff p) α := by
  have hnum : MeromorphicAt
      (fun z : ℂ => Polynomial.aeval z (RatFunc.num p)) α :=
    by
      have hfun : (fun z : ℂ => Polynomial.aeval z (RatFunc.num p)) =
          fun z => ((RatFunc.num p).map (algebraMap Qbar ℂ)).eval z := by
        funext z
        simp [Polynomial.eval_map, Polynomial.aeval_def]
      rw [hfun]
      exact ((Polynomial.differentiable _).analyticAt α).meromorphicAt
  have hden : MeromorphicAt
      (fun z : ℂ => Polynomial.aeval z (RatFunc.denom p)) α :=
    by
      have hfun : (fun z : ℂ => Polynomial.aeval z (RatFunc.denom p)) =
          fun z => ((RatFunc.denom p).map (algebraMap Qbar ℂ)).eval z := by
        funext z
        simp [Polynomial.eval_map, Polynomial.aeval_def]
      rw [hfun]
      exact ((Polynomial.differentiable _).analyticAt α).meromorphicAt
  change MeromorphicAt (fun z : ℂ => Polynomial.aeval z (RatFunc.num p) /
    Polynomial.aeval z (RatFunc.denom p)) α
  exact hnum.div hden

/-- `aeval` commutes with finite products. -/
private theorem aeval_finset_prod {ι : Type*} (s : Finset ι) (g : ι → Qbar[X]) (z : ℂ) :
    Polynomial.aeval z (∏ i ∈ s, g i) = ∏ i ∈ s, Polynomial.aeval z (g i) := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_finsetProd]

/-- A nonzero polynomial over `Qbar` is nonzero eventually on the punctured neighbourhood of
`α` (its roots are finite). -/
theorem eventually_aeval_ne_zero_of_ne_zero {P : Qbar[X]} (hP : P ≠ 0) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, Polynomial.aeval z P ≠ 0 := by
  let Pc : ℂ[X] := P.map (algebraMap Qbar ℂ)
  have hPc : Pc ≠ 0 := by
    intro h
    apply hP
    apply Polynomial.map_injective (algebraMap Qbar ℂ) (algebraMap Qbar ℂ).injective
    simpa [Pc] using h
  have hfin : Set.Finite {z : ℂ | Polynomial.IsRoot Pc z} :=
    Polynomial.finite_setOfPred_isRoot hPc
  have hfin' : Set.Finite ({z : ℂ | Polynomial.IsRoot Pc z} \ {α}) :=
    hfin.subset Set.sdiff_subset
  have hclosed : IsClosed ({z : ℂ | Polynomial.IsRoot Pc z} \ {α}) := hfin'.isClosed
  have hnot : α ∉ ({z : ℂ | Polynomial.IsRoot Pc z} \ {α}) := by simp
  have hopen : ∀ᶠ z in 𝓝 α, z ∉ ({z : ℂ | Polynomial.IsRoot Pc z} \ {α}) :=
    hclosed.isOpen_compl.mem_nhds hnot
  have hopen' : ∀ᶠ z in 𝓝[≠] α, z ∉ ({z : ℂ | Polynomial.IsRoot Pc z} \ {α}) :=
    hopen.filter_mono nhdsWithin_le_nhds
  filter_upwards [hopen', self_mem_nhdsWithin] with z hz hzne
  intro h0
  apply hz
  refine ⟨?_, hzne⟩
  change Polynomial.IsRoot Pc z
  simpa [Pc, Polynomial.eval_map, Polynomial.aeval_def, Polynomial.IsRoot] using h0

/-- On the punctured neighbourhood where the common denominator `D` does not vanish,
`D(z) * a_i(z) = p_i(z)`. -/
theorem ratCoeff_mul_commonDenominator_eq_at (a : Fin (n + 1) → RatFunc Qbar)
    (i : Fin (n + 1)) {z : ℂ}
    (hz : Polynomial.aeval z (commonDenominator a) ≠ 0) :
    Polynomial.aeval z (commonDenominator a) * ratCoeff (a i) z =
      Polynomial.aeval z (commonNumerator a i) := by
  let den := fun j : Fin (n + 1) => RatFunc.denom (a j)
  let num := fun j : Fin (n + 1) => RatFunc.num (a j)
  have hDfactor : Polynomial.aeval z (commonDenominator a) =
      Polynomial.aeval z (den i) * Polynomial.aeval z (∏ j ∈ Finset.univ.erase i, den j) := by
    rw [commonDenominator, ← Finset.mul_prod_erase Finset.univ (fun j => den j)
      (Finset.mem_univ i), map_mul, aeval_finset_prod]
  have hden_i : Polynomial.aeval z (den i) ≠ 0 := by
    intro h0
    apply hz
    rw [hDfactor, h0, zero_mul]
  have hnum_prod : Polynomial.aeval z (commonNumerator a i) =
      Polynomial.aeval z (num i) * Polynomial.aeval z (∏ j ∈ Finset.univ.erase i, den j) := by
    change Polynomial.aeval z (RatFunc.num (a i) *
        ∏ j ∈ Finset.univ.erase i, den j) =
      Polynomial.aeval z (num i) * Polynomial.aeval z (∏ j ∈ Finset.univ.erase i, den j)
    rw [map_mul]
  rw [hDfactor, hnum_prod]
  simp only [ratCoeff, num, den]
  have hden_i' : Polynomial.aeval z (RatFunc.denom (a i)) ≠ 0 := by
    simpa [den] using hden_i
  field_simp [hden_i']

/-- The rational coefficient functions packaged as meromorphic germs at `α`. -/
noncomputable def rationalCoeffs (a : Fin (n + 1) → RatFunc Qbar) (α : ℂ) :
    Fin (n + 1) → meromorphicGerms ℂ α :=
  fun i => mk (ratCoeff (a i)) (ratCoeff_meromorphicAt (a i) α)

/-- **0.6b-2a: rational/polynomial coefficient basis equivalence.**  For rational coefficients
`a : Fin (n+1) → RatFunc Qbar`, their `HasMeromorphicSolutionBasisAt` condition is equivalent
to the polynomial-coefficient condition for the cleared coefficients
`p_i = num_i ∏_{j≠i} den_j`. -/
theorem rational_basis_iff_polynomial_basis (a : Fin (n + 1) → RatFunc Qbar) (α : ℂ) :
    HasMeromorphicSolutionBasisAt (rationalCoeffs a α) ↔
      HasMeromorphicSolutionBasisAt (fun i => ofPolynomial Qbar α (commonNumerator a i)) := by
  have hD : commonDenominator a ≠ 0 := commonDenominator_ne_zero a
  have hDeq : ∀ᶠ z in 𝓝[≠] α, Polynomial.aeval z (commonDenominator a) ≠ 0 :=
    eventually_aeval_ne_zero_of_ne_zero hD α
  change HasMeromorphicSolutionBasisAt
      (fun i => mk (ratCoeff (a i)) (ratCoeff_meromorphicAt (a i) α)) ↔
    HasMeromorphicSolutionBasisAt (fun i => ofPolynomial Qbar α (commonNumerator a i))
  rw [hasMeromorphicSolutionBasisAt_mk_iff (fun i => ratCoeff_meromorphicAt (a i) α),
    hasMeromorphicSolutionBasisAt_ofPolynomial_iff (k := Qbar) (p := commonNumerator a) (α := α)]
  have hEq : ∀ (f : Fin n → ℂ → ℂ),
      (∀ j, ∀ᶠ z in 𝓝[≠] α,
        ∑ i, ratCoeff (a i) z * iteratedDeriv i (f j) z = 0) ↔
      (∀ j, ∀ᶠ z in 𝓝[≠] α,
        ∑ i, Polynomial.aeval z (commonNumerator a i) * iteratedDeriv i (f j) z = 0) := by
    intro f
    have hDsum : ∀ (j : Fin n), ∀ᶠ z in 𝓝[≠] α,
        Polynomial.aeval z (commonDenominator a) *
          (∑ i, ratCoeff (a i) z * iteratedDeriv i (f j) z) =
        ∑ i, Polynomial.aeval z (commonNumerator a i) * iteratedDeriv i (f j) z := by
      intro j
      filter_upwards [hDeq] with z hz
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ratCoeff_mul_commonDenominator_eq_at a i hz]
    constructor
    · intro h j
      filter_upwards [h j, hDsum j, hDeq] with z hz hsum hDz
      rw [hz, mul_zero] at hsum
      exact hsum.symm
    · intro h j
      filter_upwards [h j, hDsum j, hDeq] with z hz hsum hDz
      have hmul : Polynomial.aeval z (commonDenominator a) *
          (∑ i, ratCoeff (a i) z * iteratedDeriv i (f j) z) = 0 := by
        rw [hsum, hz]
      exact (mul_eq_zero.mp hmul).resolve_left hDz
  constructor
  · rintro ⟨f, hf, hli, hsol⟩
    exact ⟨f, hf, hli, (hEq f).mp hsol⟩
  · rintro ⟨f, hf, hli, hsol⟩
    exact ⟨f, hf, hli, (hEq f).mpr hsol⟩

end TauCeti
