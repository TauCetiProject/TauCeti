/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import TauCeti.Analysis.MomentProblem.Haviland
import TauCeti.Analysis.MomentProblem.RichterTchakaloff
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The truncated moment problem on a compact set

Let `K ⊆ ℝᵈ` be compact, `m` a natural number and `L` a linear functional on the real
polynomials in `d` variables. The **truncated `K`-moment problem** (Schmüdgen, Theorems 17.3
and 17.6) is solved as follows: `L` is nonnegative on every polynomial of total degree at most
`m` that is nonnegative on `K` exactly when, on the polynomials of total degree at most `m`,
`L` is a positive combination of at most `C(m + d, d)` point evaluations at points of `K`.
This includes `K = ∅`, where both sides say that `L` vanishes on the polynomials of total degree
at most `m`, and `d = 0`. The classical statement is the case `m = 2n`.

The first step, a representing measure carried by `K`, holds for countably many variables.

## Main results

* `IsCompact.exists_measure_of_truncated_nonneg`: a functional nonnegative on the polynomials of
  total degree at most `m` that are nonnegative on the compact set `K` is, on these polynomials,
  integration against a measure carried by `K`.
* `IsCompact.truncated_nonneg_iff_exists_finset_sum_eval`: the solution of the truncated
  `K`-moment problem.

## Implementation notes

A polynomial of total degree at most `m` vanishing on `K` is killed by `L`, so `L` factors
through the restrictions of these polynomials to `K`. They form a subspace of `C(K, ℝ)`
containing the constants, which is adapted in the sense of `TauCeti.IsAdapted` because `K` is
compact. The representation theorem on adapted spaces,
`TauCeti.nonneg_iff_exists_measure_of_isAdapted`, gives a representing measure on `K`, and the
Richter–Tchakaloff theorem `MeasureTheory.Measure.exists_finset_integral_eq_sum` replaces it by
at most `C(m + d, d)` atoms, the dimension `TauCeti.finrank_restrictTotalDegree` of the
polynomials of total degree at most `m`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorems 17.3 and 17.6 (pp. 418–419).
-/

public section

open MeasureTheory MvPolynomial Module TauCeti

namespace IsCompact

variable {ι : Type*}

/-- **Representing measures for the truncated `K`-moment problem** (Schmüdgen, Theorem 17.3).
Let `ι` be countable, `K ⊆ ℝ^ι` compact and `L` a linear functional on the real polynomials in
the variables `ι` that is nonnegative on every polynomial of total degree at most `m` that is
nonnegative on `K`. Then some measure `μ` carried by `K` makes every polynomial `p` of total
degree at most `m` integrable with `∫ p dμ = L p`. -/
theorem exists_measure_of_truncated_nonneg [Countable ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (m : ℕ)
    (hL : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) :
    ∃ μ : Measure (ι → ℝ), μ Kᶜ = 0 ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m →
      Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨μ, hμK, hμ⟩ := hK.isClosed.exists_measure_of_isAdapted (restrictTotalDegree ι ℝ m)
    (isAdapted_of_one_mem ⟨1, (mem_restrictTotalDegree ι _ _).2 (by simp), map_one
      (toContinuousMapOnAlgHom K)⟩) L (fun p hp ↦ hL p ((mem_restrictTotalDegree ι _ _).1 hp))
  exact ⟨μ, hμK, fun p hp ↦ hμ p ((mem_restrictTotalDegree ι _ _).2 hp)⟩

/-- **The truncated `K`-moment problem** (Schmüdgen, Theorems 17.3 and 17.6). For a compact set
`K ⊆ ℝᵈ`, a linear functional `L` on the real polynomials is nonnegative on every polynomial of
total degree at most `m` that is nonnegative on `K` exactly when there are at most
`C(m + d, d)` points `x ∈ K` and weights `w x > 0` with `L p = ∑ₓ w x p(x)` for every polynomial
`p` of total degree at most `m`. -/
theorem truncated_nonneg_iff_exists_finset_sum_eval [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (m : ℕ) :
    (∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) ↔
      ∃ s : Finset (ι → ℝ), (s : Set (ι → ℝ)) ⊆ K ∧
        s.card ≤ (m + Fintype.card ι).choose (Fintype.card ι) ∧
        ∃ w : (ι → ℝ) → ℝ, (∀ x ∈ s, 0 < w x) ∧
          ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → L p = ∑ x ∈ s, w x * eval x p := by
  refine ⟨fun hL ↦ ?_, ?_⟩
  swap
  · rintro ⟨s, hsK, -, w, hw, hLw⟩ p hp hpK
    exact (hLw p hp).symm ▸ Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx).le (hpK x (hsK hx))
  obtain ⟨μ, hμK, hμ⟩ := hK.exists_measure_of_truncated_nonneg L m hL
  -- Richter–Tchakaloff for the polynomial functions of total degree at most `m`.
  set P := restrictTotalDegree ι ℝ m
  set ev := evalₗ ℝ ι
  have hev (p : MvPolynomial ι ℝ) : ev p = fun x ↦ eval x p := rfl
  obtain ⟨s, hsK, hcard, w, hw, hint⟩ := μ.exists_finset_integral_eq_sum (P.map ev)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact hev p ▸ (hμ p ((mem_restrictTotalDegree ι _ _).1 hp)).1) hμK
  refine ⟨s, hsK, ?_, w, hw, fun p hp ↦ ?_⟩
  · calc s.card ≤ finrank ℝ (P.map ev) := hcard
      _ ≤ finrank ℝ P := Submodule.finrank_map_le ev P
      _ = _ := finrank_restrictTotalDegree ι ℝ m
  · simpa [hev, (hμ p hp).2] using hint _ ⟨p, (mem_restrictTotalDegree ι _ _).2 hp, rfl⟩

end IsCompact
