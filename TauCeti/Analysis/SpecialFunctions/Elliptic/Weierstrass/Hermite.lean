/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Elliptic functions from the Weierstrass `ζ` function

The Weierstrass function `ζ` of a period pair `L` is meromorphic and quasi-periodic,
`ζ(z + l) = ζ(z) + η(l)` for `l` in the lattice `Λ`, as functions of `z`. Its derivatives of
order `j ≥ 1` are therefore `Λ`-periodic, and a combination

`z ↦ C + ∑_{u ∈ s} ∑_{j < n} c(u, j) ζ^{(j)}(z - u)`

changes under `z ↦ z + l` only by `η(l) ∑_{u ∈ s} c(u, 0)`. When the coefficients of the
undifferentiated terms add up to zero, the combination is an elliptic function. This is the
construction half of Hermite's decomposition of elliptic functions (Whittaker–Watson §20.52).

## Main results

* `PeriodPair.meromorphic_iteratedDeriv_weierstrassZeta`: the iterated derivatives of `ζ` are
  meromorphic.
* `PeriodPair.periodic_iteratedDeriv_weierstrassZeta`: for `j ≥ 1`, the `j`-th derivative of `ζ`
  is `Λ`-periodic.
* `PeriodPair.isEllipticFunction_add_sum_iteratedDeriv_weierstrassZeta`: a constant plus a
  combination of translates of `ζ` and its derivatives whose `ζ`-coefficients add up to zero is
  elliptic.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press (1927), §20.52, pp. 449–450.
* D. F. Lawden, *Elliptic Functions and Applications*, Springer (1989), §8.11, pp. 230–231,
  (8.11.4).
-/

public section

namespace PeriodPair

variable (L : PeriodPair)

/-- The iterated derivatives of the Weierstrass `ζ` function are meromorphic on `ℂ`. -/
theorem meromorphic_iteratedDeriv_weierstrassZeta (j : ℕ) :
    Meromorphic (iteratedDeriv j L.weierstrassZeta) := by
  rw [iteratedDeriv_eq_iterate]
  exact fun x ↦ (L.meromorphic_weierstrassZeta x).iterated_deriv

/-- For `j ≥ 1`, the `j`-th derivative of `ζ` is periodic under every lattice vector `l`: the
functions `ζ(· + l)` and `ζ + η(l)` agree, and the constant `η(l)` has vanishing derivatives. -/
theorem periodic_iteratedDeriv_weierstrassZeta {j : ℕ} (hj : 0 < j) (l : L.lattice) :
    (iteratedDeriv j L.weierstrassZeta).Periodic l := by
  intro z
  have h : (fun w ↦ L.weierstrassZeta (w + l)) = fun w ↦ L.quasiPeriod l + L.weierstrassZeta w := by
    ext w
    rw [weierstrassZeta_add_coe, add_comm]
  rw [← congrFun (iteratedDeriv_comp_add_const j L.weierstrassZeta (l : ℂ)) z, h,
    iteratedDeriv_const_add hj]

/-- **Elliptic functions from `ζ`**: for a constant `C`, a finite set `s` of points and
coefficients `c u j`, the function `z ↦ C + ∑_{u ∈ s} ∑_{j < n} c u j ζ^{(j)}(z - u)` is elliptic
when the coefficients of the undifferentiated terms add up to zero, `∑_{u ∈ s} c u 0 = 0`
(Whittaker–Watson §20.52; Lawden (8.11.4)). For `n = 0` it is the constant `C`. -/
theorem isEllipticFunction_add_sum_iteratedDeriv_weierstrassZeta (C : ℂ) (s : Finset ℂ) (n : ℕ)
    (c : ℂ → ℕ → ℂ) (hres : ∑ u ∈ s, c u 0 = 0) :
    L.IsEllipticFunction fun z ↦
      C + ∑ u ∈ s, ∑ j ∈ Finset.range n, c u j * iteratedDeriv j L.weierstrassZeta (z - u) := by
  refine ⟨fun x ↦ (MeromorphicAt.const C x).add (MeromorphicAt.fun_sum fun u _ ↦
    MeromorphicAt.fun_sum fun j _ ↦ (MeromorphicAt.const (c u j) x).mul
      (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2
        (L.meromorphic_iteratedDeriv_weierstrassZeta j _))), fun l hl z ↦ ?_⟩
  cases n with
  | zero => simp
  | succ k =>
    -- Only the terms with `j = 0` change, by `c u 0 η(l)`.
    have key (u : ℂ) :
        ∑ j ∈ Finset.range (k + 1), c u j * iteratedDeriv j L.weierstrassZeta (z + l - u) =
          ∑ j ∈ Finset.range (k + 1), c u j * iteratedDeriv j L.weierstrassZeta (z - u) +
            c u 0 * L.quasiPeriod ⟨l, hl⟩ := by
      have h0 := L.weierstrassZeta_add_coe (z - u) ⟨l, hl⟩
      have hj (j : ℕ) := L.periodic_iteratedDeriv_weierstrassZeta j.succ_pos ⟨l, hl⟩ (z - u)
      rw [Finset.sum_range_succ', Finset.sum_range_succ', add_sub_right_comm]
      simp only [iteratedDeriv_zero, h0, hj]
      ring
    simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, hres, zero_mul, add_zero]

end PeriodPair
