/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Reflection
public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial

/-!
# The four boundary problems for Lamé's equation on `[0, K]`

For a real modulus `k` with `k ^ 2 < 1`, real `ν` and `K = legendreK k`, the coefficient
`Q = lamePotential ν k` of Lamé's equation `w'' + (h + Q) w = 0` is even and `2K`-periodic. The
eigenvalues `a^m_ν`, `b^m_ν` of Lamé's equation are defined (DLMF Table 29.3.2) by the four
separated boundary problems on `[0, K]`, as the roots `h` of

* `w_I' (K; h) = 0` (`w'(0) = 0`, `w'(K) = 0`; the eigenvalues `a^{2m}_ν`),
* `w_I (K; h) = 0` (`w'(0) = 0`, `w(K) = 0`; the eigenvalues `b^{2m+1}_ν`),
* `w_II' (K; h) = 0` (`w(0) = 0`, `w'(K) = 0`; the eigenvalues `a^{2m+1}_ν`),
* `w_II (K; h) = 0` (`w(0) = 0`, `w(K) = 0`; the eigenvalues `b^{2m+2}_ν`),

where `w_I = hillWI Q h` and `w_II = hillWII Q h` are the basic solutions. This file identifies
each root set with the set of `h` for which Lamé's equation has a nonzero solution on `ℝ` of the
parity and period listed in DLMF Table 29.3.2: even of period `2K`, even of antiperiod `2K`, odd
of antiperiod `2K`, and odd of period `2K` respectively. In the forward direction the solution is
the basic solution itself, so each eigenfunction on `[0, K]` extends to a solution on `ℝ` of the
stated parity and period; conversely every such solution belongs to the corresponding family.

## Main results

* `TauCeti.deriv_hillWI_lamePotential_eq_zero_iff`
* `TauCeti.hillWI_lamePotential_eq_zero_iff`
* `TauCeti.deriv_hillWII_lamePotential_eq_zero_iff`
* `TauCeti.hillWII_lamePotential_eq_zero_iff`

These are the Lamé cases of the corresponding facts for an even periodic potential in
`TauCeti.Analysis.ODE.Hill.Reflection`.

A Lamé polynomial `sn^s cn^c dn^d P(sn²)` of order `n` is even or odd according to `s` and has
period or antiperiod `2K` according to whether `s = c`, so it is an eigenfunction of one of the four
problems, according to its factors `sn` and `cn` (DLMF Table 29.12.1):

* `TauCeti.IsLamePolynomial.deriv_hillWI_lamePotential_eq_zero`: types `u` and `d`;
* `TauCeti.IsLamePolynomial.hillWI_lamePotential_eq_zero`: types `c` and `cd`;
* `TauCeti.IsLamePolynomial.deriv_hillWII_lamePotential_eq_zero`: types `s` and `sd`;
* `TauCeti.IsLamePolynomial.hillWII_lamePotential_eq_zero`: types `sc` and `scd`.

## References

* NIST *Digital Library of Mathematical Functions*, §29.3(i), Tables 29.3.1–29.3.2,
  <https://dlmf.nist.gov/29.3>.
* NIST *Digital Library of Mathematical Functions*, §29.12(i), Table 29.12.1,
  <https://dlmf.nist.gov/29.12>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §§23.2 and 23.5.
-/

public section

namespace TauCeti

open Polynomial
open TauCeti.Real (legendreK)

variable {k : ℝ}

/-- **Lamé functions of period `2K`, even.** For `k ^ 2 < 1`, `w_I' (K; h) = 0` if and only if
Lamé's equation with eigenvalue `h` has a nonzero even solution of period `2K`. The first condition
is the boundary problem whose eigenvalues are the `a^{2m}_ν` of DLMF Table 29.3.2. -/
theorem deriv_hillWI_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    deriv (hillWI (lamePotential ν k) h) (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Even w ∧
        Function.Periodic w (2 * legendreK k) :=
  deriv_hillWI_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-- **Lamé functions of antiperiod `2K`, even.** For `k ^ 2 < 1`, `w_I (K; h) = 0` if and only if
Lamé's equation with eigenvalue `h` has a nonzero even solution of antiperiod `2K`. The first
condition is the boundary problem whose eigenvalues are the `b^{2m+1}_ν` of DLMF Table 29.3.2. -/
theorem hillWI_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    hillWI (lamePotential ν k) h (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Even w ∧
        Function.Antiperiodic w (2 * legendreK k) :=
  hillWI_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-- **Lamé functions of antiperiod `2K`, odd.** For `k ^ 2 < 1`, `w_II' (K; h) = 0` if and only
if Lamé's equation with eigenvalue `h` has a nonzero odd solution of antiperiod `2K`. The first
condition is the boundary problem whose eigenvalues are the `a^{2m+1}_ν` of DLMF Table 29.3.2. -/
theorem deriv_hillWII_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    deriv (hillWII (lamePotential ν k) h) (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Odd w ∧
        Function.Antiperiodic w (2 * legendreK k) :=
  deriv_hillWII_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-- **Lamé functions of period `2K`, odd.** For `k ^ 2 < 1`, `w_II (K; h) = 0` if and only if
Lamé's equation with eigenvalue `h` has a nonzero odd solution of period `2K`. The first condition
is the boundary problem whose eigenvalues are the `b^{2m+2}_ν` of DLMF Table 29.3.2. -/
theorem hillWII_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    hillWII (lamePotential ν k) h (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Odd w ∧
        Function.Periodic w (2 * legendreK k) :=
  hillWII_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-! ### Lamé polynomials as eigenfunctions of the boundary problems -/

namespace IsLamePolynomial

variable {n : ℕ} {h : ℝ} {d : Bool} {P : ℝ[X]}

/-- **Lamé polynomials of types `u` and `d`.** For `k² < 1`, the eigenvalue `h` of a Lamé
polynomial `dn^d P(sn²)` of order `n` is a root of `w_I' (K; ·)`, the boundary problem
`w'(0) = 0`, `w'(K) = 0` of the eigenvalues `a^{2m}_n` (DLMF Table 29.12.1). -/
theorem deriv_hillWI_lamePotential_eq_zero (hk : k ^ 2 < 1)
    (hP : IsLamePolynomial n k h false false d P) :
    deriv (hillWI (lamePotential n k) h) (legendreK k) = 0 :=
  (deriv_hillWI_lamePotential_eq_zero_iff hk n h).2
    ⟨_, hP.isHillSolution, ofReal_lameTypeFactor_mul_eval_ne_zero hk hP.ne_zero,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_neg]; simp,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_add_two_mul_legendreK hk]; simp⟩

/-- **Lamé polynomials of types `c` and `cd`.** For `k² < 1`, the eigenvalue `h` of a Lamé
polynomial `cn dn^d P(sn²)` of order `n` is a root of `w_I (K; ·)`, the boundary problem
`w'(0) = 0`, `w(K) = 0` of the eigenvalues `b^{2m+1}_n` (DLMF Table 29.12.1). -/
theorem hillWI_lamePotential_eq_zero (hk : k ^ 2 < 1)
    (hP : IsLamePolynomial n k h false true d P) :
    hillWI (lamePotential n k) h (legendreK k) = 0 :=
  (hillWI_lamePotential_eq_zero_iff hk n h).2
    ⟨_, hP.isHillSolution, ofReal_lameTypeFactor_mul_eval_ne_zero hk hP.ne_zero,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_neg]; simp,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_add_two_mul_legendreK hk]; simp⟩

/-- **Lamé polynomials of types `s` and `sd`.** For `k² < 1`, the eigenvalue `h` of a Lamé
polynomial `sn dn^d P(sn²)` of order `n` is a root of `w_II' (K; ·)`, the boundary problem
`w(0) = 0`, `w'(K) = 0` of the eigenvalues `a^{2m+1}_n` (DLMF Table 29.12.1). -/
theorem deriv_hillWII_lamePotential_eq_zero (hk : k ^ 2 < 1)
    (hP : IsLamePolynomial n k h true false d P) :
    deriv (hillWII (lamePotential n k) h) (legendreK k) = 0 :=
  (deriv_hillWII_lamePotential_eq_zero_iff hk n h).2
    ⟨_, hP.isHillSolution, ofReal_lameTypeFactor_mul_eval_ne_zero hk hP.ne_zero,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_neg]; simp,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_add_two_mul_legendreK hk]; simp⟩

/-- **Lamé polynomials of types `sc` and `scd`.** For `k² < 1`, the eigenvalue `h` of a Lamé
polynomial `sn cn dn^d P(sn²)` of order `n` is a root of `w_II (K; ·)`, the boundary problem
`w(0) = 0`, `w(K) = 0` of the eigenvalues `b^{2m+2}_n` (DLMF Table 29.12.1). -/
theorem hillWII_lamePotential_eq_zero (hk : k ^ 2 < 1)
    (hP : IsLamePolynomial n k h true true d P) :
    hillWII (lamePotential n k) h (legendreK k) = 0 :=
  (hillWII_lamePotential_eq_zero_iff hk n h).2
    ⟨_, hP.isHillSolution, ofReal_lameTypeFactor_mul_eval_ne_zero hk hP.ne_zero,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_neg]; simp,
      fun z ↦ by dsimp only; rw [lameTypeFactor_mul_eval_add_two_mul_legendreK hk]; simp⟩

end IsLamePolynomial

end TauCeti
