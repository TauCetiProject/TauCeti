/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Jacobi
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Hypergeometric

/-!
# The matrix elements `𝔓^ℓ_{m'm}(cosh t)` as Jacobi polynomials

When the degree `τ` exceeds the row weight `m' = n + k` (`k ∈ ℕ`) by a natural number `j`, the
Gauss series in the `tanh²` form of `𝔓^τ_{m'n}(cosh t)`
(`TauCeti.SU11.boostMatrixElement_eq_hypergeometric`) terminates, and the matrix element is a
Jacobi polynomial in `cosh t`:

`𝔓^τ_{m'n}(cosh t) = sinh^k(t/2) cosh^{2n+k}(t/2) P_j^{(k, 2n+k)}(cosh t)`,

with `P_j^{(α,β)} = Polynomial.jacobi α β j` and `k = m' − n`, `2n + k = m' + n`. At integral and
half-integral degree `ℓ`, with weights `m, m' ∈ ℓ + ℤ` such that `|m| ≤ m' ≤ ℓ`, all three
of `m' − m`, `m' + m` and `ℓ − m'` are natural numbers, and this is the Jacobi form
`𝔓^ℓ_{m'm}(cosh t) = sinh^{m'−m}(t/2) cosh^{m'+m}(t/2) P^{(m'−m, m'+m)}_{ℓ−m'}(cosh t)`
of Vilenkin and Klimyk. These are the matrix elements of the finite-dimensional representations
of `SU(1,1)` contained in the principal series.

## Main results

* `TauCeti.SU11.boostMatrixElement_eq_jacobi`: the Jacobi form whenever `τ − m'` is a natural
  number, for every real `n` and natural `k`.
* `TauCeti.SU11.boostMatrixElement_div_two_eq_jacobi`: the Jacobi form at integral and
  half-integral degree, `𝔓^ℓ_{m'm}` with `m' − m = p`, `m' + m = q` and `ℓ − m' = j` natural.

## Implementation notes

The terminating Gauss series `F(−j, −j − (2n + k); k + 1; tanh²(t/2))` of the `tanh²` form is
matched with the hypergeometric form of the Jacobi polynomial
(`Polynomial.eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric`) at `u = sinh²(t/2)`, where
`1 + 2u = cosh t`, `1 + u = cosh²(t/2)` and `u / (1 + u) = tanh²(t/2)`. The Pochhammer prefactors
agree because `(j + 1)_k / k! = C(j + k, k) = (k + 1)_j / j!`.

The `tanh²` form used here follows `SFVK/SU11/MatrixElementSpecialFunctions.lean` of B. Braams,
`lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), and this file follows its approach of
reading off special-function forms of `𝔓^τ_{mn}` from it. lean-SFVK has no Jacobi-polynomial form
of the matrix elements; the proof here is independent.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.3 (4), p. 314, and §6.5.6, pp. 320–321.
* DLMF, *NIST Digital Library of Mathematical Functions*, 18.5.8.
-/

public section

noncomputable section

open Complex Polynomial
open scoped Nat

namespace TauCeti.SU11

/-- **The Jacobi form of `𝔓^τ_{mn}`.** If the degree `τ` exceeds the weight `m = n + k`
(`k ∈ ℕ`) by a natural number `j`, then
`𝔓^τ_{mn}(cosh t) = sinh^k(t/2) cosh^{2n+k}(t/2) P_j^{(k, 2n+k)}(cosh t)`, with the Jacobi
polynomial `P_j^{(α,β)} = Polynomial.jacobi α β j` and the principal power of `cosh(t/2) > 0`. -/
theorem boostMatrixElement_eq_jacobi {τ : ℂ} {n : ℝ} {k j : ℕ} (hj : τ - (n + k : ℝ) = j)
    (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      (Real.sinh (t / 2) : ℂ) ^ k * (Real.cosh (t / 2) : ℂ) ^ ((2 * n + k : ℝ) : ℂ) *
        (jacobi (k : ℂ) ((2 * n + k : ℝ) : ℂ) j).eval (Real.cosh t : ℂ) := by
  set s : ℂ := ((Real.sinh (t / 2) : ℝ) : ℂ)
  set c : ℂ := ((Real.cosh (t / 2) : ℝ) : ℂ)
  set β : ℂ := ((2 * n + k : ℝ) : ℂ)
  have hc : c ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have hcs : 1 + s ^ 2 = c ^ 2 := by
    simp only [s, c]
    exact_mod_cast (Real.cosh_sq' (t / 2)).symm
  have hx : (Real.cosh t : ℂ) = 1 + 2 * s ^ 2 := by
    simp only [s]
    exact_mod_cast Real.cosh_eq_one_add_two_mul_sinh_half_sq t
  have htanh : (Real.tanh (t / 2) : ℂ) = s / c := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div]
  -- the parameters of the terminating `tanh²` form
  have hτ : τ = (n + k : ℝ) + j := by rw [← hj]; ring
  have hpoch : τ - (n + k : ℝ) + 1 = (j : ℂ) + 1 := by rw [hj]
  have hF : ordinaryHypergeometric (-τ - n) (-τ + (n + k : ℝ)) ((k : ℂ) + 1) ((s / c) ^ 2) =
      ordinaryHypergeometric (-j : ℂ) (-j - β) ((k : ℂ) + 1) (s ^ 2 / (1 + s ^ 2)) := by
    rw [TauCeti.ordinaryHypergeometric_symm, hcs, div_pow]
    congr 1 <;> simp only [hτ, β] <;> push_cast <;> ring
  -- the power `c^{2τ} = c^β c^{k + 2j}`
  have hpow : c ^ (2 * τ) = c ^ β * c ^ (k + 2 * j) := by
    rw [← cpow_natCast, ← cpow_add _ _ hc]
    congr 1
    simp only [hτ, β]
    push_cast
    ring
  -- the Pochhammer prefactors: `(j + 1)_k / k! = C(j + k, k) = (k + 1)_j / j!`
  have hα : (ascPochhammer ℂ j).eval ((k : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one, ascPochhammer_nat_eq_natCast_ascFactorial]
    exact Nat.cast_ne_zero.2 (Nat.ascFactorial_pos _ _).ne'
  have hbin : (ascPochhammer ℂ k).eval ((j : ℂ) + 1) / k ! =
      (ascPochhammer ℂ j).eval ((k : ℂ) + 1) / j ! := by
    rw [← Nat.cast_add_one, ← Nat.cast_add_one, ascPochhammer_nat_eq_natCast_ascFactorial,
      ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.ascFactorial_eq_factorial_mul_choose, add_comm k j, ← Nat.choose_symm_add]
    push_cast
    field_simp
  -- the hypergeometric form of the Jacobi polynomial at `u = s²`
  rw [boostMatrixElement_eq_hypergeometric, hpoch, htanh, hF, hpow, hx,
    eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric _ _ _ _ hα (hcs ▸ pow_ne_zero 2 hc),
    hbin, hcs]
  generalize ordinaryHypergeometric (-j : ℂ) (-j - β) ((k : ℂ) + 1) (s ^ 2 / c ^ 2) = F
  rw [div_pow, pow_add, pow_mul]
  field_simp

/-- **The Jacobi form at integral and half-integral degree.** For natural `p`, `q`, `j`, the
matrix element `𝔓^ℓ_{m'm}(cosh t)` with `m' = (p + q)/2`, `m = (q − p)/2` and `ℓ = j + m'`,
so that `m' − m = p`, `m' + m = q` and `ℓ − m' = j`, is
`sinh^p(t/2) cosh^q(t/2) P_j^{(p, q)}(cosh t)`. These are exactly the weights `m, m' ∈ ℓ + ℤ`
with `|m| ≤ m' ≤ ℓ`. -/
theorem boostMatrixElement_div_two_eq_jacobi (p q j : ℕ) (t : ℝ) :
    boostMatrixElement ((j : ℂ) + (p + q) / 2) ((p + q : ℝ) / 2) ((q - p : ℝ) / 2) t =
      (Real.sinh (t / 2) : ℂ) ^ p * (Real.cosh (t / 2) : ℂ) ^ q *
        (jacobi (p : ℂ) (q : ℂ) j).eval (Real.cosh t : ℂ) := by
  have hm : ((p + q : ℝ) / 2) = (q - p : ℝ) / 2 + p := by ring
  have hj : (j : ℂ) + (p + q) / 2 - (((q - p : ℝ) / 2 + p : ℝ) : ℂ) = j := by
    push_cast
    ring
  have hβ : ((2 * ((q - p : ℝ) / 2) + p : ℝ) : ℂ) = (q : ℕ) := by
    push_cast
    ring
  rw [hm, boostMatrixElement_eq_jacobi hj, hβ, cpow_natCast]

end TauCeti.SU11
