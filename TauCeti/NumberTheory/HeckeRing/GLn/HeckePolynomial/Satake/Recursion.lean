/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic

import Mathlib.Data.List.OfFn
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Staged Satake recursion and unnormalized factorization of the `GL_N` Hecke polynomial

In the pro-`p` Iwahori theory of `GL_N` over a non-archimedean local field with residue cardinality
`q`, evaluating an exponent `ℓ` on the partial Hecke sums `T_{r, j} x` (`0 ≤ r ≤ N`, `j ≥ 0`) of a
spherical vector `x` yields a family `a r j = ℓ (T_{r, j} x)` satisfying `a r 0 = w₀` (`r ≤ N`),
`a N (j + 1) = 0`, and the staged recursion
`q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j`.

Multiplying by `q ^ j.choose 2` avoids division and gives the integral staged Satake formula
`q ^ j.choose 2 • a r j = e_j(y_r, …, y_{N-1}) • w₀` over any commutative semiring `R` and
`R`-module `W`. At `r = 0`, when `a 0 j = t j • w₀` on a faithful vector `w₀` over a commutative
ring `R`, this factors `TauCeti.glnHeckePolynomial N q t` as `∏ i, (X - C (y i))` without choosing
a square root of `q`.

## Main results

* `TauCeti.pow_choose_two_smul_eq_esymm_smul_of_le`: staged formula through a fixed degree.
* `TauCeti.pow_choose_two_smul_eq_esymm_smul`: integral staged Satake formula over any commutative
  semiring and module.
* `TauCeti.pow_choose_two_smul_zero_eq_esymm_smul`: `r = 0` specialization via `Finset.univ`.
* `TauCeti.eq_esymm_div_pow_choose_two_smul`: semifield-level staged Satake formula from the
  hyperplane-count and shifted-eigenvalue equations.
* `TauCeti.glnHeckePolynomial_eq_prod_X_sub_C_of_satake_recursion`: factorization of
  `TauCeti.glnHeckePolynomial` directly from the staged recursion on a faithful vector.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I*, Compositio Math. **40**
  (1980), 387–406; I. G. Macdonald, *Spherical functions on a group of `p`-adic type* (1971).

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.IsExponent.apply_partialHecke`).
-/

public section

open Polynomial

namespace TauCeti

section Integral

variable {R W : Type*} [CommSemiring R] [AddCommGroup W] [Module R W] {N : ℕ}

/-- The staged Satake formula through degree `J`. Only the boundary values and recursions
through this degree are needed, so the operators may be specified only up to `J`. -/
theorem pow_choose_two_smul_eq_esymm_smul_of_le {J : ℕ}
    {q : R} {y : Fin N → R} {w₀ : W} {a : ℕ → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j < J, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ), j < J →
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    {r : ℕ} (hr : r ≤ N) {j : ℕ} (hj : j ≤ J) :
    q ^ j.choose 2 • a r j = Multiset.esymm ((List.ofFn y).drop r : Multiset R) j • w₀ := by
  induction hr using Nat.decreasingInduction generalizing j with
  | self =>
    cases j with
    | zero => simp [h0 N le_rfl, Multiset.esymm_zero]
    | succ j =>
      rw [hN j (Nat.lt_of_succ_le hj), smul_zero, Multiset.esymm_of_card_lt (by simp),
        zero_smul]
  | of_succ r hr ih =>
    cases j with
    | zero => simp [h0 r hr.le, Multiset.esymm_zero]
    | succ j =>
      have hch : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hstep : q ^ (j + 1).choose 2 • a r (j + 1) =
          (Multiset.esymm ((List.ofFn y).drop (r + 1) : Multiset R) (j + 1) +
            y ⟨r, hr⟩ * Multiset.esymm ((List.ofFn y).drop (r + 1) : Multiset R) j) • w₀ := by
        calc q ^ (j + 1).choose 2 • a r (j + 1)
            = q ^ (j + 1).choose 2 • a (r + 1) (j + 1) +
                q ^ j.choose 2 • (q ^ j • (a r (j + 1) - a (r + 1) (j + 1))) := by
              rw [hch, pow_add, smul_smul, smul_sub, add_sub_cancel]
          _ = q ^ (j + 1).choose 2 • a (r + 1) (j + 1) +
                y ⟨r, hr⟩ • (q ^ j.choose 2 • a (r + 1) j) := by
              rw [hrec ⟨r, hr⟩ j (Nat.lt_of_succ_le hj), smul_comm]
          _ = (Multiset.esymm ((List.ofFn y).drop (r + 1) : Multiset R) (j + 1) +
                y ⟨r, hr⟩ * Multiset.esymm ((List.ofFn y).drop (r + 1) : Multiset R) j) • w₀ := by
              rw [ih hj, ih (Nat.le_of_succ_le hj), smul_smul, add_smul]
      rw [hstep, List.drop_eq_getElem_cons (i := r) (by simpa using hr), List.getElem_ofFn,
        ← Multiset.cons_coe, Multiset.esymm_cons]

/-- **Integral staged Satake formula.** Let `a : ℕ → ℕ → W` satisfy `a r 0 = w₀` for `r ≤ N`,
`a N (j + 1) = 0`, and the staged hyperplane-eigenvalue recursion
`q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j` for `r : Fin N`. Then
`q ^ j.choose 2 • a r j = e_j(y_r, …, y_{N-1}) • w₀` for all `r ≤ N` and `j : ℕ`, with no
invertibility assumption on `q`. -/
theorem pow_choose_two_smul_eq_esymm_smul {q : R} {y : Fin N → R} {w₀ : W} {a : ℕ → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ),
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    {r : ℕ} (hr : r ≤ N) (j : ℕ) :
    q ^ j.choose 2 • a r j = Multiset.esymm ((List.ofFn y).drop r : Multiset R) j • w₀ :=
  pow_choose_two_smul_eq_esymm_smul_of_le h0 (fun k _ ↦ hN k)
    (fun r k _ ↦ hrec r k) hr (Nat.le_refl j)

/-- Specialization of `TauCeti.pow_choose_two_smul_eq_esymm_smul` at `r = 0`, expressed using
`(Finset.univ.val.map y).esymm j`. -/
theorem pow_choose_two_smul_zero_eq_esymm_smul {q : R} {y : Fin N → R} {w₀ : W} {a : ℕ → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ),
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    (j : ℕ) :
    q ^ j.choose 2 • a 0 j = (Finset.univ.val.map y).esymm j • w₀ := by
  have h := pow_choose_two_smul_eq_esymm_smul h0 hN hrec (Nat.zero_le N) j
  simpa only [List.drop_zero, Fin.univ_val_map] using h

end Integral

section Semifield

variable {K W : Type*} [Semifield K] [AddCommGroup W] [Module K W] {N : ℕ}

/-- **Semifield-level staged Satake formula.** From the residue-field hyperplane count
`q ^ r.rev.val • b r j = q ^ j • (a r (j + 1) - a (r + 1) (j + 1))` and the shifted exponent
eigenvalue equation `b r j = (y r / q ^ r.rev.val) • a (r + 1) j` for nonzero `q`, one recovers
`a r j = (e_j(y_r, …, y_{N-1}) / q ^ j.choose 2) • w₀` for all `r ≤ N` and `j : ℕ`. -/
theorem eq_esymm_div_pow_choose_two_smul {q : K} (hq : q ≠ 0) {y : Fin N → K} {w₀ : W}
    {a : ℕ → ℕ → W} {b : Fin N → ℕ → W}
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hcount : ∀ (r : Fin N) (j : ℕ),
      q ^ r.rev.val • b r j = q ^ j • (a r (j + 1) - a (r + 1) (j + 1)))
    (heig : ∀ (r : Fin N) (j : ℕ), b r j = (y r / q ^ r.rev.val) • a (r + 1) j)
    {r : ℕ} (hr : r ≤ N) (j : ℕ) :
    a r j = (Multiset.esymm ((List.ofFn y).drop r : Multiset K) j / q ^ j.choose 2) • w₀ := by
  have hrec (r : Fin N) (k : ℕ) :
      q ^ k • (a r (k + 1) - a (r + 1) (k + 1)) = y r • a (r + 1) k := by
    rw [← hcount r k, heig r k, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ hq)]
  have hint := pow_choose_two_smul_eq_esymm_smul h0 hN hrec hr j
  have hqpow : q ^ j.choose 2 ≠ 0 := pow_ne_zero _ hq
  calc
    a r j = (q ^ j.choose 2)⁻¹ • (q ^ j.choose 2 • a r j) := by
      rw [smul_smul, inv_mul_cancel₀ hqpow, one_smul]
    _ = (Multiset.esymm ((List.ofFn y).drop r : Multiset K) j / q ^ j.choose 2) • w₀ := by
      rw [hint, smul_smul, div_eq_inv_mul]

end Semifield

section HeckePolynomialModule

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {N : ℕ}

/-- The coefficients of a rank-`N` Hecke polynomial are determined by the staged Satake recursion
through degree `N`. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_of_bounded_satake_recursion {q : R} {y : Fin N → R}
    {t : Fin (N + 1) → R} {w₀ : W} {a : ℕ → ℕ → W}
    (hreg : ∀ r s : R, r • w₀ = s • w₀ → r = s)
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j < N, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ), j < N →
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    (ht : ∀ j : Fin (N + 1), a 0 j = t j • w₀) :
    glnHeckePolynomial N q t = ∏ i : Fin N, (X - C (y i)) := by
  refine glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun j ↦ hreg _ _ ?_
  rw [mul_smul, ← ht j]
  simpa only [List.drop_zero, Fin.univ_val_map] using
    pow_choose_two_smul_eq_esymm_smul_of_le h0 hN hrec (Nat.zero_le N)
      (Nat.le_of_lt_succ j.isLt)

/-- **Satake factorization from the staged recursion on a faithful vector.** If `a` satisfies the
staged Satake recursion with parameters `y`, `a 0 j = t j • w₀` for all `j : Fin (N + 1)`, and
scalar multiplication on `w₀` is injective, then `glnHeckePolynomial N q t = ∏ i, (X - C (y i))`. -/
theorem glnHeckePolynomial_eq_prod_X_sub_C_of_satake_recursion {q : R} {y : Fin N → R}
    {t : Fin (N + 1) → R} {w₀ : W} {a : ℕ → ℕ → W}
    (hreg : ∀ r s : R, r • w₀ = s • w₀ → r = s)
    (h0 : ∀ r ≤ N, a r 0 = w₀) (hN : ∀ j : ℕ, a N (j + 1) = 0)
    (hrec : ∀ (r : Fin N) (j : ℕ),
      q ^ j • (a r (j + 1) - a (r + 1) (j + 1)) = y r • a (r + 1) j)
    (ht : ∀ j : Fin (N + 1), a 0 j = t j • w₀) :
    glnHeckePolynomial N q t = ∏ i : Fin N, (X - C (y i)) := by
  refine glnHeckePolynomial_eq_prod_X_sub_C_of_pow_choose_two_mul fun j ↦ hreg _ _ ?_
  rw [mul_smul, ← ht j]
  exact pow_choose_two_smul_zero_eq_esymm_smul h0 hN hrec j

end HeckePolynomialModule

end TauCeti
