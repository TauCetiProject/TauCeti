/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialIdentity.StandardPolynomial
import TauCeti.Data.Matrix.ListProd
import TauCeti.RingTheory.PolynomialIdentity.AmitsurLevitzki

/-!
# The multilinear identities of degree four of `2 × 2` matrices

The `2 × 2` matrices over a commutative ring satisfy the standard polynomial `S₄` and no nonzero
polynomial of smaller degree. We show that `S₄` is the only multilinear identity of degree four up
to a scalar: the multilinear polynomials `∑_σ α(σ) x_{σ 0} x_{σ 1} x_{σ 2} x_{σ 3}` which are
identities of the `2 × 2` matrices over a commutative ring `R` form a free `R`-module of rank one
with basis `S₄`. Over a field they form a line, in every characteristic.

It is enough that `α` changes sign when two consecutive letters of a word are exchanged. For
the first two and the last two letters, substitute the matrix units `e₀₀, e₀₀, e₀₁, e₁₁` and
`e₀₀, e₀₁, e₁₁, e₁₁`, and for the middle two letters `e₀₁, e₁₁, e₁₁, e₁₀`. Each list repeats one
matrix unit in the two positions in question. Apart from exchanging the two equal units, no other
order of the list has a nonzero entry at the end points of the path.

The path argument is adapted from the proof of the staircase lemma,
`TauCeti.algebraMap_eq_zero_of_isPolynomialIdentity_multilinearPolynomial` in
`TauCeti.RingTheory.PolynomialIdentity.Minimality`. There the matrix units along a path isolate the
coefficient of a single permutation; here two permutations survive, and the sum of their
coefficients vanishes.
-/

public section

open Equiv FreeAlgebra

namespace TauCeti

variable {R : Type*} [CommRing R] {α : Perm (Fin 4) → R}

/-- Let `p` be a path of length four in the two indices. Suppose that the matrix units along `p`,
taken in the order `ρ`, form a path with the same end points only if `ρ` is `1` or `s`, and that
`s` exchanges equal matrix units. Then the coefficients of a multilinear identity change sign under
right multiplication by `s`. -/
private theorem coeff_mul_eq_neg_of_path
    (h : (multilinearPolynomial α).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) R))
    (p : Fin 5 → Fin 2) (s : Perm (Fin 4)) (hs : s ≠ 1)
    (hps : ∀ i, p (s i).castSucc = p i.castSucc ∧ p (s i).succ = p i.succ)
    (hp : ∀ ρ : Perm (Fin 4), p (ρ 0).castSucc = p 0 → p (ρ 0).succ = p (ρ 1).castSucc →
      p (ρ 1).succ = p (ρ 2).castSucc → p (ρ 2).succ = p (ρ 3).castSucc → ρ = 1 ∨ ρ = s)
    (τ : Perm (Fin 4)) : α (τ * s) = -α τ := by
  let u (i : Fin 4) : Matrix (Fin 2) (Fin 2) R := Matrix.single (p i.castSucc) (p i.succ) 1
  have hu : (List.ofFn u).prod (p 0) (p (Fin.last 4)) = 1 :=
    (Matrix.prod_ofFn_single_path_apply p fun _ => (1 : R)).trans (by simp)
  have key : ∑ ρ, α (τ * ρ) * (List.ofFn fun i => u (ρ i)).prod (p 0) (p (Fin.last 4)) = 0 := by
    have h0 := h.lift_eq_zero fun j => u (τ.symm j)
    rw [lift_multilinearPolynomial, ← Equiv.sum_comp (Equiv.mulLeft τ)] at h0
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Equiv.coe_mulLeft, Perm.mul_apply, Equiv.symm_apply_apply] using
        congrFun₂ h0 (p 0) (p (Fin.last 4))
  rw [Fintype.sum_eq_add 1 s hs.symm] at key
  · have hus : (fun i => u (s i)) = u := funext fun i => by simp only [u, hps]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa only [hus, hu, mul_one, Perm.one_apply] using key
  · -- The word of any other permutation has no entry at the end points of `p`.
    rintro ρ ⟨hρ1, hρs⟩
    refine mul_eq_zero_of_right _ (of_not_not fun hprod => ?_)
    have hstep {i : ℕ} (hi : i + 1 < 4) := Matrix.col_eq_row_of_prod_ofFn_single_ne_zero
      (fun h0 => hprod (by rw [h0, Matrix.zero_apply])) hi
    refine (hp ρ ?_ (hstep (i := 0) (by omega)) (hstep (i := 1) (by omega))
      (hstep (i := 2) (by omega))).elim hρ1 hρs
    by_contra hrow
    exact hprod (by simp [u, List.ofFn_succ, Matrix.single_mul_apply_of_ne, Ne.symm hrow])

/-- The coefficients of a multilinear identity of degree four of the `2 × 2` matrices change sign
when two consecutive letters of a word are exchanged. -/
private theorem coeff_mul_swap_eq_neg
    (h : (multilinearPolynomial α).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) R))
    (i : Fin 3) (τ : Perm (Fin 4)) : α (τ * swap i.castSucc i.succ) = -α τ := by
  fin_cases i
  · exact coeff_mul_eq_neg_of_path h ![0, 0, 0, 1, 1] (swap 0 1) (by decide) (by decide)
      (by decide) τ
  · exact coeff_mul_eq_neg_of_path h ![0, 1, 1, 1, 0] (swap 1 2) (by decide) (by decide)
      (by decide) τ
  · exact coeff_mul_eq_neg_of_path h ![0, 0, 1, 1, 1] (swap 2 3) (by decide) (by decide)
      (by decide) τ

/-- The coefficients of a multilinear identity of degree four of the `2 × 2` matrices are the signs
up to a common factor. -/
private theorem coeff_eq_mul_sign
    (h : (multilinearPolynomial α).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) R))
    (σ : Perm (Fin 4)) : α σ = α 1 * ((Perm.sign σ : ℤ) : R) := by
  induction σ using Submonoid.induction_of_closure_eq_top_right
    (Perm.mclosure_swap_castSucc_succ 3) with
  | one => simp
  | mul_right τ s hs ih =>
    obtain ⟨i, rfl⟩ := hs
    rw [coeff_mul_swap_eq_neg h, ih, Perm.sign_mul, Perm.sign_swap i.castSucc_lt_succ.ne]
    simp

/-- **The multilinear identities of degree four of the `2 × 2` matrices.** Over a commutative ring
`R` they are the scalar multiples of the standard polynomial `S₄`, and the scalar is unique. For a
field they form a line, whatever the characteristic. -/
theorem isPolynomialIdentity_multilinearPolynomial_fin_four_iff :
    (multilinearPolynomial α).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) R) ↔
      ∃! c : R, multilinearPolynomial α = c • standardPolynomial R 4 := by
  simp_rw [standardPolynomial_eq_multilinearPolynomial, ← multilinearPolynomial_smul,
    multilinearPolynomial_injective.eq_iff]
  constructor
  · exact fun h => ⟨α 1, funext (coeff_eq_mul_sign h), fun c hc => by simp [hc]⟩
  · rintro ⟨c, rfl, -⟩
    rw [multilinearPolynomial_smul, ← standardPolynomial_eq_multilinearPolynomial]
    exact (isPolynomialIdentity_standardPolynomial_of_two_mul_le (by simp)).smul c

end TauCeti
