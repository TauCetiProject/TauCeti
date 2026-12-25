/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Standardize
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Inversions of permutations read on two consecutive blocks

A permutation `w` of `Fin (k + l)` is a `(k, l)`-shuffle `u` followed by permutations `σ` and `τ` of
the first `k` and of the last `l` positions, `w = u (σ ⊕ τ)`
(`TauCeti.minimalCosetRepProdFinSumPermEquiv`), and the numbers of inversions add up. This file
draws the consequences for generating functions by the number of inversions.

The generating function of the shuffles is the Gaussian binomial coefficient `[k+l k]_q`
(`TauCeti.sum_pow_length_isMinimalCosetRep_blockParabolicSet`). The permutations `σ` and `τ` are the
standardizations of the first `k` and of the last `l` letters of the word of `w`, so a weighted sum
`∑_w q^inv(w) f(σ) g(τ)` is `[k+l k]_q` times the product of the weighted sums of `f` over `S_k` and
of `g` over `S_l` (`TauCeti.sum_pow_card_inversions_mul_standardize`). With `f` and `g` indicator
functions, this counts by inversions the permutations whose restrictions to the two blocks have
prescribed relative orders.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, Proposition 1.7.1.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {k l : ℕ}

/-- The generating function by inversions of the permutations of `k + l` letters, weighted by the
standardizations of their restrictions to the two blocks, factors through the shuffles. -/
private theorem sum_pow_card_inversions_mul_standardize_eq_mul_sum {R : Type*} [CommSemiring R]
    [Fintype {u // (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) u}]
    (q : R) (f : Equiv.Perm (Fin k) → R) (g : Equiv.Perm (Fin l) → R) :
    ∑ w : Equiv.Perm (Fin (k + l)), q ^ #(univ.inversions w) *
        (f (Tuple.standardize (w ∘ Fin.castAdd l)) * g (Tuple.standardize (w ∘ Fin.natAdd k))) =
      (∑ u : {u // (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) u},
          q ^ (permCoxeterSystem (k + l)).length u.val) *
        ((∑ σ : Equiv.Perm (Fin k), q ^ #(univ.inversions σ) * f σ) *
          ∑ τ : Equiv.Perm (Fin l), q ^ #(univ.inversions τ) * g τ) := by
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type', Fintype.sum_mul_sum,
    ← (minimalCosetRepProdFinSumPermEquiv k l).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun ⟨σ, τ⟩ _ ↦ ?_
  obtain ⟨hl, hr⟩ := isMinimalCosetRep_blockParabolicSet_iff.1 u.property
  have hstd {m : ℕ} {v : Fin m → Fin (k + l)} (hv : StrictMono v) (ρ : Equiv.Perm (Fin m)) :
      Tuple.standardize (v ∘ ρ) = ρ :=
    (Tuple.standardize_comp_eq_self_iff hv.monotone).2 fun a b hab h ↦
      absurd (hv.injective h) hab.ne
  have hσ : ⇑(u.val * Equiv.Perm.finSumPerm σ τ) ∘ Fin.castAdd l =
      (fun i ↦ u.val (Fin.castAdd l i)) ∘ σ := by
    ext; simp
  have hτ : ⇑(u.val * Equiv.Perm.finSumPerm σ τ) ∘ Fin.natAdd k =
      (fun j ↦ u.val (Fin.natAdd k j)) ∘ τ := by
    ext; simp
  rw [minimalCosetRepProdFinSumPermEquiv_apply, hσ, hτ, hstd hl, hstd hr]
  simp only [inversions_univ, ← permCoxeterSystem_length_eq_card_inversion,
    (permCoxeterSystem (k + l)).length_mul_of_isMinimalCosetRep u.property
      (Equiv.Perm.finSumPerm_mem_parabolic_blockParabolicSet σ τ),
    Equiv.Perm.permCoxeterSystem_length_finSumPerm, pow_add]
  ring

/-- **The shuffles counted by length.** The length generating function of the `(k, l)`-shuffles, the
minimal left coset representatives of `S_k × S_l` in `S_(k+l)`, is the Gaussian binomial
coefficient `[k+l k]_q`. -/
theorem sum_pow_length_isMinimalCosetRep_blockParabolicSet {R : Type*} [Semiring R] (q : R)
    (k l : ℕ)
    [Fintype {u // (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) u}] :
    ∑ u : {u // (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) u},
      q ^ (permCoxeterSystem (k + l)).length u.val = gaussianBinomial q (k + l) k := by
  -- The identity holds in `ℕ[X]`, where the q-factorials cancel, and specializes to `q`.
  suffices h : ∑ u : {u // (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) u},
      (X : ℕ[X]) ^ (permCoxeterSystem (k + l)).length u.val = gaussianBinomial X (k + l) k by
    simpa only [map_sum, map_pow, map_gaussianBinomial, aeval_X] using congrArg (aeval q) h
  have hlen (n : ℕ) : ∑ σ : Equiv.Perm (Fin n), (X : ℕ[X]) ^ #(univ.inversions σ) =
      qFactorial X n := by
    simpa only [inversions_univ, ← permCoxeterSystem_length_eq_card_inversion,
      qFactorial_eq_prod_Icc] using sum_pow_permCoxeterSystem_length X n
  refine mul_right_cancel₀ (mul_ne_zero (qFactorial_X_ne_zero k) (qFactorial_X_ne_zero l)) ?_
  rw [← mul_assoc (gaussianBinomial _ _ _), gaussianBinomial_add_mul_qFactorial_mul_qFactorial]
  simpa [hlen] using (sum_pow_card_inversions_mul_standardize_eq_mul_sum (k := k) (l := l)
    (X : ℕ[X]) 1 1).symm

/-- **Inversions of permutations read on two blocks.** For weights `f` on `S_k` and `g` on `S_l`,
the sum of `q^inv(w) f(σ) g(τ)` over the permutations `w` of `Fin (k + l)`, where `σ` and `τ` are
the standardizations of the first `k` and of the last `l` letters of the word of `w`, is
`[k+l k]_q (∑_σ q^inv(σ) f(σ)) (∑_τ q^inv(τ) g(τ))`. -/
theorem sum_pow_card_inversions_mul_standardize {R : Type*} [CommSemiring R] (q : R)
    (f : Equiv.Perm (Fin k) → R) (g : Equiv.Perm (Fin l) → R) :
    ∑ w : Equiv.Perm (Fin (k + l)), q ^ #(univ.inversions w) *
        (f (Tuple.standardize (w ∘ Fin.castAdd l)) * g (Tuple.standardize (w ∘ Fin.natAdd k))) =
      gaussianBinomial q (k + l) k *
        ((∑ σ : Equiv.Perm (Fin k), q ^ #(univ.inversions σ) * f σ) *
          ∑ τ : Equiv.Perm (Fin l), q ^ #(univ.inversions τ) * g τ) := by
  have := Fintype.ofFinite
    {u // (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) u}
  rw [sum_pow_card_inversions_mul_standardize_eq_mul_sum,
    sum_pow_length_isMinimalCosetRep_blockParabolicSet]

end TauCeti
