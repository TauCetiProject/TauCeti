/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.RingTheory.Henselian.Factorization
import TauCeti.RingTheory.Henselian.Ideal

/-!
# Hensel lifting of coprime factorizations modulo prime powers

Let `f ∈ ℤ[X]` be monic and suppose that its reduction modulo `p` factors as `g₀ h₀` with `g₀`
and `h₀` monic and coprime in `(ℤ/p)[X]`. Then for every `k ≥ 1` there is exactly one pair of
monic polynomials `g`, `h` over `ℤ/p^k` with `f ≡ g h (mod p^k)` whose reductions modulo `p` are
`g₀` and `h₀`. More generally, a factorization modulo `p` into finitely many pairwise coprime monic
factors lifts uniquely to `ℤ/p^k`. Monicity fixes the degrees of the lifted factors, so factors of
degree zero are allowed and lift to `1`.

This is the form of Hensel's lemma used by factoring algorithms over `ℤ` and `ℚ`: a factorization
modulo a prime, found by a finite-field algorithm, is lifted to a factorization modulo a large
power of the prime, from which the true factors are recovered. Coprimality is needed: modulo `4`,
both `X * X` and `(X + 2) * (X + 2)` reduce to `X * X` modulo `2`.

No primality of `p` is used. The kernel of the reduction `ℤ/p^k → ℤ/p` is a nil ideal
(`ZMod.ker_castHom_le_nilradical`), so the pair is Henselian
(`Ideal.henselianRing_of_le_nilradical`) and coprime monic factorizations lift uniquely along it
(`RingHom.existsUnique_monic_mul_eq_of_surjective`,
`RingHom.existsUnique_monic_prod_eq_of_surjective`).

## Main results

* `TauCeti.Computational.existsUnique_monic_mul_eq_zmod_pow`: a coprime monic factorization of
  `f mod p` lifts uniquely to a monic factorization of `f mod p^k`.
* `TauCeti.Computational.existsUnique_monic_prod_eq_zmod_pow`: the same for a factorization of
  `f mod p` into finitely many pairwise coprime monic factors.

## References

* J. S. Milne, *Algebraic Number Theory*, Theorem 7.33 and Lemmas 7.34–7.35, pp. 121–122.
-/

public section

open Polynomial Function

namespace TauCeti.Computational

variable {p k : ℕ} (hk : k ≠ 0)

/-- **Hensel lifting modulo `p ^ k`.** Let `f ∈ ℤ[X]` be monic and `k ≠ 0`. If the reduction of `f`
modulo `p` is a product `g₀ h₀` of coprime monic polynomials over `ℤ/p`, then there is exactly one
pair of monic polynomials `g`, `h` over `ℤ/p^k` with `g h = f mod p^k` that reduce to `g₀` and `h₀`
modulo `p`. -/
theorem existsUnique_monic_mul_eq_zmod_pow {f : ℤ[X]} (hf : f.Monic) {g₀ h₀ : (ZMod p)[X]}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hfac : f.map (Int.castRingHom (ZMod p)) = g₀ * h₀) :
    ∃! gh : (ZMod (p ^ k))[X] × (ZMod (p ^ k))[X], gh.1.Monic ∧ gh.2.Monic ∧
      gh.1 * gh.2 = f.map (Int.castRingHom (ZMod (p ^ k))) ∧
      gh.1.map (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) = g₀ ∧
      gh.2.map (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) = h₀ := by
  have := Ideal.henselianRing_of_le_nilradical
    (ZMod.ker_castHom_le_nilradical (dvd_pow_self p hk) dvd_rfl)
  refine (ZMod.castHom (dvd_pow_self p hk) (ZMod p)).existsUnique_monic_mul_eq_of_surjective
    (ZMod.castHom_surjective _) (hf.map _) hg₀ hh₀ hcop ?_
  rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom (ZMod p)), hfac]

/-- **Hensel lifting modulo `p ^ k` for pairwise coprime factors.** Let `f ∈ ℤ[X]` be monic and
`k ≠ 0`. If the reduction of `f` modulo `p` is a product `∏ i, g₀ i` of finitely many pairwise
coprime monic polynomials over `ℤ/p`, then there is exactly one family of monic polynomials `g i`
over `ℤ/p^k` with `∏ i, g i = f mod p^k` such that each `g i` reduces to `g₀ i` modulo `p`. -/
theorem existsUnique_monic_prod_eq_zmod_pow {ι : Type*} [Fintype ι] {f : ℤ[X]} (hf : f.Monic)
    {g₀ : ι → (ZMod p)[X]} (hg₀ : ∀ i, (g₀ i).Monic) (hcop : Pairwise (IsCoprime on g₀))
    (hfac : f.map (Int.castRingHom (ZMod p)) = ∏ i, g₀ i) :
    ∃! g : ι → (ZMod (p ^ k))[X], (∀ i, (g i).Monic) ∧
      ∏ i, g i = f.map (Int.castRingHom (ZMod (p ^ k))) ∧
      ∀ i, (g i).map (ZMod.castHom (dvd_pow_self p hk) (ZMod p)) = g₀ i := by
  have := Ideal.henselianRing_of_le_nilradical
    (ZMod.ker_castHom_le_nilradical (dvd_pow_self p hk) dvd_rfl)
  refine (ZMod.castHom (dvd_pow_self p hk) (ZMod p)).existsUnique_monic_prod_eq_of_surjective
    (ZMod.castHom_surjective _) (hf.map _) hg₀ hcop ?_
  rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom (ZMod p)), hfac]

end TauCeti.Computational
