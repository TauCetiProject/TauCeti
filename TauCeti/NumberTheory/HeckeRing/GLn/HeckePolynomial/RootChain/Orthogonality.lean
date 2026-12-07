/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.RootChain
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.Basic

import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Root-chain orthogonality for `GL n` Hecke polynomials

This file derives the orthogonality consequence of
`Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial`: when a `GL_N`
Hecke polynomial `P = glnHeckePolynomial (n + 1) q t` has a chain of `k + 1` roots
`d⁻¹, q / d, …, q ^ k / d` whose cofactor divides `R`, any operator `H` preserving a subset `S`
and agreeing in adjointness with `U'` on `S` satisfies
`B (T 0) (aeval H (((X - C (q ^ k)) * R).comp (C d * X)) y) = 0` for all `y ∈ S`.

## Main declarations

* `Module.End.apply_aeval_comp_eq_zero_of_hasRootChain`: orthogonality of `T 0` to
  `((dX - q ^ k) * R(dX))(H) y` for `y ∈ S`.

## References

* J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)*, Lecture Notes in Math. 1041, Springer, 1984,
  pp. 50–102.
* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/SphericalChainLemma.lean`
(the orthogonality half of `New.Patching.chain_lemma` /
`New.Patching.pairing_aeval_heckeCoset_eq_zero`).
-/

public section

open ComplexOrder Finset Module Polynomial TauCeti

section Orthogonality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Root-chain orthogonality for `GL_N` Hecke polynomials.** Under the adjoint-recursion
hypotheses of `Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial`, let
`H` preserve a subset `S` and have the same left adjoint `U'` on `S`. If
`P = glnHeckePolynomial (n + 1) (q : ℂ) t` satisfies `P.HasRootChain R (q : ℂ) d⁻¹ (k + 1)`, then
`T 0` is `B`-orthogonal to `(((X - C (q ^ k)) * R).comp (C d * X))(H) y` for every `y ∈ S`. -/
theorem Module.End.apply_aeval_comp_eq_zero_of_hasRootChain
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (U U' H : End ℂ V) {S : Set V} {n : ℕ} {q : ℝ} {t : Fin (n + 2) → ℂ} (T : Fin (n + 1) → V)
    (hB : ∀ f ≠ (0 : V), 0 < B f f)
    (adj : ∀ a y : V, B (U' a) y = B a (U y))
    (hH : ∀ y ∈ S, H y ∈ S ∧ ∀ a : V, B (U' a) y = B a (H y))
    (hq : 1 < q) (ht_zero : t 0 • T 0 = T 0) (ht_last : t (Fin.last (n + 1)) ≠ 0)
    (rec_U : ∀ j : Fin n,
      U (T j.castSucc) = (q : ℂ) ^ (j : ℕ) • (t j.succ.castSucc • T 0 - T j.succ))
    (rec_U' : ∀ i : Fin n,
      U' (T i.succ) =
        (q : ℂ) ^ (n - (i : ℕ) - 1) •
          ((t i.succ.castSucc / (q : ℂ) ^ n) • U' (T 0) - T i.castSucc))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t (Fin.last (n + 1)))⁻¹ • T (Fin.last n))
    (U_last : U (T (Fin.last n)) = (q : ℂ) ^ n • t (Fin.last (n + 1)) • T 0)
    {d : ℂ} {k : ℕ} {R : ℂ[X]}
    (hchain : (glnHeckePolynomial (n + 1) (q : ℂ) t).HasRootChain R (q : ℂ) d⁻¹ (k + 1))
    {y : V} (hy : y ∈ S) :
    B (T 0) (aeval H (((X - C ((q : ℂ) ^ k)) * R).comp (C d * X)) y) = 0 := by
  have hd : d ≠ 0 := by
    rintro rfl
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
    have h0 := hchain.isRoot (Nat.zero_lt_succ k)
    simp [IsRoot, ← coeff_zero_eq_eval_zero, hq_ne, ht_last] at h0
  obtain ⟨Q, hP, F, rfl⟩ := hchain.exists_eq_prod_mul_comp (mul_inv_cancel₀ hd)
  set G : ℂ[X] := (C d * X - C ((q : ℂ) ^ k)) * Q.comp (C d * X)
  have hroot : (glnHeckePolynomial (n + 1) (q : ℂ) t).IsRoot ((q : ℂ) ^ k / d) := by
    simpa [div_eq_inv_mul] using hchain.isRoot (Nat.lt_succ_self k)
  have hfactor : glnHeckePolynomial (n + 1) (q : ℂ) t =
      (∏ i ∈ range k, (C d * X - C ((q : ℂ) ^ i))) * G := by
    rw [hP, prod_range_succ, mul_assoc]
  have hkilled : aeval U' (G.map (starRingEnd ℂ)) (T 0) = 0 :=
    Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial
      U U' T hB adj hq ht_zero ht_last rec_U rec_U' U'_first U_last hd k G hroot hfactor
  have hcomp : ((X - C ((q : ℂ) ^ k)) * (Q * F)).comp (C d * X) = F.comp (C d * X) * G := by
    simp only [G, mul_comp, sub_comp, X_comp, C_comp]
    ring
  have hadj := B.apply_aeval_apply_eq_apply_aeval_map_of_mem hH
    ((F.comp (C d * X) * G).map (starRingEnd ℂ)) (T 0) hy
  simp only [Polynomial.map_map, RingHomCompTriple.comp_eq, Polynomial.map_id] at hadj
  rw [hcomp, ← hadj]
  simp [mul_apply_eq_comp, hkilled]

end Orthogonality
