/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Algebra.Bilinear

/-!
# Torus-mean formulas for adjoints and products of Green's cuspidal functions

Using `TauCeti.HallAlgebra.blockAverage_fun_mul_moebius` and the single-factor torus identity
`TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius`, we compute the adjoint action of
`greenCuspidal` on `B · μ`, and iterate to express the pairing of parabolic products of
`greenCuspidal`, `greenTau`, and `labelChar` against `B · μ` as a mean over `∏ j, (L j)ˣ`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `rankInner_labelChar_mul_eq_finMean` in
  `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary families of finite
  extensions `L : Fin b → Type*` and arbitrary functions `η : Fin b → K → ℂ`.
-/

public section

namespace TauCeti.HallAlgebra

open scoped BigOperators ComplexConjugate Polynomial
open Module Polynomial TauCeti.SimilarityClass

section Adjoint

variable {k K L V : Type*} [Field k] [Fintype k] [DecidableEq k] [Field K] [Algebra k K]
  [Field L] [Algebra k L] [Fintype L] [DecidableEq L]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The adjoint `∂_{[L:k], C_η} (B · μ)` at `f` is `μ(f)` times the mean over `u ∈ Lˣ` of
`conj (η (φ u)) · B(f ⊕ (u ·))`. -/
theorem mulAdjoint_greenCuspidal_fun_mul_moebius (η : K → ℂ) (φ : L →ₐ[k] K) (B : HallAlgebra k)
    (f : Module.End k V) :
    mulAdjoint (finrank k L) (greenCuspidal K η) (fun c ↦ B c * moebius c) (ofEnd f) =
      (𝔼 u : Lˣ, conj (η (φ u)) * B (ofEnd (f.prodMap (Algebra.lmul k L u)))) *
        moebius (ofEnd f) := by
  have h_avg : blockAverage (fun c ↦ B c * moebius c) (ofEnd f) =
      moebius (ofEnd f) • fun c ↦ B (ofEnd (f.prodMap c.rep)) * moebius c := by
    refine ext_ofEnd fun _ g ↦ ?_
    rw [blockAverage_fun_mul_moebius, smul_apply, ofEnd_prodMap_rep_right]
    ring
  rw [mulAdjoint_apply, h_avg, rankInner_smul_right,
    rankInner_greenCuspidal_fun_mul_moebius η φ (fun c ↦ B (ofEnd (f.prodMap c.rep))), mul_comm]
  congr 1
  -- Identify the classical `Fintype Lˣ` instance from `rankInner_greenCuspidal_fun_mul_moebius`
  -- with the decidable `Fintype Lˣ` instance coming from `[DecidableEq L]`.
  refine Finset.expect_congr (congrArg (@Finset.univ Lˣ) (Subsingleton.elim _ _)) fun u _ ↦ ?_
  rw [ofEnd_prodMap_rep_right]

end Adjoint

section Product

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k] [Field K] [Algebra k K]

/-- **Product torus identity.** Pairing `∏ j, rankPart [L j : k] C_{η j}` with `B · μ` in rank
`∑ j, [L j : k]` equals `𝔼 u : ∀ j, (L j)ˣ, (∏ j, conj (η j (φ j (u j)))) · B(u ·)`, where `u`
acts by componentwise multiplication on `∀ j, L j`. -/
theorem rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius :
    ∀ {b : ℕ} (L : Fin b → Type*) [∀ j, Field (L j)] [∀ j, Algebra k (L j)]
      [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
      (φ : ∀ j, L j →ₐ[k] K) (η : Fin b → K → ℂ) (B : HallAlgebra k),
      rankInner (∑ j : Fin b, finrank k (L j))
          (∏ j : Fin b, rankPart (finrank k (L j)) (greenCuspidal K (η j)))
          (fun c ↦ B c * moebius c) =
        𝔼 u : ∀ j : Fin b, (L j)ˣ, (∏ j : Fin b, conj (η j (φ j (u j)))) *
          B (ofEnd (LinearMap.mulLeft k fun j : Fin b ↦ (u j : L j)))
  | 0, L, _, _, _, _, _, _, B => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, one_mul]
    rw [one_eq_rankPart, rankInner_rankPart_left, ite_eq_left rfl, rankInner_def]
    simp only [Finset.univ_unique, Finset.expect_singleton, constOne_apply, map_one, one_mul]
    rw [moebius_eq_one_of_dim_eq_zero (by simp), mul_one]
    exact congrArg B (eq_of_dim_eq_zero (by simp) (by rw [dim_ofEnd, finrank_pi_fintype]; simp))
  | b + 1, L, _, _, _, _, φ, η, B => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ,
      rankInner_mul_eq_rankInner_mulAdjoint _ (fun c hc ↦ by simp [rankPart_apply, hc])]
    let B' : HallAlgebra k := fun c ↦
      𝔼 z : (L 0)ˣ, conj (η 0 (φ 0 z)) * B (ofEnd (c.rep.prodMap (Algebra.lmul k (L 0) z)))
    have h_adj : mulAdjoint (finrank k (L 0)) (rankPart (finrank k (L 0)) (greenCuspidal K (η 0)))
        (fun c ↦ B c * moebius c) = fun c ↦ B' c * moebius c := by
      refine ext_ofEnd fun _ f ↦ ?_
      rw [mulAdjoint_rankPart_left, ite_eq_left rfl,
        mulAdjoint_greenCuspidal_fun_mul_moebius _ (φ 0)]
      exact congrArg (· * _) (Finset.expect_congr rfl fun z _ ↦ by
        rw [ofEnd_prodMap_rep_left])
    rw [h_adj, rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius (fun j ↦ L j.succ)
      (fun j ↦ φ j.succ) (fun j ↦ η j.succ) B']
    let e_u := Fin.consEquiv fun j ↦ (L j)ˣ
    rw [← Fintype.expect_equiv e_u _ _ (fun _ ↦ rfl), ← Finset.univ_product_univ,
      Finset.expect_product, Finset.expect_comm]
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    simp only [B', Finset.mul_expect]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    have hcons : (fun j ↦ (e_u (z, u) j : L j)) = Fin.cons (z : L 0) (fun j ↦ (u j : L j.succ)) :=
      funext fun j ↦ by cases j using Fin.cases <;> simp [e_u, Fin.consEquiv_apply]
    rw [ofEnd_prodMap_rep_left, ofEnd_prodMap_comm,
      TauCeti.Algebra.lmul_eq_lsmul, TauCeti.Algebra.lsmul_eq_mulLeft,
      ofEnd_prodMap_mulLeft_cons L (z : L 0) (fun j ↦ (u j : L j.succ)), ← hcons,
      Fin.prod_univ_succ]
    simp only [e_u, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    ring

section GreenTau

variable (T : MulChar K ℂ) {b : ℕ} (P : Fin b → k[X]) (x : Fin b → K) (L : Fin b → Type*)
  [∀ j, Field (L j)] [∀ j, Algebra k (L j)] [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
  (φ : ∀ j, L j →ₐ[k] K) (B : HallAlgebra k)

/-- **Product torus identity for `greenTau`.** For irreducible polynomials `P j` with roots
`x j ∈ K` and extensions `L j` of degree `[L j : k] = deg (P j)`,
`(-1)^{∑ deg (P j)} ⟨∏ j, greenTau T (P j), B · μ⟩` equals
`𝔼 u : ∀ j, (L j)ˣ, (∏ j, conj (T.thetaChar (|L j| - 1) (x j) (φ j (u j)))) · B(u ·)`. -/
theorem rankInner_prod_greenTau_fun_mul_moebius (hP : ∀ j, Irreducible (P j))
    (hx : ∀ j, aeval (x j) (P j) = 0) (hdeg : ∀ j, finrank k (L j) = (P j).natDegree) :
    (-1 : ℂ) ^ (∑ j : Fin b, (P j).natDegree) * rankInner (∑ j : Fin b, (P j).natDegree)
        (∏ j : Fin b, greenTau T (P j)) (fun c ↦ B c * moebius c) =
      𝔼 u : ∀ j : Fin b, (L j)ˣ,
        (∏ j : Fin b, conj (T.thetaChar (Nat.card (L j) - 1) (x j) (φ j (u j)))) *
          B (ofEnd (LinearMap.mulLeft k fun j : Fin b ↦ (u j : L j))) := by
  have hcard (j : Fin b) : Nat.card k ^ (P j).natDegree = Nat.card (L j) := by
    rw [← hdeg j, Module.natCard_eq_pow_finrank (K := k) (V := L j)]
  have hterm (j : Fin b) : greenTau T (P j) = (-1 : ℂ) ^ (P j).natDegree •
      rankPart (finrank k (L j)) (greenCuspidal K (T.thetaChar (Nat.card (L j) - 1) (x j))) := by
    rw [greenTau_eq T (hP j) (hx j), hcard j, hdeg j]
  have hprod : ∏ j : Fin b, greenTau T (P j) = (-1 : ℂ) ^ (∑ j : Fin b, (P j).natDegree) •
      ∏ j : Fin b, rankPart (finrank k (L j))
        (greenCuspidal K (T.thetaChar (Nat.card (L j) - 1) (x j))) := by
    simp_rw [hterm, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
  have hsign : (-1 : ℂ) ^ (∑ j : Fin b, (P j).natDegree) *
      conj ((-1 : ℂ) ^ (∑ j : Fin b, (P j).natDegree)) = 1 := by
    simp [← pow_add, ← two_mul, pow_mul]
  rw [hprod, rankInner_smul_left, ← mul_assoc, hsign, one_mul,
    ← Finset.sum_congr rfl fun j _ ↦ hdeg j]
  exact rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius L φ _ B

/-- **Product torus identity for `labelChar`.** For irreducible polynomials `P j` with roots
`x j ∈ K` and extensions `L j` of degree `[L j : k] = deg (P j)`, the pairing of
`labelChar T (∏ j, P j)` with `B · μ`, multiplied by `(-1)^{∑ deg (P j)}`, equals
`𝔼 u : ∀ j, (L j)ˣ, (∏ j, conj (T.thetaChar (|L j| - 1) (x j) (φ j (u j)))) · B(u ·)`. -/
theorem rankInner_labelChar_prod_fun_mul_moebius (hP : ∀ j, Irreducible (P j))
    (hx : ∀ j, aeval (x j) (P j) = 0) (hdeg : ∀ j, finrank k (L j) = (P j).natDegree) :
    (-1 : ℂ) ^ (∑ j : Fin b, (P j).natDegree) * rankInner (∑ j : Fin b, (P j).natDegree)
        (labelChar T (∏ j : Fin b, P j)) (fun c ↦ B c * moebius c) =
      𝔼 u : ∀ j : Fin b, (L j)ˣ,
        (∏ j : Fin b, conj (T.thetaChar (Nat.card (L j) - 1) (x j) (φ j (u j)))) *
          B (ofEnd (LinearMap.mulLeft k fun j : Fin b ↦ (u j : L j))) := by
  have hnorm (j : Fin b) : labelChar T (P j) = greenTau T (normalize (P j)) := by
    rw [← labelChar_normalize,
      labelChar_eq_greenTau T ((associated_normalize (P j)).irreducible (hP j))
        (monic_normalize (hP j).ne_zero)]
  have hx_norm (j : Fin b) : aeval (x j) (normalize (P j)) = 0 := by
    rw [normalize_apply, map_mul, hx j, zero_mul]
  rw [map_prod, Finset.prod_congr rfl fun j _ ↦ hnorm j]
  simpa only [natDegree_normalize] using
    rankInner_prod_greenTau_fun_mul_moebius T (fun j ↦ normalize (P j)) x L φ B
      (fun j ↦ (associated_normalize (P j)).irreducible (hP j)) hx_norm
      (fun j ↦ by rw [natDegree_normalize]; exact hdeg j)

end GreenTau
end Product
end TauCeti.HallAlgebra
