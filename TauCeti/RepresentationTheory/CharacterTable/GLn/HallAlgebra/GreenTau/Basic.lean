/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic

import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.Algebra.Polynomial.Normalize
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Product

/-!
# Green's cuspidal functions `τ_P` attached to irreducible polynomials

Let `k` be a finite field with `q` elements, `K` a field extension of `k`, and `T : MulChar K ℂ` a
multiplicative character. For a polynomial `P ∈ k[X]` of degree `d`, let `x ∈ K` be chosen via
`Classical.epsilon` among the roots of `P` in `K` (so `x` is a root of `P` whenever `P` has a root
in `K`, for instance when `K` is algebraically closed and `P` is nonconstant; otherwise `x` is
arbitrary and the value is
unspecified), and let `θ_x = T.thetaChar (q ^ d - 1) x` be the root-indexed character from
`TauCeti.NumberTheory.MulChar.ThetaChar.Basic`. **Green's cuspidal function** of `P` is

`τ_P := (-1) ^ d • (C_{θ_x})|_d ∈ HallAlgebra k`,

the signed rank-`d` part of `TauCeti.HallAlgebra.greenCuspidal K θ_x`.

This file defines `TauCeti.HallAlgebra.greenTau` and proves its basic structural properties:
vanishing off degree `deg P` (`greenTau_eq_zero_of_dim_ne`), cuspidality (`isCuspidal_greenTau`),
compatibility of `greenCuspidal` in any positive rank `n` with powering a `(q ^ n - 1)`-th root of
unity (`rankPart_greenCuspidal_thetaChar_pow`), and independence of `τ_P` from the choice of root
`x ∈ K` when `P` is irreducible (`greenTau_eq`).

When moreover `T` is injective on the `(q ^ d - 1)`-th roots of unity of `K` and `P` has a root
in `K`, the `τ_P` of the monic irreducible `P` with `P(0) ≠ 0` are orthonormal for the inner
products `⟨·, ·⟩_d` on `GL_d(k)` (`rankInner_greenTau`), and `τ_P` is orthogonal to the constant
function `𝟙` when also `P(1) ≠ 0` (`mulAdjoint_greenTau_constOne_eq_zero`). Consequently, for any
multiset `s` of irreducible polynomials `P ∈ k[X]` with `P(0) ≠ 0`, `P(1) ≠ 0`, a root in `K`, and
`T` injective on the `(q ^ deg P - 1)`-th roots of unity, pairing with `∏_{P ∈ s} τ_P` is invariant
under right multiplication by `𝟙` (`rankInner_prod_greenTau_mul_constOne`). The first result
feeds the orthonormality of the Hall products of the `τ_P` indexed by squarefree labels; the second
and third feed the pairing identity for the products `A ∗ 𝟙`. Irreducibility of the resulting
characters needs a separate character argument.

## Main definitions

* `TauCeti.HallAlgebra.greenTau`: Green's cuspidal function `τ_P = (-1)^d • (C_{θ_x})|_d`.

## Main results

* `TauCeti.HallAlgebra.greenTau_eq_zero_of_dim_ne`: `τ_P` vanishes on classes of
  dimension `≠ deg P`.
* `TauCeti.HallAlgebra.rankPart_greenTau_self`, `TauCeti.HallAlgebra.rankPart_greenTau_of_ne`:
  `τ_P` lies in rank `deg P`.
* `TauCeti.HallAlgebra.isCuspidal_greenTau`: `τ_P` is cuspidal.
* `TauCeti.HallAlgebra.rankPart_greenCuspidal_congr`: two functions `η, η' : K → ℂ` agreeing at `0`
  and on all nonzero `(|k| ^ n - 1)`-th roots of unity define the same rank-`n` part of
  `greenCuspidal`.
* `TauCeti.HallAlgebra.rankPart_greenCuspidal_thetaChar_pow`: in rank `n ≠ 0`, for any
  `(q ^ n - 1)`-th root of unity `x ∈ K` and `a ≠ 0`, replacing `x` by `x ^ a` agrees with
  composing `θ_x` with `z ↦ z ^ a`.
* `TauCeti.HallAlgebra.greenTau_eq`: for irreducible `P`, any root `x ∈ K` of `P` yields the
  same function `τ_P`.
* `TauCeti.HallAlgebra.greenTau_normalize`: `τ_{normalize P} = τ_P` for any polynomial `P`.
* `TauCeti.HallAlgebra.rankInner_greenTau_eq_ite_normalize`,
  `TauCeti.HallAlgebra.rankInner_greenTau`: orthonormality,
  `⟨τ_P, τ_S⟩_{deg P} = if normalize P = normalize S then 1 else 0` (and `if P = S then 1 else 0`
  for monic `P, S`).
* `TauCeti.HallAlgebra.mulAdjoint_greenTau_prod_eq_zero`: `∂_{deg P, τ_P} (∏_{Q ∈ s} τ_Q) = 0` for
  a multiset `s` of irreducibles none of which is associate to `P`.
* `TauCeti.HallAlgebra.rankInner_prod_greenTau`: orthonormality
  `⟨∏ P ∈ s, τ_P, ∏ Q ∈ t, τ_Q⟩_{∑ P ∈ s, deg P} = if s = t then 1 else 0`.
* `TauCeti.HallAlgebra.mulAdjoint_greenTau_constOne_eq_zero`: if `P(1) ≠ 0`, then
  `∂_{deg P, τ_P} 𝟙 = 0`.
* `TauCeti.HallAlgebra.rankInner_prod_greenTau_mul_constOne`: invariance
  `⟨∏_{P ∈ s} τ_P, A * 𝟙⟩_r = ⟨∏_{P ∈ s} τ_P, A⟩_r` for irreducible `P ∈ s` with `P(0) ≠ 0`,
  `P(1) ≠ 0`, a root in `K`, and `T` injective on the `(|k| ^ deg P - 1)`-th roots of unity.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.greenTau`, `New.isCuspidal_greenTau`, `New.greenTau_eq_zero_of_dim_ne`,
  `New.rankInner_greenTau`,
  `New.rankPart_greenCuspidal_pow`, and `New.greenTau_eq`.
* `rankInner_prod_greenTau_mul_constOne` is adapted from
  `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
  Apache 2.0, Copyright 2026 Anthropic PBC): `New.rankInner_labelChar_mul_constOne`, generalized
  to arbitrary multisets of irreducible polynomials with roots in `K`.
* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.skew_greenTau_labelChar_eq_zero` and `New.rankInner_labelChar`.
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- Green's cuspidal function `τ_P`: `(-1) ^ deg P` times the rank-`deg P` part of
`greenCuspidal K (T.thetaChar (|k| ^ deg P - 1) x)`, where `x ∈ K` is chosen by `Classical.epsilon`
among the roots of `P` in `K`. This is meaningful when `P` has a root in `K` (for example, when `K`
is algebraically closed and `P` is nonconstant; for irreducible `P`, `greenTau_eq`
shows it is independent of the chosen root); otherwise the value is unspecified. -/
noncomputable def greenTau (T : MulChar K ℂ) (P : k[X]) : HallAlgebra k :=
  (-1 : ℂ) ^ P.natDegree •
    rankPart P.natDegree
      (greenCuspidal K (T.thetaChar (Nat.card k ^ P.natDegree - 1)
        (Classical.epsilon fun x : K ↦ aeval x P = 0)))

/-- Green's cuspidal function `τ_P` vanishes on classes whose dimension differs from `deg P`. -/
@[simp]
theorem greenTau_eq_zero_of_dim_ne (T : MulChar K ℂ) (P : k[X]) {c : SimilarityClass k}
    (hc : c.dim ≠ P.natDegree) : greenTau T P c = 0 := by
  simp [greenTau, rankPart_apply, hc]

/-- Green's cuspidal function `τ_P` lies in rank `deg P`. -/
@[simp]
theorem rankPart_greenTau_self (T : MulChar K ℂ) (P : k[X]) :
    rankPart P.natDegree (greenTau T P) = greenTau T P :=
  (rankPart_eq_self_iff _ _).2 fun _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc

/-- The projection of Green's cuspidal function `τ_P` to a rank other than `deg P` vanishes. -/
@[simp]
theorem rankPart_greenTau_of_ne (T : MulChar K ℂ) (P : k[X]) {n : ℕ} (hn : n ≠ P.natDegree) :
    rankPart n (greenTau T P) = 0 := by
  rw [← rankPart_greenTau_self, rankPart_rankPart_of_ne hn]

/-- Green's cuspidal function `τ_P` is cuspidal. -/
theorem isCuspidal_greenTau [Fintype k] (T : MulChar K ℂ) (P : k[X]) :
    (greenTau T P).IsCuspidal :=
  ((isCuspidal_greenCuspidal K _).rankPart P.natDegree).smul _

/-- Two functions `η, η' : K → ℂ` that agree at `0` and on all nonzero `(|k| ^ n - 1)`-th
roots of unity define the same rank-`n` part of `greenCuspidal`. -/
theorem rankPart_greenCuspidal_congr {n : ℕ} {η η' : K → ℂ}
    (h0 : η 0 = η' 0)
    (h : ∀ z : K, z ≠ 0 → z ^ (Nat.card k ^ n - 1) = 1 → η z = η' z) :
    rankPart n (greenCuspidal (k := k) K η) = rankPart n (greenCuspidal (k := k) K η') := by
  have := Fintype.ofFinite k
  ext c
  rw [← ofEnd_rep c, rankPart_apply, rankPart_apply, dim_ofEnd, Module.finrank_fin_fun]
  by_cases hc : c.dim = n
  · simp only [hc, ↓reduceIte]
    refine (greenCuspidal_ofEnd_eq_mul (a := 1) fun z _ hz_fix ↦ ?_).trans (one_mul _)
    rw [one_mul]
    by_cases hz : z = 0
    · simpa [hz] using h0
    · have hz_fix' : z ^ Nat.card k ^ n = z := by
        simpa [Module.finrank_fin_fun, Nat.card_eq_fintype_card, hc] using hz_fix
      exact h z hz (pow_sub_one_eq_one_of_pow_eq_self hz hz_fix')
  · simp only [hc, ↓reduceIte]

/-- In any positive rank `n`, for a `(|k| ^ n - 1)`-th root of unity `x ∈ K` and `a ≠ 0`, replacing
`x` by `x ^ a` in `T.thetaChar (|k| ^ n - 1)` has the same effect on `greenCuspidal` as composing
with `z ↦ z ^ a`. -/
theorem rankPart_greenCuspidal_thetaChar_pow (T : MulChar K ℂ) {n : ℕ} (hn : n ≠ 0) {x : K}
    (hx : x ^ (Nat.card k ^ n - 1) = 1) {a : ℕ} (ha : a ≠ 0) :
    rankPart n (greenCuspidal (k := k) K (T.thetaChar (Nat.card k ^ n - 1) (x ^ a))) =
      rankPart n (greenCuspidal (k := k) K
        fun z : K ↦ T.thetaChar (Nat.card k ^ n - 1) x (z ^ a)) := by
  have hQ : 2 ≤ Nat.card k ^ n := Nat.one_lt_pow hn Finite.one_lt_card
  exact rankPart_greenCuspidal_congr (by simp [zero_pow ha, MulChar.map_zero]) fun z _ hz_pow ↦
    T.thetaChar_pow_apply_eq_apply_pow (Nat.sub_ne_zero_of_lt hQ) hx hz_pow a

/-- For an irreducible polynomial `P ∈ k[X]`, any root `x ∈ K` of `P` may replace the chosen root
in `TauCeti.HallAlgebra.greenTau T P`. -/
theorem greenTau_eq (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) :
    greenTau T P = (-1 : ℂ) ^ P.natDegree •
      rankPart P.natDegree (greenCuspidal K (T.thetaChar (Nat.card k ^ P.natDegree - 1) x)) := by
  have := Fintype.ofFinite k
  set y : K := Classical.epsilon fun z : K ↦ aeval z P = 0 with hy_def
  have hy : aeval y P = 0 := Classical.epsilon_spec (p := fun z : K ↦ aeval z P = 0) ⟨x, hx⟩
  have hy_mem : y ∈ P.aroots K := mem_aroots.mpr ⟨hP.ne_zero, hy⟩
  rw [TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx, Multiset.mem_map] at hy_mem
  obtain ⟨i, -, hi⟩ := hy_mem
  have hi' : x ^ Nat.card k ^ i = y := by simpa [Nat.card_eq_fintype_card] using hi
  have h_pow_ne : Nat.card k ^ i ≠ 0 := pow_ne_zero i Nat.card_pos.ne'
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [greenTau, ← hy_def, ← hi', zero_pow h_pow_ne]
  · have hx_fix : x ^ Nat.card k ^ P.natDegree = x := by
      rw [Nat.card_eq_fintype_card]
      exact (TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx).mpr dvd_rfl
    have hx_pow : x ^ (Nat.card k ^ P.natDegree - 1) = 1 :=
      pow_sub_one_eq_one_of_pow_eq_self hx0 hx_fix
    rw [greenTau, ← hy_def, ← hi',
      rankPart_greenCuspidal_thetaChar_pow T hP.natDegree_pos.ne' hx_pow h_pow_ne,
      greenCuspidal_comp_pow_card_pow]

/-- Normalizing a polynomial `P ∈ k[X]` does not change `TauCeti.HallAlgebra.greenTau T P`. -/
@[simp]
theorem greenTau_normalize [DecidableEq k] (T : MulChar K ℂ) (P : k[X]) :
    greenTau T (normalize P) = greenTau T P := by
  simp only [greenTau, natDegree_normalize, aeval_normalize_eq_zero_iff]

/-! ### Orthonormality

The proofs pair `τ_P` with `τ_S` through the Leibniz rule for the cuspidal `C_{θ_x}` and the torus
identity (`TauCeti.HallAlgebra.rankInner_greenCuspidal_greenCuspidal`), for a finite extension `L`
of `k` of degree `deg P` embedded in `K`. This turns the inner product into means over `Lˣ` of
products of the characters `θ`, which are evaluated by their orthogonality
(`MulChar.expect_units_conj_thetaChar_mul_thetaChar`). -/

section Orthonormality

open Module ComplexConjugate
open scoped BigOperators

attribute [local instance low] Fintype.ofFinite

variable {T : MulChar K ℂ} {P : k[X]}

variable [Fintype k] [DecidableEq k]

/-- For a finite extension `L` of `k` of degree `d = deg P` embedded in `K`, the inner product of
`τ_P` and `τ_S` with `deg S = d` counts the conjugates `y ^ |k| ^ i`, `i < d`, of a root `y` of `S`
that are equal to a root `x` of `P`. -/
private theorem rankInner_greenTau_eq_sum [DecidableEq K] {L : Type*} [Field L] [Finite L]
    [Algebra k L] (φ : L →ₐ[k] K) (hL : finrank k L = P.natDegree)
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {S : k[X]} (hS : Irreducible S) (hS0 : S.coeff 0 ≠ 0)
    (hdeg : S.natDegree = P.natDegree) {x y : K} (hx : aeval x P = 0) (hy : aeval y S = 0) :
    rankInner P.natDegree (greenTau T P) (greenTau T S) =
      ∑ i ∈ Finset.range P.natDegree, if x = y ^ Nat.card k ^ i then 1 else 0 := by
  -- `x` and `y` are `n`-th roots of unity, `n = |k| ^ deg P - 1`.
  have hx1 := hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0
  have hy1 := hS.pow_card_pow_natDegree_sub_one_eq_one hy hS0
  rw [hdeg] at hy1
  -- Pass to `⟨C_{θ_x}, C_{θ_y}⟩` in rank `[L : k]`, where the two signs `(-1) ^ deg P` cancel.
  rw [greenTau_eq T hP hx, greenTau_eq T hS hy, hdeg]
  simp only [rankInner_smul_left, rankInner_smul_right, rankInner_rankPart_left,
    rankInner_rankPart_right, ↓reduceIte, ← mul_assoc, map_pow, map_neg, map_one, ← mul_pow,
    neg_mul_neg, mul_one, one_pow, one_mul]
  rw [← hL] at hT hx1 hy1 ⊢
  rw [rankInner_greenCuspidal_greenCuspidal _ φ]
  rw [← Module.natCard_eq_pow_finrank (K := k)] at hT hx1 hy1 ⊢
  simp_rw [Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- `θ_y (w ^ q ^ i) = θ_{y ^ q ^ i} w`, and the characters `θ` are orthogonal on `Lˣ`.
  have hn0 : Nat.card L - 1 ≠ 0 := (Nat.sub_pos_of_lt Finite.one_lt_card).ne'
  have hyi : (y ^ Nat.card k ^ i) ^ (Nat.card L - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hy1, one_pow]
  have h_conj (z : Lˣ) : T.thetaChar (Nat.card L - 1) y (φ z ^ Nat.card k ^ i) =
      T.thetaChar (Nat.card L - 1) (y ^ Nat.card k ^ i) (φ z) := by
    have hz : φ z ^ (Nat.card L - 1) = 1 := by
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one _ z.ne_zero,
        map_one]
    exact (T.thetaChar_pow_apply_eq_apply_pow hn0 hy1 hz _).symm
  simp_rw [h_conj]
  exact T.expect_units_conj_thetaChar_mul_thetaChar (φ : L →* K) φ.injective hT hx1 hyi

/-- **Orthonormality of Green's cuspidal functions.** Let `K` be an extension of the finite field
`k` and `T` a multiplicative character of `K`, injective on the `(|k| ^ deg P - 1)`-th roots of
unity. For monic irreducible `P` and `S` in `k[X]` with nonzero constant terms, such that `P` has a
root in `K` (for instance, `K` algebraically closed), `⟨τ_P, τ_S⟩_{deg P}` is `1` if `P = S` and
`0` otherwise. -/
theorem rankInner_greenTau (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hPm : P.Monic) (hP0 : P.coeff 0 ≠ 0) (hPK : ∃ x : K, aeval x P = 0)
    {S : k[X]} (hS : Irreducible S) (hSm : S.Monic) (hS0 : S.coeff 0 ≠ 0) :
    rankInner P.natDegree (greenTau T P) (greenTau T S) = if P = S then 1 else 0 := by
  classical
  -- If `deg S ≠ deg P`, then `τ_S` lives in another rank.
  by_cases hdeg : S.natDegree = P.natDegree
  swap
  · rw [ite_eq_right (fun h : P = S ↦ hdeg (congrArg natDegree h.symm))]
    exact rankInner_eq_zero_of_right _ fun c hc ↦
      greenTau_eq_zero_of_dim_ne T S (hc.trans_ne (Ne.symm hdeg))
  -- Compute with `L = k[X] / (P)`, embedded in `K` by a root `x` of `P`. As `S` has degree
  -- `[L : k]`, it has a root `y'` in `L`, which gives a root `y` of `S` in `K`.
  have := Fact.mk hP
  have := AdjoinRoot.finite_of_ne_zero hP.ne_zero
  obtain ⟨x, hx⟩ := hPK
  set φ := AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hx
  have hL : finrank k (AdjoinRoot P) = P.natDegree := finrank_quotient_span_eq_natDegree
  obtain ⟨y', hy'⟩ :=
    hS.exists_aeval_eq_zero_of_natDegree_dvd_finrank (L := AdjoinRoot P) (by rw [hL, hdeg])
  have hy : aeval (φ y') S = 0 := by rw [aeval_algHom_apply, hy', map_zero]
  rw [rankInner_greenTau_eq_sum φ hL hT hP hP0 hS hS0 hdeg hx hy]
  -- The sum counts `x` among the roots `y ^ q ^ i` of `S`. Being separable, `S` has `x` as a
  -- simple root if `P = S`, and not as a root otherwise.
  have h_count : ((S.aroots K).count x : ℂ) = if P = S then 1 else 0 := by
    split_ifs with hPS
    · subst hPS
      have h_nodup : (P.aroots K).Nodup :=
        nodup_roots (PerfectField.separable_of_irreducible hP).map
      rw [Multiset.count_eq_one_of_mem h_nodup (by simp [hP.ne_zero, hx]), Nat.cast_one]
    · refine Nat.cast_eq_zero.2 (Multiset.count_eq_zero.2 fun h_mem ↦ hPS ?_)
      rw [minpoly.eq_of_irreducible_of_monic hP hx hPm,
        minpoly.eq_of_irreducible_of_monic hS (mem_aroots.1 h_mem).2 hSm]
  -- The indicator sum is the multiplicity of `x` in the multiset of conjugates `y ^ q ^ i`.
  have h_sum : (∑ i ∈ Finset.range S.natDegree, if x = φ y' ^ Nat.card k ^ i then 1 else 0 : ℂ) =
      ((Multiset.range S.natDegree).map fun i ↦ φ y' ^ Fintype.card k ^ i).count x := by
    simp only [Finset.sum_boole, Finset.card_def, Finset.filter_val, Finset.range_val,
      Multiset.count_map, Nat.card_eq_fintype_card]
  rw [← h_count, TauCeti.FiniteField.aroots_eq_map_pow_card_pow hS hy, ← h_sum, hdeg]

/-- **Orthonormality of Green's cuspidal functions up to associates.** Let `K` be an extension of
the finite field `k` and `T` a multiplicative character of `K`, injective on the
`(|k| ^ deg P - 1)`-th roots of unity. For irreducible `P` and `S` in `k[X]` with nonzero constant
terms, such that `P` has a root in `K` (for instance, `K` algebraically closed),
`⟨τ_P, τ_S⟩_{deg P}` is `1` if `normalize P = normalize S` and `0` otherwise. -/
theorem rankInner_greenTau_eq_ite_normalize
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) (hPK : ∃ x : K, aeval x P = 0)
    {S : k[X]} (hS : Irreducible S) (hS0 : S.coeff 0 ≠ 0) :
    rankInner P.natDegree (greenTau T P) (greenTau T S) =
      if normalize P = normalize S then 1 else 0 := by
  rw [← natDegree_normalize (p := P), ← greenTau_normalize T P, ← greenTau_normalize T S]
  exact rankInner_greenTau (by simpa only [natDegree_normalize] using hT)
    ((associated_normalize P).irreducible hP) (monic_normalize hP.ne_zero)
    (coeff_zero_ne_zero_of_dvd (associated_normalize P).symm.dvd hP0)
    (hPK.imp fun x hx ↦ (aeval_normalize_eq_zero_iff x P).mpr hx)
    ((associated_normalize S).irreducible hS) (monic_normalize hS.ne_zero)
    (coeff_zero_ne_zero_of_dvd (associated_normalize S).symm.dvd hS0)

/-- If `P` is irreducible with `P(0) ≠ 0`, a root in `K`, and `s` is a multiset of irreducibles
with nonzero constant terms none of which is associate to `P`, then
`∂_{deg P, τ_P} (∏_{Q ∈ s} τ_Q) = 0` whenever `T` is injective on the `(|k| ^ deg P - 1)`-th
roots of unity. -/
theorem mulAdjoint_greenTau_prod_eq_zero
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) (hPK : ∃ x : K, aeval x P = 0)
    {s : Multiset k[X]}
    (hs : ∀ Q ∈ s, Irreducible Q ∧ Q.coeff 0 ≠ 0 ∧ normalize P ≠ normalize Q) :
    mulAdjoint P.natDegree (greenTau T P) (s.map (greenTau T)).prod = 0 := by
  induction s using Multiset.induction with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, mulAdjoint_one_of_ne_zero hP.natDegree_pos.ne']
  | cons Q s ih =>
    obtain ⟨hQ, hQ0, hPQ⟩ := hs Q (Multiset.mem_cons_self Q s)
    have h_inner : rankInner P.natDegree (greenTau T P) (greenTau T Q) = 0 := by
      rw [rankInner_greenTau_eq_ite_normalize hT hP hP0 hPK hQ hQ0, ite_eq_right hPQ]
    have h_tail : mulAdjoint P.natDegree (greenTau T P) (s.map (greenTau T)).prod = 0 :=
      ih fun R hR ↦ hs R (Multiset.mem_cons_of_mem hR)
    rw [Multiset.map_cons, Multiset.prod_cons,
      mulAdjoint_mul (isCuspidal_greenTau T P) hP.natDegree_pos.ne',
      mulAdjoint_of_isCuspidal (isCuspidal_greenTau T Q) hP.natDegree_pos.ne']
    simp [h_inner, h_tail]

/-- **Orthonormality of parabolic products of Green's cuspidal functions.** For finite sets `s, t`
of monic irreducibles over `k` with nonzero constant terms, such that every `P ∈ s` has a root in
`K` and `T` is injective on the `(|k| ^ deg P - 1)`-th roots of unity,
`⟨∏ P ∈ s, τ_P, ∏ Q ∈ t, τ_Q⟩_{∑ P ∈ s, deg P} = if s = t then 1 else 0`. -/
theorem rankInner_prod_greenTau {s t : Finset k[X]}
    (hT : ∀ P ∈ s, Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic ∧ P.coeff 0 ≠ 0 ∧ ∃ x : K, aeval x P = 0)
    (ht : ∀ Q ∈ t, Irreducible Q ∧ Q.Monic ∧ Q.coeff 0 ≠ 0) :
    rankInner (∑ P ∈ s, P.natDegree) (∏ P ∈ s, greenTau T P) (∏ Q ∈ t, greenTau T Q) =
      if s = t then 1 else 0 := by
  rw [rankInner_prod_of_isCuspidal s t (f := greenTau T) (d := Polynomial.natDegree)
    (fun P _ ↦ isCuspidal_greenTau T P) (fun P _ _ ha ↦ greenTau_eq_zero_of_dim_ne T P ha)
    (fun P hP ↦ (Finset.mem_union.mp hP).elim (fun h ↦ (hs P h).left) (fun h ↦ (ht P h).left)
      |>.natDegree_pos.ne')
    (fun P hP Q hQ hPQ ↦ by
      obtain ⟨hPi, hPm, hP0, hPK⟩ := hs P hP
      obtain ⟨hQi, hQm, hQ0⟩ := ht Q hQ
      rw [rankInner_greenTau (hT P hP) hPi hPm hP0 hPK hQi hQm hQ0, ite_eq_right hPQ])]
  by_cases hst : s = t
  · rw [ite_eq_left hst, ite_eq_left hst]
    refine Finset.prod_eq_one fun P hP ↦ ?_
    obtain ⟨hPi, hPm, hP0, hPK⟩ := hs P hP
    rw [rankInner_greenTau (hT P hP) hPi hPm hP0 hPK hPi hPm hP0, ite_eq_left rfl]
  · rw [ite_eq_right hst, ite_eq_right hst]

/-- Let `K` be an extension of the finite field `k` and `T` a multiplicative character of `K`,
injective on the `(|k| ^ deg P - 1)`-th roots of unity. For irreducible `P` with `P(0) ≠ 0` and
`P(1) ≠ 0` that has a root in `K` (for instance, `K` algebraically closed),
`∂_{deg P, τ_P} 𝟙 = 0`, that is, `⟨τ_P, 𝟙⟩_{deg P} = 0`. -/
theorem mulAdjoint_greenTau_constOne_eq_zero
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) (hP1 : P.eval 1 ≠ 0) (hPK : ∃ x : K, aeval x P = 0) :
    mulAdjoint P.natDegree (greenTau T P) constOne = 0 := by
  classical
  -- Compute with `L = k[X] / (P)`, embedded in `K` by a root `x` of `P`; `x ≠ 1` as `P(1) ≠ 0`.
  have := Fact.mk hP
  have := AdjoinRoot.finite_of_ne_zero hP.ne_zero
  obtain ⟨x, hx⟩ := hPK
  set φ := AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hx
  have hL : finrank k (AdjoinRoot P) = P.natDegree := finrank_quotient_span_eq_natDegree
  have hx1 := hP.pow_card_pow_natDegree_sub_one_eq_one hx hP0
  have hx_ne : x ≠ 1 := by
    rintro rfl
    exact hP1 ((algebraMap k K).injective (by simpa [aeval_def, eval₂_at_one] using hx))
  rw [mulAdjoint_constOne_eq_zero_iff, greenTau_eq T hP hx]
  simp only [rankInner_smul_left, rankInner_rankPart_left, ↓reduceIte, mul_eq_zero, map_eq_zero,
    pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
  rw [← hL, ← Module.natCard_eq_pow_finrank (K := k)] at hT hx1 ⊢
  -- `⟨C_{θ_x}, 𝟙⟩ = -𝔼 conj θ_x`, the pairing of `θ_x` with the trivial character `θ_1`.
  have hn0 : Nat.card (AdjoinRoot P) - 1 ≠ 0 := (Nat.sub_pos_of_lt Finite.one_lt_card).ne'
  have h_orth := T.expect_units_conj_thetaChar_mul_thetaChar (φ : AdjoinRoot P →* K) φ.injective
    hT hx1 (one_pow _)
  simp_rw [MonoidHom.coe_ofClass, T.thetaChar_one hn0, MulChar.one_apply ((Units.isUnit _).map _),
    mul_one, ite_eq_right hx_ne] at h_orth
  rw [rankInner_greenCuspidal_constOne _ φ, neg_eq_zero, ← h_orth]
  -- The two means differ only in their `Fintype (AdjoinRoot P)ˣ` instances, one from `classical`
  -- and one from `Fintype.ofFinite`; `Fintype (AdjoinRoot P)ˣ` is a subsingleton.
  exact congrArg (Finset.expect · _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))

/-- For any multiset `s` of irreducible polynomials in `k[X]` with nonzero constant terms,
`P(1) ≠ 0`, roots in `K`, and `T` injective on the `(|k| ^ deg P - 1)`-th roots of unity, pairing
with `∏_{P ∈ s} τ_P` is invariant under right multiplication by `𝟙`. -/
theorem rankInner_prod_greenTau_mul_constOne (T : MulChar K ℂ) {s : Multiset k[X]}
    (hT : ∀ P ∈ s, Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (h_irred : ∀ P ∈ s, Irreducible P) (h_coeff : ∀ P ∈ s, P.coeff 0 ≠ 0)
    (h_eval : ∀ P ∈ s, P.eval 1 ≠ 0) (h_root : ∀ P ∈ s, ∃ x : K, aeval x P = 0)
    (r : ℕ) (A : HallAlgebra k) :
    rankInner r (s.map (greenTau T)).prod (A * constOne) =
      rankInner r (s.map (greenTau T)).prod A :=
  rankInner_prod_mul_constOne (d := Polynomial.natDegree) (fun P _ ↦ isCuspidal_greenTau T P)
    (fun P _ _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc)
    (fun P hP ↦ (mulAdjoint_constOne_eq_zero_iff P.natDegree (greenTau T P)).mp
      (mulAdjoint_greenTau_constOne_eq_zero (hT P hP) (h_irred P hP) (h_coeff P hP)
        (h_eval P hP) (h_root P hP))) r A

end Orthonormality

end TauCeti.HallAlgebra
