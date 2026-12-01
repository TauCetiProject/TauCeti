/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus

import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Green's cuspidal functions `τ_P` attached to irreducible polynomials

Let `k` be a finite field with `q` elements, `K` a field extension of `k`, and `T : MulChar K ℂ` a
multiplicative character. For a polynomial `P ∈ k[X]` of degree `d`, let `x ∈ K` be chosen via
`Classical.epsilon` among the roots of `P` in `K` (so `x` is a root of `P` whenever `P` has a root
in `K`, for instance when `K` is algebraically closed and `P` is nonconstant; otherwise `x` is
arbitrary and the value is
unspecified), and let `θ_x = T.thetaChar (q ^ d - 1) x` be the root-indexed character from
`TauCeti.NumberTheory.MulChar.ThetaChar`. **Green's cuspidal function** of `P` is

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
function `𝟙` when also `P(1) ≠ 0` (`mulAdjoint_greenTau_constOne`). These are the inputs from
which the characters of labels, products of the `τ_P`, are shown to be orthonormal irreducible
characters.

## Main definitions

* `TauCeti.HallAlgebra.greenTau`: Green's cuspidal function `τ_P = (-1)^d • (C_{θ_x})|_d`.

## Main results

* `TauCeti.HallAlgebra.greenTau_eq_zero_of_dim_ne`: `τ_P` vanishes on classes of
  dimension `≠ deg P`.
* `TauCeti.HallAlgebra.isCuspidal_greenTau`: `τ_P` is cuspidal.
* `TauCeti.HallAlgebra.rankPart_greenCuspidal_thetaChar_pow`: in rank `n ≠ 0`, for any
  `(q ^ n - 1)`-th root of unity `x ∈ K` and `a ≠ 0`, replacing `x` by `x ^ a` agrees with
  composing `θ_x` with `z ↦ z ^ a`.
* `TauCeti.HallAlgebra.greenTau_eq`: for irreducible `P`, any root `x ∈ K` of `P` yields the
  same function `τ_P`.
* `TauCeti.HallAlgebra.rankInner_greenTau`: orthonormality,
  `⟨τ_P, τ_S⟩_{deg P} = if P = S then 1 else 0`.
* `TauCeti.HallAlgebra.mulAdjoint_greenTau_constOne`: if `P(1) ≠ 0`, then
  `∂_{deg P, τ_P} 𝟙 = 0`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.greenTau`, `New.isCuspidal_greenTau`, `New.greenTau_eq_zero_of_dim_ne`,
  `New.rankInner_greenTau`,
  `New.rankPart_greenCuspidal_pow`, and `New.greenTau_eq`.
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

/-- Green's cuspidal function `τ_P` is cuspidal. -/
theorem isCuspidal_greenTau [Fintype k] (T : MulChar K ℂ) (P : k[X]) :
    (greenTau T P).IsCuspidal :=
  ((isCuspidal_greenCuspidal K _).rankPart P.natDegree).smul _

/-- In any positive rank `n`, for a `(|k| ^ n - 1)`-th root of unity `x ∈ K` and `a ≠ 0`, replacing
`x` by `x ^ a` in `T.thetaChar (|k| ^ n - 1)` has the same effect on `greenCuspidal` as composing
with `z ↦ z ^ a`. -/
theorem rankPart_greenCuspidal_thetaChar_pow (T : MulChar K ℂ) {n : ℕ} (hn : n ≠ 0) {x : K}
    (hx : x ^ (Nat.card k ^ n - 1) = 1) {a : ℕ} (ha : a ≠ 0) :
    rankPart n (greenCuspidal (k := k) K (T.thetaChar (Nat.card k ^ n - 1) (x ^ a))) =
      rankPart n (greenCuspidal (k := k) K
        fun z : K ↦ T.thetaChar (Nat.card k ^ n - 1) x (z ^ a)) := by
  have := Fintype.ofFinite k
  have hQ : 2 ≤ Nat.card k ^ n := Nat.one_lt_pow hn Finite.one_lt_card
  ext c
  rw [← ofEnd_rep c, rankPart_apply, rankPart_apply, dim_ofEnd, Module.finrank_fin_fun]
  by_cases hc : c.dim = n
  · simp only [hc, ↓reduceIte]
    refine (greenCuspidal_ofEnd_eq_mul (a := 1) fun z _ hz_fix ↦ ?_).trans (one_mul _)
    by_cases hz : z = 0
    · simp [hz, zero_pow ha, MulChar.map_zero]
    · have hz_fix' : z ^ Nat.card k ^ n = z := by
        simpa [Module.finrank_fin_fun, Nat.card_eq_fintype_card, hc] using hz_fix
      have hz_pow : z ^ (Nat.card k ^ n - 1) = 1 :=
        pow_sub_one_eq_one_of_pow_eq_self hz hz_fix'
      have h_theta := T.thetaChar_eq_apply_norm_pow hQ one_ne_zero a hx (by simpa using hz_pow)
      simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero] at h_theta
      rw [one_mul, h_theta, ← map_pow]
  · simp only [hc, ↓reduceIte]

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

/-! ### Orthonormality

The proofs pair `τ_P` with `τ_S` through the Leibniz rule for the cuspidal `C_{θ_x}` and the torus
identity (`TauCeti.HallAlgebra.rankInner_greenCuspidal_greenCuspidal`), for a finite extension `L`
of `k` of degree `deg P` embedded in `K`. This turns the inner product into means over `Lˣ` of
products of the characters `θ`, which are evaluated by their orthogonality
(`MulChar.expect_conj_thetaChar_mul_thetaChar`). -/

section Orthonormality

open Module ComplexConjugate
open scoped BigOperators

attribute [local instance low] Fintype.ofFinite

variable {T : MulChar K ℂ} {P : k[X]}

omit [Finite k] in
/-- The orthogonality of the characters `θ_x` on the units of a finite extension `L` of `k`
embedded in `K`, indexed by the `(|k| ^ [L : k] - 1)`-th roots of unity. -/
private theorem expect_units_conj_thetaChar_mul_thetaChar [DecidableEq K] {L : Type*} [Field L]
    [Finite L] [Algebra k L] (φ : L →ₐ[k] K)
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ finrank k L - 1) = 1}) {x y : K}
    (hx : x ^ (Nat.card k ^ finrank k L - 1) = 1) (hy : y ^ (Nat.card k ^ finrank k L - 1) = 1) :
    𝔼 z : Lˣ, conj (T.thetaChar (Nat.card k ^ finrank k L - 1) x (φ z)) *
        T.thetaChar (Nat.card k ^ finrank k L - 1) y (φ z) =
      if x = y then 1 else 0 := by
  have hn : Nat.card Lˣ = Nat.card k ^ finrank k L - 1 := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := k)]
  rw [← hn] at hT hx hy ⊢
  simpa using T.expect_conj_thetaChar_mul_thetaChar ((φ : L →* K).comp (Units.coeHom L))
    (fun a b hab ↦ Units.ext (φ.injective hab)) hT hx hy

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
  have hx1 := TauCeti.FiniteField.pow_card_pow_natDegree_sub_one_eq_one hP hx hP0
  have hy1 := TauCeti.FiniteField.pow_card_pow_natDegree_sub_one_eq_one hS hy hS0
  rw [hdeg, ← Nat.card_eq_fintype_card] at hy1
  rw [← Nat.card_eq_fintype_card] at hx1
  -- Pass to `⟨C_{θ_x}, C_{θ_y}⟩` in rank `[L : k]`, where the two signs `(-1) ^ deg P` cancel.
  have h_sign : conj ((-1 : ℂ) ^ P.natDegree) * (-1) ^ P.natDegree = 1 := by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    simp
  rw [greenTau_eq T hP hx, greenTau_eq T hS hy, hdeg, rankInner_smul_left,
    rankInner_smul_right, rankInner_rankPart_left, ite_eq_left rfl, rankInner_rankPart_right,
    ite_eq_left rfl, ← mul_assoc, h_sign, one_mul]
  rw [← hL] at hT hx1 hy1 ⊢
  rw [rankInner_greenCuspidal_greenCuspidal _ φ]
  simp_rw [Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- `θ_y (w ^ q ^ i) = θ_{y ^ q ^ i} w`, and the characters `θ` are orthogonal on `Lˣ`.
  have hn : Nat.card Lˣ = Nat.card k ^ finrank k L - 1 := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := k)]
  have hn0 : Nat.card k ^ finrank k L - 1 ≠ 0 := hn ▸ Nat.card_pos.ne'
  have hyi : (y ^ Nat.card k ^ i) ^ (Nat.card k ^ finrank k L - 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hy1, one_pow]
  have h_conj (z : Lˣ) : T.thetaChar (Nat.card k ^ finrank k L - 1) y (φ z ^ Nat.card k ^ i) =
      T.thetaChar (Nat.card k ^ finrank k L - 1) (y ^ Nat.card k ^ i) (φ z) := by
    have hz : φ z ^ (Nat.card k ^ finrank k L - 1) = 1 := by
      rw [← hn, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one',
        Units.val_one, map_one]
    rw [map_pow, T.thetaChar_comm hn0 hyi hz, map_pow, T.thetaChar_comm hn0 hz hy1]
  simp_rw [h_conj]
  exact expect_units_conj_thetaChar_mul_thetaChar φ hT hx1 hyi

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
  · have hPS : P ≠ S := by rintro rfl; exact hdeg rfl
    simp [greenTau, hPS, Ne.symm hdeg]
  -- Compute with `L = k[X] / (P)`, embedded in `K` by a root `x` of `P`. As `k[X] / (S)` has the
  -- same degree over `k`, it embeds in `L`, which gives a root `y` of `S` in `K`.
  have := Fact.mk hP
  have := Fact.mk hS
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k
  obtain ⟨x, hx⟩ := hPK
  set φ := AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hx
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := AdjoinRoot S)
    (L := AdjoinRoot P) (by
      rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank, (AdjoinRoot.powerBasis hS.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim, hdeg])
  set y := φ (f (AdjoinRoot.root S))
  have hy : aeval y S = 0 := by
    rw [aeval_algHom_apply, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      map_zero, map_zero]
  rw [rankInner_greenTau_eq_sum φ (AdjoinRoot.powerBasis hP.ne_zero).finrank hT hP hP0 hS hS0 hdeg
    hx hy]
  -- The sum counts `x` among the roots `y ^ q ^ i` of `S`. Being separable, `S` has `x` as a
  -- simple root if `S = P`, and not as a root otherwise.
  have h_count : ((S.aroots K).count x : ℂ) = if P = S then 1 else 0 := by
    split_ifs with hPS
    · subst hPS
      have h_nodup : (P.aroots K).Nodup :=
        nodup_roots (PerfectField.separable_of_irreducible hP).map
      rw [Multiset.count_eq_one_of_mem h_nodup (by simp [hP.ne_zero, hx]),
        Nat.cast_one]
    · refine Nat.cast_eq_zero.2 (Multiset.count_eq_zero.2 fun h_mem ↦ hPS ?_)
      rw [minpoly.eq_of_irreducible_of_monic hP hx hPm,
        minpoly.eq_of_irreducible_of_monic hS (mem_aroots.1 h_mem).2 hSm]
  rw [← h_count, TauCeti.FiniteField.aroots_eq_map_pow_card_pow hS hy, Multiset.count_map, hdeg,
    Finset.sum_boole, Finset.card_def, Finset.filter_val, Finset.range_val,
    Nat.card_eq_fintype_card]

/-- Let `K` be an extension of the finite field `k` and `T` a multiplicative character of `K`,
injective on the `(|k| ^ deg P - 1)`-th roots of unity. For irreducible `P` with `P(0) ≠ 0` and
`P(1) ≠ 0` that has a root in `K` (for instance, `K` algebraically closed),
`∂_{deg P, τ_P} 𝟙 = 0`, that is, `⟨τ_P, 𝟙⟩_{deg P} = 0`. -/
theorem mulAdjoint_greenTau_constOne
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) (hP1 : P.eval 1 ≠ 0) (hPK : ∃ x : K, aeval x P = 0) :
    mulAdjoint P.natDegree (greenTau T P) constOne = 0 := by
  classical
  -- Compute with `L = k[X] / (P)`, embedded in `K` by a root `x` of `P`; `x ≠ 1` as `P(1) ≠ 0`.
  have := Fact.mk hP
  have : Module.Finite k (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite k
  obtain ⟨x, hx⟩ := hPK
  have hL := (AdjoinRoot.powerBasis hP.ne_zero).finrank
  have hx1 := TauCeti.FiniteField.pow_card_pow_natDegree_sub_one_eq_one hP hx hP0
  rw [← Nat.card_eq_fintype_card] at hx1
  have hx_ne : x ≠ 1 := by
    rintro rfl
    exact hP1 ((algebraMap k K).injective (by simpa [aeval_def, eval₂_at_one] using hx))
  rw [mulAdjoint_constOne_eq_zero_iff, greenTau_eq T hP hx, rankInner_smul_left,
    rankInner_rankPart_left, ite_eq_left rfl, mul_eq_zero, map_eq_zero]
  refine .inr ?_
  rw [AdjoinRoot.powerBasis_dim] at hL
  rw [← hL] at hT hx1 ⊢
  -- `⟨C_{θ_x}, 𝟙⟩ = -𝔼 conj θ_x`, the pairing of `θ_x` with the trivial character `θ_1`.
  have hn0 : Nat.card k ^ finrank k (AdjoinRoot P) - 1 ≠ 0 := by
    rw [← Module.natCard_eq_pow_finrank (K := k), ← Nat.card_units]
    exact Nat.card_pos.ne'
  have h_orth := expect_units_conj_thetaChar_mul_thetaChar
    (AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hx) hT hx1 (one_pow _)
  simp_rw [T.thetaChar_one hn0, MulChar.one_apply ((Units.isUnit _).map _), mul_one,
    ite_eq_right hx_ne] at h_orth
  rw [rankInner_greenCuspidal_constOne _ (AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hx),
    h_orth, neg_zero]

end Orthonormality

end TauCeti.HallAlgebra
