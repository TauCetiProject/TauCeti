/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal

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
vanishing off degree `deg P` (`greenTau_eq_zero_of_dim_ne`, `rankPart_greenTau`), cuspidality
(`isCuspidal_greenTau`), compatibility of `greenCuspidal` in any positive rank `n` with powering a
`(q ^ n - 1)`-th root of unity (`rankPart_greenCuspidal_thetaChar_pow`), and independence of `τ_P`
from the choice of root `x ∈ K` when `K` is algebraically closed and `P` is irreducible
(`greenTau_eq`).

## Main definitions

* `TauCeti.HallAlgebra.greenTau`: Green's cuspidal function `τ_P = (-1)^d • (C_{θ_x})|_d`.

## Main results

* `TauCeti.HallAlgebra.greenTau_eq_zero_of_dim_ne`: `τ_P` vanishes on classes of
  dimension `≠ deg P`.
* `TauCeti.HallAlgebra.rankPart_greenTau`: `τ_P` is supported on the classes of dimension `deg P`.
* `TauCeti.HallAlgebra.isCuspidal_greenTau`: `τ_P` is cuspidal.
* `TauCeti.HallAlgebra.rankPart_greenCuspidal_thetaChar_pow`: in rank `n ≠ 0`, for any
  `(q ^ n - 1)`-th root of unity `x ∈ K` and `a ≠ 0`, replacing `x` by `x ^ a` agrees with
  composing `θ_x` with `z ↦ z ^ a`.
* `TauCeti.HallAlgebra.greenTau_eq`: for irreducible `P` and algebraically closed
  `K`, any root `x ∈ K` of `P` yields the same function `τ_P`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.greenTau`, `New.isCuspidal_greenTau`, `New.greenTau_eq_zero_of_dim_ne`,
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

/-- Green's cuspidal function `τ_P` is supported on the classes of dimension `deg P`. -/
@[simp]
theorem rankPart_greenTau (T : MulChar K ℂ) (P : k[X]) :
    rankPart P.natDegree (greenTau T P) = greenTau T P :=
  (rankPart_eq_self_iff _ _).mpr fun _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc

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

/-- For an irreducible polynomial `P ∈ k[X]` and an algebraically closed extension `K`, any root
`x ∈ K` of `P` may replace the chosen root in `TauCeti.HallAlgebra.greenTau T P`. -/
theorem greenTau_eq [IsAlgClosed K] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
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

end TauCeti.HallAlgebra
