/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic

/-!
# One-vector unitary positions

A **one-vector (`d = 0`) unitary position** `(v, i₀)` of `U(J)` in `U(J₁)` consists of a single
column vector `v₀ = v.col 0` with `⟨v₀, v₀⟩ = ±1` (from `IsUnitaryPosition.gram_last`) and an
isometry `i₀ : (n, J) → (N, J₁)` into its orthogonal complement. When `J₁` is Hermitian, the
framing matrix `w = fromCols i₀ v` satisfies `wᴴ * J₁ * w = fromBlocks J 0 0 (vᴴ * J₁ * v)`
(`TauCeti.IsUnitaryPosition.gram_fromCols`, proved for positions of any size).

This file proves the `d = 0` compression identity `g * i₀ = i₀ * (i₀† * g * i₀)` for any
`g ∈ U(J₁)` fixing `v` (`TauCeti.IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero`).
The general `fromBlocksInl` conjugation flag-lowering and induced-action lemmas live in
`TauCeti/LinearAlgebra/Matrix/IndefiniteUnitaryGroup/Position/Group.lean`, and the stabilizer
characterization is
`Matrix.unitaryGroupOf.sub_one_mul_toCols₂_eq_zero_iff_exists_conj_fromBlocksInl`.

## Main results

* `TauCeti.IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero`: any `g ∈ U(J₁)`
  fixing `v` satisfies `g * i₀ = i₀ * (i₀† * g * i₀)`.

## References

* H. He, *On the Gan–Gross–Prasad conjecture for `U(p, q)`*, Invent. Math. 209 (2017), 837–884.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `IsPosition.exists_conj_inl_eq` in
  `src/New/Appendix/DiscreteSeries/PositionGroup.lean`, generalized from `ℂ` and diagonal sign
  matrices to arbitrary `[Field K] [StarRing K]` and general Gram matrices.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of an invertible form `J` in `J₁`,
any `g ∈ U(J₁)` fixing `v` satisfies `g * i₀ = i₀ * (i₀† * g * i₀)`. -/
theorem IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero {N : Type*} [Fintype N]
    [DecidableEq N] {J₁ : Matrix N N K} {J : Matrix n n K} {v : Matrix N (Fin 1) K}
    {i₀ : Matrix N n K} (hP : IsUnitaryPosition J₁ J 0 v i₀) (hJu : IsUnit J.det)
    {g : unitaryGroupOf J₁}
    (hg : (((g : GL N K) : Matrix N N K) - 1) * v = 0) :
    ((g : GL N K) : Matrix N N K) * i₀ =
      i₀ * (formAdjoint J J₁ i₀ * ((g : GL N K) : Matrix N N K) * i₀) := by
  let G : Matrix N N K := ((g : GL N K) : Matrix N N K)
  have hGv : G * v = v := sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hGform : Gᴴ * J₁ * G = J₁ := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.mp g.property
  obtain ⟨W, hW⟩ := hP.exists_mul_fromCols_eq_one hJu
  have hright : fromCols i₀ v * W = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [hP.card_eq])).mp hW
  let T : Matrix (n ⊕ Fin 1) n K := W * (G * i₀)
  have hT : G * i₀ = i₀ * toRows₁ T + v * toRows₂ T := by
    conv_lhs => rw [← Matrix.one_mul (G * i₀), ← hright, Matrix.mul_assoc,
      ← fromRows_toRows (W * (G * i₀)), fromCols_mul_fromRows]
  have hrows2 : toRows₂ T = 0 := by
    have horth : (G * i₀)ᴴ * J₁ * v = 0 := by
      calc (G * i₀)ᴴ * J₁ * v = (G * i₀)ᴴ * J₁ * (G * v) := by rw [hGv]
        _ = i₀ᴴ * (Gᴴ * J₁ * G) * v := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hGform, hP.orthogonal]
    have hgram : (toRows₂ T)ᴴ * (vᴴ * J₁ * v) = 0 := by
      simpa [hT, conjTranspose_mul, Matrix.add_mul, Matrix.mul_assoc, hP.orthogonal] using horth
    have hgl := hP.gram_last
    rw [Fin.last_zero] at hgl
    ext a j
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    have hentry := congrFun₂ hgram j 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply] at hentry
    rcases hgl with h1 | h1 <;> rw [h1] at hentry <;> simpa using hentry
  have htop : formAdjoint J J₁ i₀ * G * i₀ = toRows₁ T := by
    rw [Matrix.mul_assoc, hT, hrows2, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc,
      hP.formAdjoint_mul_self hJu, Matrix.one_mul]
  rw [hT, hrows2, Matrix.mul_zero, add_zero, htop]

end TauCeti
