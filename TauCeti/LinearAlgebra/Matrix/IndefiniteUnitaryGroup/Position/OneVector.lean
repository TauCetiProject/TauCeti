/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# One-vector unitary positions

A **one-vector (`d = 0`) unitary position** `(v, i₀)` of `U(J)` in `U(J₁)` consists of a single
column vector `v₀ = v.col 0` with `⟨v₀, v₀⟩ = ±1` (from `IsUnitaryPosition.gram_last`) and an
isometry `i₀ : (n, J) → (N, J₁)` into its orthogonal complement. Under the extra hypothesis
`⟨v₀, v₀⟩ = 1` (and `J₁.IsHermitian`), the framing matrix
`w = fromCols i₀ (replicateCol Unit (v.col 0))` satisfies `wᴴ * J₁ * w = fromBlocks J 0 0 1`
(`TauCeti.IsUnitaryPosition.gram_fromCols`).

Combined with the general `Matrix.unitaryGroupOf.fromBlocksInl` conjugation identities in
`TauCeti/LinearAlgebra/Matrix/UnitaryGroup/OrthogonalSum.lean`, this file records the flag-lowering
and induced-action properties of `w * fromBlocksInl J D g * w⁻¹ - 1`
(`TauCeti.lowersFlag_conj_fromBlocksInl_sub_one`,
`TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one`) as well as the compression identity
`g * i₀ = i₀ * (i₀† * g * i₀)` for any `g ∈ U(J₁)` fixing `v`
(`TauCeti.IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero`).

## Main results

* `TauCeti.lowersFlag_conj_fromBlocksInl_sub_one`,
  `TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one`: `w * fromBlocksInl J D g * w⁻¹ - 1` lowers
  the one-vector flag with sum `0` and induces `g - 1` on `i₀`.
* `TauCeti.IsUnitaryPosition.gram_fromCols`: `fromCols i₀ (replicateCol Unit (v.col 0))` sends a
  Hermitian ambient form `J₁` to `fromBlocks J 0 0 1` when `⟨v₀, v₀⟩ = 1`.
* `TauCeti.IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero`: any `g ∈ U(J₁)`
  fixing `v` satisfies `g * i₀ = i₀ * (i₀† * g * i₀)`.

## References

* H. He, *On the Gan–Gross–Prasad conjecture for `U(p, q)`*, Invent. Math. 209 (2017), 837–884.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.IsPosition.gram_fromCols`, `lowersFlag_conj_inl_sub_one`,
  `inducesOn_conj_inl_sub_one`, and `IsPosition.exists_conj_inl_eq` in
  `src/New/Appendix/DiscreteSeries/PositionGroup.lean`, generalized from `ℂ` and diagonal sign
  matrices to arbitrary `[Field K] [StarRing K]` and general Gram matrices using
  `Matrix.unitaryGroupOf.fromBlocksInl`.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- When `w ∈ U(fromBlocks J 0 0 D)` has second column block `replicateCol Unit (v.col 0)`,
the difference `w * fromBlocksInl J D g * w⁻¹ - 1` lowers the one-vector flag `v` with sum `0`. -/
theorem lowersFlag_conj_fromBlocksInl_sub_one {J : Matrix n n K} {D : Matrix Unit Unit K}
    {v : Matrix (n ⊕ Unit) (Fin 1) K} {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K).toCols₂ =
      replicateCol Unit (v.col 0))
    (g : unitaryGroupOf J) :
    LowersFlag v
      ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 D)) :
            GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1) 0 :=
  lowersFlag_iff.mpr ⟨0, fun a ↦ a.elim0, by
    rw [Matrix.mul_zero]; exact unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_eq_zero hw g,
    Finset.sum_of_isEmpty _⟩

/-- When `w ∈ U(fromBlocks J 0 0 D)` has first column block `i₀`, the difference
`w * fromBlocksInl J D g * w⁻¹ - 1` induces `g - 1` on the image of `i₀`. -/
theorem inducesModFlag_conj_fromBlocksInl_sub_one {J : Matrix n n K} {D : Matrix Unit Unit K}
    {v : Matrix (n ⊕ Unit) (Fin 1) K} {i₀ : Matrix (n ⊕ Unit) n K}
    {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K).toCols₁ = i₀)
    (g : unitaryGroupOf J) :
    InducesModFlag v i₀
      ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 D)) :
            GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1)
      (((g : GL n K) : Matrix n n K) - 1) := by
  have hw' : ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      fromCols i₀ ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K).toCols₂ := by
    rw [← hw, fromCols_toCols]
  exact inducesModFlag_iff.mpr ⟨0, by
    rw [Matrix.mul_zero, add_zero]
    exact (unitaryGroupOf.conj_fromBlocksInl_sub_one_mul_fromCols hw' g).1⟩

omit [DecidableEq n] in
/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of `J` in a Hermitian form `J₁` with
`⟨v₀, v₀⟩ = 1`, the framing matrix `fromCols i₀ (replicateCol Unit (v.col 0))` pulls `J₁` back to
`fromBlocks J 0 0 1`. -/
theorem IsUnitaryPosition.gram_fromCols {N : Type*} [Fintype N] {J₁ : Matrix N N K}
    {J : Matrix n n K} {v : Matrix N (Fin 1) K} {i₀ : Matrix N n K}
    (hP : IsUnitaryPosition J₁ J 0 v i₀) (hJ₁ : J₁.IsHermitian)
    (hnorm : (vᴴ * J₁ * v) 0 0 = 1) :
    (fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * J₁ *
        fromCols i₀ (replicateCol Unit (v.col 0)) =
      fromBlocks J 0 0 (1 : Matrix Unit Unit K) := by
  have h12 : i₀ᴴ * J₁ * replicateCol Unit (v.col 0) = 0 := by
    ext a _; exact congrFun₂ hP.orthogonal a 0
  have h22 : (replicateCol Unit (v.col 0))ᴴ * J₁ * replicateCol Unit (v.col 0) = 1 := by
    ext _ _; exact hnorm
  rw [hJ₁.conjTranspose_fromCols_mul_mul_fromCols, hP.isometry, h12, conjTranspose_zero, h22]

/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of an invertible form `J` in `J₁`,
every matrix `M` factors through the columns of `fromCols i₀ v`. -/
private theorem IsUnitaryPosition.exists_eq_fromCols_mul {N p : Type*} [Fintype N] [DecidableEq N]
    {J₁ : Matrix N N K} {J : Matrix n n K} {v : Matrix N (Fin 1) K} {i₀ : Matrix N n K}
    (hP : IsUnitaryPosition J₁ J 0 v i₀) (hJu : IsUnit J.det) (M : Matrix N p K) :
    ∃ T : Matrix (n ⊕ Fin 1) p K, M = i₀ * toRows₁ T + v * toRows₂ T := by
  obtain ⟨W, hW⟩ := hP.exists_mul_fromCols_eq_one hJu
  have e : n ⊕ Fin 1 ≃ N := Fintype.equivOfCardEq (by simp [hP.card_eq])
  have hleft : W.submatrix id e * (fromCols i₀ v).submatrix e id = 1 := by
    simpa [Matrix.submatrix_mul_equiv] using hW
  have hright : fromCols i₀ v * W = 1 := by
    have h := mul_eq_one_comm.mp hleft
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ h (e.symm i) (e.symm j)
  refine ⟨W * M, ?_⟩
  conv_lhs => rw [← Matrix.one_mul M, ← hright, Matrix.mul_assoc, ← fromRows_toRows (W * M),
    fromCols_mul_fromRows]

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
  obtain ⟨T, hT⟩ := hP.exists_eq_fromCols_mul hJu (G * i₀)
  have hrows2 : toRows₂ T = 0 := by
    have horth : (G * i₀)ᴴ * J₁ * v = 0 := by
      calc (G * i₀)ᴴ * J₁ * v = (G * i₀)ᴴ * J₁ * (G * v) := by rw [hGv]
        _ = i₀ᴴ * (Gᴴ * J₁ * G) * v := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hGform, hP.orthogonal]
    have hgram : (toRows₂ T)ᴴ * (vᴴ * J₁ * v) = 0 := by
      rw [hT, conjTranspose_add, Matrix.add_mul, Matrix.add_mul, conjTranspose_mul,
        conjTranspose_mul] at horth
      have hterm : (toRows₁ T)ᴴ * i₀ᴴ * J₁ * v = 0 := by
        rw [Matrix.mul_assoc _ i₀ᴴ, Matrix.mul_assoc, hP.orthogonal, Matrix.mul_zero]
      rwa [hterm, zero_add, Matrix.mul_assoc _ vᴴ, Matrix.mul_assoc] at horth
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
