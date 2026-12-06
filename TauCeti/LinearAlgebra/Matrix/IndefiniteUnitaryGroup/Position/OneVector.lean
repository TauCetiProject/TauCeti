/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum

/-!
# One-vector unitary positions and block-inclusion conjugation

For Gram matrices `A` on `m` and `D` on `n`, `Matrix.unitaryGroupOf.fromBlocksInl A D` is the
left factor embedding `U(A) →* U(fromBlocks A 0 0 D)` sending `g ↦ diag(g, 1)`. Conjugating
`fromBlocksInl A D g` by any `w ∈ U(fromBlocks A 0 0 D)` satisfies
`w * diag(g, 1) * w⁻¹ - 1 = w * diag(g - 1, 0) * w⁻¹` (`TauCeti.conj_fromBlocksInl_sub_one`).

A **one-vector (`d = 0`) unitary position** `(v, i₀)` of `U(J)` in `U(J₁)` consists of a single
column vector `v₀ = v.col 0` with `⟨v₀, v₀⟩ = ±1` (from `IsUnitaryPosition.gram_last`) and an
isometry `i₀ : (n, J) → (N, J₁)` into its orthogonal complement. Under the extra hypothesis
`⟨v₀, v₀⟩ = 1` (and `J₁.IsHermitian`), the framing matrix
`w = fromCols i₀ (replicateCol Unit (v.col 0))` satisfies `wᴴ * J₁ * w = fromBlocks J 0 0 1`
(`TauCeti.IsUnitaryPosition.gram_fromCols`). When `w ∈ U(fromBlocks J 0 0 D)` has second column
block `replicateCol Unit (v.col 0)` and `D` is left-regular, the conjugates
`w * fromBlocksInl J D y * w⁻¹` are precisely the elements of `U(fromBlocks J 0 0 D)` fixing `v`
(`TauCeti.sub_one_mul_eq_zero_iff_exists_conj_fromBlocksInl`), and their differences with `1`
lower the one-vector flag with sum `0` and induce `y - 1` on `i₀`
(`TauCeti.lowersFlag_conj_fromBlocksInl_sub_one`,
`TauCeti.inducesModFlag_conj_fromBlocksInl_sub_one`).

## Main results

* `TauCeti.conj_fromBlocksInl_sub_one`, `TauCeti.conj_fromBlocksInl_sub_one_mul`:
  identities for `w * fromBlocksInl A D g * w⁻¹ - 1`.
* `TauCeti.conj_fromBlocksInl_sub_one_mul_eq_zero`: `w * fromBlocksInl J D g * w⁻¹` fixes `v`.
* `TauCeti.sub_one_mul_eq_zero_iff_exists_conj_fromBlocksInl`: for left-regular `D`,
  `g ∈ U(fromBlocks J 0 0 D)` fixes `v` if and only if `g = w * fromBlocksInl J D y * w⁻¹`
  for some `y ∈ U(J)`.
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
  `New.DiscreteSeries.IsPosition.gram_fromCols`, `conj_inl_sub_one`, `conj_inl_sub_one_mul`,
  `lowersFlag_conj_inl_sub_one`, `inducesOn_conj_inl_sub_one`, and `IsPosition.exists_conj_inl_eq`
  in `src/New/Appendix/DiscreteSeries/PositionGroup.lean`, generalized from `ℂ` and diagonal sign
  matrices to arbitrary rings/fields with involution and general Gram matrices.
-/

public section

open Matrix

namespace TauCeti

section Ring

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Ring R] [StarRing R]

/-- For `w ∈ U(fromBlocks A 0 0 D)` and `g ∈ U(A)`,
`w * diag(g, 1) * w⁻¹ - 1 = w * diag(g - 1, 0) * w⁻¹`. -/
theorem conj_fromBlocksInl_sub_one {A : Matrix m m R} {D : Matrix n n R}
    (w : unitaryGroupOf (fromBlocks A 0 0 D)) (g : unitaryGroupOf A) :
    (((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1 =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 *
        (((w⁻¹ : unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) := by
  have hblock :
      ((unitaryGroupOf.fromBlocksInl A D g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1 =
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 := by
    rw [unitaryGroupOf.coe_fromBlocksInl, coe_fromBlocksGL]
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  rw [← hblock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp [Matrix.mul_assoc]

/-- For `w ∈ U(fromBlocks A 0 0 D)` and `g ∈ U(A)`,
`(w * diag(g, 1) * w⁻¹ - 1) * w = w * diag(g - 1, 0)`. -/
theorem conj_fromBlocksInl_sub_one_mul {A : Matrix m m R} {D : Matrix n n R}
    (w : unitaryGroupOf (fromBlocks A 0 0 D)) (g : unitaryGroupOf A) :
    ((((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) *
        ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) =
      ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) *
        fromBlocks (((g : GL m R) : Matrix m m R) - 1) 0 0 0 := by
  rw [conj_fromBlocksInl_sub_one w g, Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul,
    Matrix.mul_one]

/-- Splitting `(w * diag(g, 1) * w⁻¹ - 1) * w = w * diag(g - 1, 0)` by column blocks when
`w = fromCols i₀ u`. -/
private theorem conj_fromBlocksInl_sub_one_mul_fromCols {A : Matrix m m R} {D : Matrix n n R}
    {i₀ : Matrix (m ⊕ n) m R} {u : Matrix (m ⊕ n) n R}
    {w : unitaryGroupOf (fromBlocks A 0 0 D)}
    (hw : ((w : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) = fromCols i₀ u)
    (g : unitaryGroupOf A) :
    ((((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) * i₀ =
      i₀ * (((g : GL m R) : Matrix m m R) - 1) ∧
    ((((w * unitaryGroupOf.fromBlocksInl A D g * w⁻¹ :
        unitaryGroupOf (fromBlocks A 0 0 D)) :
          GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R) - 1) * u = 0 := by
  have heq := conj_fromBlocksInl_sub_one_mul w g
  rw [hw, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at heq
  simpa using heq

/-- When `w ∈ U(fromBlocks J 0 0 D)` has second column block `replicateCol Unit (v.col 0)`,
the conjugate `w * fromBlocksInl J D g * w⁻¹` fixes `v`. -/
theorem conj_fromBlocksInl_sub_one_mul_eq_zero {J : Matrix n n R} {D : Matrix Unit Unit R}
    {v : Matrix (n ⊕ Unit) (Fin 1) R} {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toCols₂ =
      replicateCol Unit (v.col 0))
    (g : unitaryGroupOf J) :
    ((((w * unitaryGroupOf.fromBlocksInl J D g * w⁻¹ :
        unitaryGroupOf (fromBlocks J 0 0 D)) :
          GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R) - 1) * v = 0 := by
  have hw' : ((w : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R) =
      fromCols ((w : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toCols₁
        (replicateCol Unit (v.col 0)) := by
    rw [← hw, fromCols_toCols]
  have hvec := (conj_fromBlocksInl_sub_one_mul_fromCols hw' g).2
  ext i b
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  simpa [Matrix.mul_apply, replicateCol] using congrFun₂ hvec i ()

/-- When `D` is left-regular and `w ∈ U(fromBlocks J 0 0 D)` has second column block
`replicateCol Unit (v.col 0)`, an element `g ∈ U(fromBlocks J 0 0 D)` fixes `v`
(`(g - 1) * v = 0`) if and only if `g = w * fromBlocksInl J D y * w⁻¹` for some `y ∈ U(J)`. -/
theorem sub_one_mul_eq_zero_iff_exists_conj_fromBlocksInl {J : Matrix n n R}
    {D : Matrix Unit Unit R} (hD : IsLeftRegular D)
    {v : Matrix (n ⊕ Unit) (Fin 1) R} {w : unitaryGroupOf (fromBlocks J 0 0 D)}
    (hw : ((w : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R).toCols₂ =
      replicateCol Unit (v.col 0))
    {g : unitaryGroupOf (fromBlocks J 0 0 D)} :
    (((g : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R) - 1) * v = 0 ↔
      ∃ y : unitaryGroupOf J, w * unitaryGroupOf.fromBlocksInl J D y * w⁻¹ = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ conj_fromBlocksInl_sub_one_mul_eq_zero hw y⟩
  let W : Matrix (n ⊕ Unit) (n ⊕ Unit) R := ((w : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R)
  let G : Matrix (n ⊕ Unit) (n ⊕ Unit) R := ((g : GL (n ⊕ Unit) R) : Matrix (n ⊕ Unit) (n ⊕ Unit) R)
  have hGv : G * v = v := sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hGu : G * W.toCols₂ = W.toCols₂ := by
    rw [hw]; ext i _; simpa [Matrix.mul_apply, replicateCol] using congrFun₂ hGv i 0
  have hcols : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks J 0 0 D)) : GL (n ⊕ Unit) R) :
      Matrix (n ⊕ Unit) (n ⊕ Unit) R).toCols₂ = fromRows 0 1 := by
    have hmul : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks J 0 0 D)) : GL (n ⊕ Unit) R) :
        Matrix (n ⊕ Unit) (n ⊕ Unit) R) =
        (((w⁻¹ : unitaryGroupOf (fromBlocks J 0 0 D)) : GL (n ⊕ Unit) R) :
          Matrix (n ⊕ Unit) (n ⊕ Unit) R) * (G * W) := by simp [G, W, Matrix.mul_assoc]
    have h1 : (((w⁻¹ * g * w : unitaryGroupOf (fromBlocks J 0 0 D)) : GL (n ⊕ Unit) R) :
        Matrix (n ⊕ Unit) (n ⊕ Unit) R).toCols₂ =
        (((w⁻¹ : unitaryGroupOf (fromBlocks J 0 0 D)) : GL (n ⊕ Unit) R) :
          Matrix (n ⊕ Unit) (n ⊕ Unit) R) * (G * W.toCols₂) := by
      rw [hmul]; ext i j; simp [toCols₂, Matrix.mul_apply]
    rw [h1, hGu]
    ext (i | i) j
    · simpa [W, toCols₂, Matrix.mul_apply, Matrix.one_apply] using
        congrFun₂ (Units.inv_mul (w : GL (n ⊕ Unit) R)) (Sum.inl i) (Sum.inr j)
    · simpa [W, toCols₂, Matrix.mul_apply, Matrix.one_apply] using
        congrFun₂ (Units.inv_mul (w : GL (n ⊕ Unit) R)) (Sum.inr i) (Sum.inr j)
  obtain ⟨y, hy⟩ := (unitaryGroupOf.mem_range_fromBlocksInl_iff hD).2 hcols
  exact ⟨y, by rw [hy]; group⟩

end Ring

section Field

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- When `w = fromCols i₀ (replicateCol Unit (v.col 0))`, the difference
`w * fromBlocksInl J D g * w⁻¹ - 1` lowers the one-vector flag `v` with sum `0`. -/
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
    rw [Matrix.mul_zero]; exact conj_fromBlocksInl_sub_one_mul_eq_zero hw g,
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
    rw [Matrix.mul_zero, add_zero]; exact (conj_fromBlocksInl_sub_one_mul_fromCols hw' g).1⟩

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
  let u : Matrix N Unit K := replicateCol Unit (v.col 0)
  have horth : vᴴ * J₁ * i₀ = 0 := hP.conjTranspose_mul_mul_eq_zero hJ₁
  have hblocks : (fromCols i₀ u)ᴴ * J₁ * fromCols i₀ u =
      fromBlocks (i₀ᴴ * J₁ * i₀) (i₀ᴴ * J₁ * u) (uᴴ * J₁ * i₀) (uᴴ * J₁ * u) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols,
      fromRows_mul, fromRows_mul, ← fromCols_fromRows_eq_fromBlocks]
  have h12 : i₀ᴴ * J₁ * u = 0 := by ext a _; exact congrFun₂ hP.orthogonal a 0
  have h21 : uᴴ * J₁ * i₀ = 0 := by ext _ b; exact congrFun₂ horth 0 b
  have h22 : uᴴ * J₁ * u = 1 := by ext _ _; exact hnorm
  rw [hblocks, hP.isometry, h12, h21, h22]

/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of an invertible form `J` in `J₁`,
the columns of `fromCols i₀ (replicateCol Unit (v.col 0))` span `K^N`, so every matrix `M`
factors through them. -/
private theorem IsUnitaryPosition.exists_eq_fromCols_mul {N p : Type*} [Fintype N] [DecidableEq N]
    {J₁ : Matrix N N K} {J : Matrix n n K} {v : Matrix N (Fin 1) K} {i₀ : Matrix N n K}
    (hP : IsUnitaryPosition J₁ J 0 v i₀) (hJu : IsUnit J.det) (M : Matrix N p K) :
    ∃ T : Matrix (n ⊕ Unit) p K, M = i₀ * toRows₁ T + replicateCol Unit (v.col 0) * toRows₂ T := by
  let u : Matrix N Unit K := replicateCol Unit (v.col 0)
  let W : Matrix N (n ⊕ Unit) K := fromCols i₀ u
  have e : n ⊕ Unit ≃ N := Fintype.equivOfCardEq (by simp [hP.card_eq])
  have h12 : i₀ᴴ * J₁ * u = 0 := by ext a _; exact congrFun₂ hP.orthogonal a 0
  have hW_gram : Wᴴ * J₁ * W = fromBlocks J 0 (uᴴ * J₁ * i₀) (uᴴ * J₁ * u) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols,
      fromRows_mul, fromRows_mul, ← fromCols_fromRows_eq_fromBlocks, hP.isometry, h12]
  have hu_det : IsUnit (uᴴ * J₁ * u).det := by
    have hgl := hP.gram_last
    rw [Fin.last_zero] at hgl
    have hdet : (uᴴ * J₁ * u).det = (vᴴ * J₁ * v) 0 0 := by
      simp [Matrix.det_unique, u, Matrix.mul_apply, replicateCol]
    rw [hdet]; rcases hgl with h1 | h1 <;> simp [h1]
  have hW_unit : IsUnit (W.submatrix e id).det := by
    have hprod : (W.submatrix e id)ᴴ * J₁.submatrix e e * W.submatrix e id = Wᴴ * J₁ * W := by
      ext a b
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      exact Fintype.sum_equiv e _ _ fun _ ↦ by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hdet : IsUnit ((W.submatrix e id)ᴴ * J₁.submatrix e e * W.submatrix e id).det := by
      rw [hprod, hW_gram, Matrix.det_fromBlocks_zero₁₂]; exact hJu.mul hu_det
    rw [Matrix.det_mul] at hdet
    exact isUnit_of_mul_isUnit_right hdet
  refine ⟨(W.submatrix e id)⁻¹ * M.submatrix e id, ?_⟩
  have h1 : W.submatrix e id * ((W.submatrix e id)⁻¹ * M.submatrix e id) = M.submatrix e id := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hW_unit, Matrix.one_mul]
  have h2 : W * ((W.submatrix e id)⁻¹ * M.submatrix e id) = M := by
    ext i j; simpa [Matrix.mul_apply] using congrFun₂ h1 (e.symm i) j
  conv_lhs =>
    rw [← h2, ← fromRows_toRows ((W.submatrix e id)⁻¹ * M.submatrix e id), fromCols_mul_fromRows]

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
  let u : Matrix N Unit K := replicateCol Unit (v.col 0)
  have hGv : G * v = v := sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hGu : G * u = u := by
    ext i _; simpa [u, Matrix.mul_apply, replicateCol] using congrFun₂ hGv i 0
  have hGform : Gᴴ * J₁ * G = J₁ := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.mp g.property
  have h12 : i₀ᴴ * J₁ * u = 0 := by ext a _; exact congrFun₂ hP.orthogonal a 0
  obtain ⟨T, hT⟩ := hP.exists_eq_fromCols_mul hJu (G * i₀)
  have hrows2 : toRows₂ T = 0 := by
    have horth : (G * i₀)ᴴ * J₁ * u = 0 := by
      calc (G * i₀)ᴴ * J₁ * u = (G * i₀)ᴴ * J₁ * (G * u) := by rw [hGu]
        _ = i₀ᴴ * (Gᴴ * J₁ * G) * u := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hGform, h12]
    have hgram : (toRows₂ T)ᴴ * (uᴴ * J₁ * u) = 0 := by
      rw [hT, conjTranspose_add, Matrix.add_mul, Matrix.add_mul, conjTranspose_mul,
        conjTranspose_mul] at horth
      have hterm : (toRows₁ T)ᴴ * i₀ᴴ * J₁ * u = 0 := by
        rw [Matrix.mul_assoc _ i₀ᴴ, Matrix.mul_assoc, h12, Matrix.mul_zero]
      rwa [hterm, zero_add, Matrix.mul_assoc _ uᴴ, Matrix.mul_assoc] at horth
    have hu1 : (uᴴ * J₁ * u) () () = (vᴴ * J₁ * v) 0 0 := by
      simp [u, Matrix.mul_apply, replicateCol]
    have hgl := hP.gram_last
    rw [Fin.last_zero] at hgl
    ext a j
    have hentry := congrFun₂ hgram j a
    rw [Matrix.mul_apply, Fintype.sum_unique, hu1, conjTranspose_apply] at hentry
    rcases hgl with h1 | h1 <;> rw [h1] at hentry <;> simpa using hentry
  have htop : formAdjoint J J₁ i₀ * G * i₀ = toRows₁ T := by
    rw [Matrix.mul_assoc, hT, hrows2, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc,
      hP.formAdjoint_mul_self hJu, Matrix.one_mul]
  rw [hT, hrows2, Matrix.mul_zero, add_zero, htop]

end Field

end TauCeti
