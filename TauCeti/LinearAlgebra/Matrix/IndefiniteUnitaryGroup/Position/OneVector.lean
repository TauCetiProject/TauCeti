/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position.Basic

/-!
# One-vector unitary positions and block-inclusion conjugation

For a Hermitian form `J` on `n`, extending `J` by a single unit-norm coordinate gives the block
form `J₁ = Matrix.fromBlocks J 0 0 (1 : Matrix Unit Unit K)` on `n ⊕ Unit`, with the block
inclusion `TauCeti.unitaryGroupOfInl J : Matrix.unitaryGroupOf J →* Matrix.unitaryGroupOf J₁`
sending `g ↦ g ⊕ 1`.

A **one-vector (`d = 0`) unitary position** `(v, i₀)` of `U(J)` in `U(J₁)` consists of a single
column vector `v₀ = v.col 0` with `⟨v₀, v₀⟩ = 1` and an isometry `i₀ : (n, J) → (n ⊕ Unit, J₁)`
into its orthogonal complement. Putting `w = fromCols i₀ (replicateCol Unit (v.col 0))` yields a
`J₁`-unitary matrix (`TauCeti.IsUnitaryPosition.gram_fromCols`) whose conjugation
`g ↦ w * (g ⊕ 1) * w⁻¹` embeds `U(J)` onto the stabilizer of `v₀` in `U(J₁)`
(`TauCeti.lowersFlag_conj_unitaryGroupOfInl_sub_one`,
`TauCeti.inducesModFlag_conj_unitaryGroupOfInl_sub_one`,
`TauCeti.IsUnitaryPosition.exists_conj_unitaryGroupOfInl_eq`).

## Main definitions and results

* `TauCeti.unitaryGroupOfInl`, `TauCeti.coe_unitaryGroupOfInl`: the block-inclusion homomorphism
  `Matrix.unitaryGroupOf J →* Matrix.unitaryGroupOf (Matrix.fromBlocks J 0 0 1)`.
* `TauCeti.IsUnitaryPosition.gram_fromCols`: `fromCols i₀ (replicateCol Unit (v.col 0))` preserves
  `fromBlocks J 0 0 1` when `⟨v₀, v₀⟩ = 1`.
* `TauCeti.conj_unitaryGroupOfInl_sub_one`, `TauCeti.conj_unitaryGroupOfInl_sub_one_mul`:
  identities for `w * (g ⊕ 1) * w⁻¹ - 1`.
* `TauCeti.lowersFlag_conj_unitaryGroupOfInl_sub_one`,
  `TauCeti.inducesModFlag_conj_unitaryGroupOfInl_sub_one`: `w * (g ⊕ 1) * w⁻¹ - 1` lowers the
  one-vector flag with sum `0` and induces `g - 1` on `i₀`.
* `TauCeti.IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero`,
  `TauCeti.IsUnitaryPosition.exists_conj_unitaryGroupOfInl_eq`: every element of `U(J₁)` fixing
  `v₀` has the form `w * (y ⊕ 1) * w⁻¹` with `y ∈ U(J)`.

## References

* H. He, *On the Gan–Gross–Prasad conjecture for `U(p, q)`*, Invent. Math. 209 (2017), 837–884.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  `New.DiscreteSeries.IsPosition.gram_fromCols`, `conj_inl_sub_one`, `conj_inl_sub_one_mul`,
  `lowersFlag_conj_inl_sub_one`, `inducesOn_conj_inl_sub_one`, and `IsPosition.exists_conj_inl_eq`
  in `src/New/Appendix/DiscreteSeries/PositionGroup.lean`, generalized from `ℂ` and diagonal sign
  matrices to arbitrary `[Field K] [StarRing K]` and invertible Hermitian Gram matrices `J`.
-/

public section

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The block-inclusion homomorphism `g ↦ g ⊕ 1` from `Matrix.unitaryGroupOf J` into
`Matrix.unitaryGroupOf (Matrix.fromBlocks J 0 0 (1 : Matrix Unit Unit K))`. -/
def unitaryGroupOfInl (J : Matrix n n K) :
    unitaryGroupOf J →* unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K)) :=
  MonoidHom.mk'
    (fun g ↦
      ⟨Units.mk
          (fromBlocks ((g : GL n K) : Matrix n n K) 0 0 (1 : Matrix Unit Unit K))
          (fromBlocks ((g⁻¹ : GL n K) : Matrix n n K) 0 0 (1 : Matrix Unit Unit K))
          (by simp [fromBlocks_multiply, ← fromBlocks_one])
          (by simp [fromBlocks_multiply, ← fromBlocks_one]),
        by
          have hg : ((g : GL n K) : Matrix n n K)ᴴ * J * ((g : GL n K) : Matrix n n K) = J := by
            simpa only [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose] using g.property
          rw [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose]
          simp [fromBlocks_conjTranspose, fromBlocks_multiply, hg]⟩)
    (fun g₁ g₂ ↦ by
      refine Subtype.ext (Units.ext ?_)
      simp [fromBlocks_multiply])

/-- The matrix underlying `unitaryGroupOfInl J g` is `fromBlocks g 0 0 1`. -/
@[simp] theorem coe_unitaryGroupOfInl (J : Matrix n n K) (g : unitaryGroupOf J) :
    ((unitaryGroupOfInl J g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      fromBlocks ((g : GL n K) : Matrix n n K) 0 0 (1 : Matrix Unit Unit K) := by
  simp [unitaryGroupOfInl]

omit [DecidableEq n] in
/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of `J` in `fromBlocks J 0 0 1` with
`⟨v₀, v₀⟩ = 1`, the matrix `(i₀, v₀)` preserves the form `fromBlocks J 0 0 1`. -/
theorem IsUnitaryPosition.gram_fromCols {J : Matrix n n K} {v : Matrix (n ⊕ Unit) (Fin 1) K}
    {i₀ : Matrix (n ⊕ Unit) n K}
    (hP : IsUnitaryPosition (fromBlocks J 0 0 (1 : Matrix Unit Unit K)) J 0 v i₀)
    (hJ : J.IsHermitian)
    (hnorm : (vᴴ * fromBlocks J 0 0 (1 : Matrix Unit Unit K) * v) 0 0 = 1) :
    (fromCols i₀ (replicateCol Unit (v.col 0)))ᴴ * fromBlocks J 0 0 (1 : Matrix Unit Unit K) *
        fromCols i₀ (replicateCol Unit (v.col 0)) =
      fromBlocks J 0 0 (1 : Matrix Unit Unit K) := by
  let J₁ : Matrix (n ⊕ Unit) (n ⊕ Unit) K := fromBlocks J 0 0 (1 : Matrix Unit Unit K)
  let u : Matrix (n ⊕ Unit) Unit K := replicateCol Unit (v.col 0)
  have hJ₁ : J₁.IsHermitian := by
    simp [J₁, Matrix.IsHermitian, fromBlocks_conjTranspose, hJ.eq]
  have horth : vᴴ * J₁ * i₀ = 0 := hP.conjTranspose_mul_mul_eq_zero hJ₁
  have hct : (fromCols i₀ u)ᴴ = fromRows i₀ᴴ uᴴ := by
    ext (a | a) b <;> simp [fromCols, fromRows]
    all_goals rfl
  have hblocks : (fromCols i₀ u)ᴴ * J₁ * fromCols i₀ u =
      fromBlocks (i₀ᴴ * J₁ * i₀) (i₀ᴴ * J₁ * u) (uᴴ * J₁ * i₀) (uᴴ * J₁ * u) := by
    rw [hct, fromRows_mul, mul_fromCols, fromRows_mul, fromRows_mul,
      ← fromCols_fromRows_eq_fromBlocks]
  have h12 : i₀ᴴ * J₁ * u = 0 := by
    ext a _; exact congrFun₂ hP.orthogonal a 0
  have h21 : uᴴ * J₁ * i₀ = 0 := by
    ext _ b; exact congrFun₂ horth 0 b
  have h22 : uᴴ * J₁ * u = 1 := by
    ext _ _; exact hnorm
  rw [hblocks, hP.isometry, h12, h21, h22]

/-- For `w ∈ U(J ⊕ 1)` and `g ∈ U(J)`, `w * (g ⊕ 1) * w⁻¹ - 1 = w * ((g - 1) ⊕ 0) * w⁻¹`. -/
theorem conj_unitaryGroupOfInl_sub_one {J : Matrix n n K}
    (w : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) (g : unitaryGroupOf J) :
    (((w * unitaryGroupOfInl J g * w⁻¹ :
        unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
          GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1 =
      ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) *
        fromBlocks (((g : GL n K) : Matrix n n K) - 1) 0 0 0 *
        (((w⁻¹ : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
          GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) := by
  have hblock :
      ((unitaryGroupOfInl J g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1 =
        fromBlocks (((g : GL n K) : Matrix n n K) - 1) 0 0 0 := by
    ext (a | a) (b | b) <;> simp [Matrix.one_apply]
  rw [← hblock, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp [Matrix.mul_assoc]

/-- For `w ∈ U(J ⊕ 1)` and `g ∈ U(J)`, `(w * (g ⊕ 1) * w⁻¹ - 1) * w = w * ((g - 1) ⊕ 0)`. -/
theorem conj_unitaryGroupOfInl_sub_one_mul {J : Matrix n n K}
    (w : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) (g : unitaryGroupOf J) :
    ((((w * unitaryGroupOfInl J g * w⁻¹ :
        unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
          GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1) *
        ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) *
        fromBlocks (((g : GL n K) : Matrix n n K) - 1) 0 0 0 := by
  rw [conj_unitaryGroupOfInl_sub_one w g, Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul,
    Matrix.mul_one]

/-- When `w = fromCols i₀ (replicateCol Unit (v.col 0))`, the conjugate `w * (g ⊕ 1) * w⁻¹` fixes
`v.col 0`: its difference with `1` lowers the one-vector flag `v` with sum `0`. -/
theorem lowersFlag_conj_unitaryGroupOfInl_sub_one {J : Matrix n n K}
    {v : Matrix (n ⊕ Unit) (Fin 1) K} {i₀ : Matrix (n ⊕ Unit) n K}
    {w : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))}
    (hw : ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : unitaryGroupOf J) :
    LowersFlag v
      ((((w * unitaryGroupOfInl J g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
            GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1) 0 := by
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) K :=
    (((w * unitaryGroupOfInl J g * w⁻¹ :
        unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
          GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1
  have hvec : Y * replicateCol Unit (v.col 0) = 0 := by
    have heq := conj_unitaryGroupOfInl_sub_one_mul w g
    rw [hw, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at heq
    simpa [Y] using heq.2
  refine lowersFlag_iff.mpr ⟨0, fun a ↦ a.elim0, ?_, Finset.sum_of_isEmpty _⟩
  rw [Matrix.mul_zero]
  ext i b
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  simpa [Matrix.mul_apply, replicateCol] using congrFun₂ hvec i ()

/-- When `w = fromCols i₀ (replicateCol Unit (v.col 0))`, `w * (g ⊕ 1) * w⁻¹ - 1` induces `g - 1`
on the image of `i₀`. -/
theorem inducesModFlag_conj_unitaryGroupOfInl_sub_one {J : Matrix n n K}
    {v : Matrix (n ⊕ Unit) (Fin 1) K} {i₀ : Matrix (n ⊕ Unit) n K}
    {w : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))}
    (hw : ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      fromCols i₀ (replicateCol Unit (v.col 0)))
    (g : unitaryGroupOf J) :
    InducesModFlag v i₀
      ((((w * unitaryGroupOfInl J g * w⁻¹ :
          unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
            GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1)
      (((g : GL n K) : Matrix n n K) - 1) := by
  set Y : Matrix (n ⊕ Unit) (n ⊕ Unit) K :=
    (((w * unitaryGroupOfInl J g * w⁻¹ :
        unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))) :
          GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1
  have himage : Y * i₀ = i₀ * (((g : GL n K) : Matrix n n K) - 1) := by
    have heq := conj_unitaryGroupOfInl_sub_one_mul w g
    rw [hw, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at heq
    simpa [Y] using heq.1
  exact inducesModFlag_iff.mpr ⟨0, by rw [Matrix.mul_zero, add_zero, himage]⟩

/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of `J` in `fromBlocks J 0 0 1`, any
`g ∈ U(J ⊕ 1)` fixing `v` satisfies `g * i₀ = i₀ * (i₀† * g * i₀)`. -/
theorem IsUnitaryPosition.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero {J : Matrix n n K}
    {v : Matrix (n ⊕ Unit) (Fin 1) K} {i₀ : Matrix (n ⊕ Unit) n K}
    (hP : IsUnitaryPosition (fromBlocks J 0 0 (1 : Matrix Unit Unit K)) J 0 v i₀)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    {g : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))}
    (hg : (((g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1) * v = 0) :
    ((g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) * i₀ =
      i₀ * (formAdjoint J (fromBlocks J 0 0 (1 : Matrix Unit Unit K)) i₀ *
        ((g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) * i₀) := by
  let J₁ : Matrix (n ⊕ Unit) (n ⊕ Unit) K := fromBlocks J 0 0 (1 : Matrix Unit Unit K)
  have hJ₁u : IsUnit J₁.det := by simpa [J₁, Matrix.det_fromBlocks_zero₂₁] using hJu
  have hJ₁ : J₁.IsHermitian := by
    simp [J₁, Matrix.IsHermitian, fromBlocks_conjTranspose, hJ.eq]
  let G : Matrix (n ⊕ Unit) (n ⊕ Unit) K := ((g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K)
  let M : Matrix n n K := formAdjoint J J₁ i₀ * G * i₀
  have hGv : G * v = v := sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hGform : Gᴴ * J₁ * G = J₁ := by
    simpa only [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose] using g.property
  have hvGi₀ : vᴴ * J₁ * (G * i₀) = 0 := by
    calc vᴴ * J₁ * (G * i₀) = (G * v)ᴴ * J₁ * (G * i₀) := by rw [hGv]
      _ = vᴴ * (Gᴴ * J₁ * G) * i₀ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGform, hP.conjTranspose_mul_mul_eq_zero hJ₁]
  have horth : (v.submatrix id Fin.castSucc)ᴴ * J₁ * (G * i₀) = 0 := by ext a; exact a.elim0
  obtain ⟨T, hT⟩ := hP.exists_eq_mul_of_orthogonal hJ₁ hJ₁u hJu horth
  have hT' : G * i₀ = i₀ * toRows₁ T + v * toRows₂ T := by
    conv_lhs => rw [hT, ← fromRows_toRows T, fromCols_mul_fromRows]
  have hrows2 : toRows₂ T = 0 := by
    have hgram : vᴴ * J₁ * v * toRows₂ T = 0 := by
      rwa [hT', Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hP.conjTranspose_mul_mul_eq_zero hJ₁, Matrix.zero_mul, zero_add] at hvGi₀
    ext a j
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    have hentry : (vᴴ * J₁ * v) 0 0 * toRows₂ T 0 j = 0 := by
      simpa [Matrix.mul_apply (M := vᴴ * J₁ * v)] using congrFun₂ hgram 0 j
    have hgl := hP.gram_last
    rw [Fin.last_zero] at hgl
    rcases hgl with h1 | h1 <;> rw [h1] at hentry <;> simpa using hentry
  have htop : M = toRows₁ T := by
    calc M = formAdjoint J J₁ i₀ * (G * i₀) := Matrix.mul_assoc _ _ _
      _ = toRows₁ T := by
        rw [hT', hrows2, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc,
          hP.formAdjoint_mul_self hJu, Matrix.one_mul]
  rw [hT', hrows2, Matrix.mul_zero, add_zero]
  exact congrArg (i₀ * ·) htop.symm

/-- For a one-vector (`d = 0`) unitary position `(v, i₀)` of `J` in `fromBlocks J 0 0 1` and
`w = fromCols i₀ (replicateCol Unit (v.col 0))` in `U(J ⊕ 1)`, every `g ∈ U(J ⊕ 1)` fixing `v`
(`(g - 1) * v = 0`) has the form `w * (y ⊕ 1) * w⁻¹` for some `y ∈ U(J)`. -/
theorem IsUnitaryPosition.exists_conj_unitaryGroupOfInl_eq {J : Matrix n n K}
    {v : Matrix (n ⊕ Unit) (Fin 1) K} {i₀ : Matrix (n ⊕ Unit) n K}
    {w : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))}
    (hP : IsUnitaryPosition (fromBlocks J 0 0 (1 : Matrix Unit Unit K)) J 0 v i₀)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det)
    (hw : ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      fromCols i₀ (replicateCol Unit (v.col 0)))
    {g : unitaryGroupOf (fromBlocks J 0 0 (1 : Matrix Unit Unit K))}
    (hg : (((g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) - 1) * v = 0) :
    ∃ y : unitaryGroupOf J, w * unitaryGroupOfInl J y * w⁻¹ = g := by
  let J₁ : Matrix (n ⊕ Unit) (n ⊕ Unit) K := fromBlocks J 0 0 (1 : Matrix Unit Unit K)
  let G : Matrix (n ⊕ Unit) (n ⊕ Unit) K := ((g : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K)
  let M : Matrix n n K := formAdjoint J J₁ i₀ * G * i₀
  have hGv : G * v = v := sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at hg)
  have hGform : Gᴴ * J₁ * G = J₁ := by
    simpa only [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose] using g.property
  have hGi₀ : G * i₀ = i₀ * M :=
    hP.mul_eq_mul_formAdjoint_of_sub_one_mul_eq_zero hJ hJu hg
  have hiso : Mᴴ * J * M = J := by
    calc Mᴴ * J * M = Mᴴ * (i₀ᴴ * J₁ * i₀) * M := by rw [hP.isometry]
      _ = (i₀ * M)ᴴ * J₁ * (i₀ * M) := by rw [conjTranspose_mul i₀ M]; simp only [Matrix.mul_assoc]
      _ = i₀ᴴ * (Gᴴ * J₁ * G) * i₀ := by
            rw [← hGi₀, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = J := by rw [hGform, hP.isometry]
  have hmul : formAdjoint J J M * M = 1 := by
    have h : J * (formAdjoint J J M * M) = J * 1 := by
      rw [← Matrix.mul_assoc, mul_formAdjoint hJu, hiso, Matrix.mul_one]
    simpa [← Matrix.mul_assoc, nonsing_inv_mul _ hJu] using congrArg (J⁻¹ * ·) h
  let y : unitaryGroupOf J :=
    ⟨Units.mk M (formAdjoint J J M) (mul_eq_one_comm.mp hmul) hmul, by
      simpa [Matrix.mem_unitaryGroupOf_iff, star_eq_conjTranspose] using hiso⟩
  refine ⟨y, Subtype.ext (Units.ext ?_)⟩
  have hGw : G * ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) =
      ((w : GL (n ⊕ Unit) K) : Matrix (n ⊕ Unit) (n ⊕ Unit) K) *
        fromBlocks M 0 0 (1 : Matrix Unit Unit K) := by
    rw [hw, mul_fromCols, fromCols_mul_fromBlocks, hGi₀, Matrix.mul_one, Matrix.mul_zero,
      Matrix.mul_zero, add_zero, zero_add]
    congr 1; ext i _; simpa [Matrix.mul_apply, replicateCol] using congrFun₂ hGv i 0
  have hGw' := congrArg (· * (((w⁻¹ : unitaryGroupOf J₁) : GL (n ⊕ Unit) K) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) K)) hGw
  simpa [G, y, Matrix.mul_assoc, Subgroup.coe_inv] using hGw'.symm

end TauCeti
