/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Stable

/-!
# Block matrices for the local Rankin–Selberg integrals

Let `F` be a local field with a nontrivial additive character `ψ`, and `N_n ⊆ GLₙ(F)` the
upper-unitriangular matrices. The local Rankin–Selberg integral of `GLₙ × GLₘ` pairs a function `W`
on `GLₙ(F)` with a function `W'` on `GLₘ(F)`, where `W(u g) = ψ_n(u) W(g)` and
`W'(u g) = ψ_m⁻¹(u) W'(g)` for the character `ψ_n(u) = ψ(u₁₂ + ⋯ + u_{n-1,n})`, over the matrices
`[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` with `g ∈ N_m \ GLₘ(F)` and `x` a `j × m` matrix. This file
defines these matrices. The space `N_m \ GLₘ(F)` is `TauCeti.UpperUnitriangularQuotient`, the
equivariance of `W` and `W'` is `TauCeti.IsWhittakerFunction`, and `g ↦ |det g|` is
`Matrix.GeneralLinearGroup.absDet`. The integrals are in
`TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank` and
`TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank`.

## Main definitions

* `TauCeti.RankinSelberg.blockEmbedding`: the matrix `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]`.

## Main results

* `TauCeti.RankinSelberg.stabilizeGL_blockEmbedding`,
  `TauCeti.RankinSelberg.blockEmbedding_of_last_eq_zero`: enlarging the identity block, and moving a
  zero row of `x` to it.
* `TauCeti.RankinSelberg.blockEmbedding_eq_updateRow_mul`: splitting off one row of `x`.
* `TauCeti.RankinSelberg.stabilizeGL_mul_blockEmbedding`,
  `TauCeti.RankinSelberg.blockEmbedding_mul_stabilizeGL`: multiplying the block matrix by
  `diag(k, I)` on the left and on the right.
* `TauCeti.RankinSelberg.exists_mul_blockEmbedding_eq_mul_transvectionUnit`: moving a transvection
  from the right of the block matrix to the left.
* `TauCeti.RankinSelberg.continuous_blockEmbedding`: the block matrix is continuous in `(g, x)`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 6 and 8.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464.
-/

public section
noncomputable section

open Matrix GeneralLinearGroup

namespace TauCeti.RankinSelberg

/-! ### The block embedding -/

section BlockEmbedding

variable {R : Type*} [Ring R] {m j n : ℕ}

/-- The block embedding of the Rankin–Selberg integrals: for `m + j ≤ n`, the invertible `n × n`
matrix `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` of `g ∈ GLₘ(R)` and a `j × m` matrix `x`
(`coe_blockEmbedding_apply` gives the entries). -/
def blockEmbedding (h : m + j ≤ n) (g : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) :
    GL (Fin n) R :=
  stabilizeGL R h (finSumFinEquiv.reindexGL R (fromBlocksGL (g, 1) * lowerBlockGL x))

theorem blockEmbedding_def (h : m + j ≤ n) (g : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x =
      stabilizeGL R h (finSumFinEquiv.reindexGL R (fromBlocksGL (g, 1) * lowerBlockGL x)) :=
  (rfl)

/-- The entries of `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]`. -/
theorem coe_blockEmbedding_apply (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) (a b : Fin n) :
    (blockEmbedding h g x : Matrix (Fin n) (Fin n) R) a b =
      if hb : (b : ℕ) < m then
        if ha : (a : ℕ) < m then g ⟨a, ha⟩ ⟨b, hb⟩
        else if ha' : (a : ℕ) < m + j then x ⟨a - m, by omega⟩ ⟨b, hb⟩ else 0
      else (1 : Matrix (Fin n) (Fin n) R) a b := by
  rw [blockEmbedding_def, coe_stabilizeGL_apply]
  by_cases hab : (a : ℕ) < m + j ∧ (b : ℕ) < m + j
  · rw [dite_eq_left hab]
    obtain ⟨i, hi⟩ := finSumFinEquiv.surjective ⟨a, hab.1⟩
    obtain ⟨l, hl⟩ := finSumFinEquiv.surjective ⟨b, hab.2⟩
    have hi' := congrArg Fin.val hi
    have hl' := congrArg Fin.val hl
    rw [← hi, ← hl, Equiv.coe_reindexGL]
    rcases i with i | i <;> rcases l with l | l <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd] at hi' hl'
    · simp [← hi', ← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
    · rw [one_apply_ne (Fin.ne_of_val_ne (by omega) : a ≠ b)]
      simp [← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
    · simp [← hi', ← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
    · have hil : (1 : Matrix (Fin n) (Fin n) R) a b = (1 : Matrix (Fin j) (Fin j) R) i l := by
        rw [Matrix.one_apply, Matrix.one_apply]
        exact if_congr (by rw [Fin.ext_iff, Fin.ext_iff]; omega) rfl rfl
      rw [hil]
      simp [← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
  · rw [dite_eq_right hab]
    by_cases hb : (b : ℕ) < m
    · have ha : ¬ (a : ℕ) < m + j := fun ha ↦ hab ⟨ha, by omega⟩
      rw [dite_eq_left hb, dite_eq_right (by omega), dite_eq_right ha, one_apply_ne (by omega)]
    · rw [dite_eq_right hb]

/-- For `x = 0`, and in particular for `j = 0`, the block embedding is `g ↦ diag(g, I)`. -/
@[simp]
theorem blockEmbedding_zero (h : m + j ≤ n) (g : GL (Fin m) R) :
    blockEmbedding h g 0 = stabilizeGL R ((Nat.le_add_right m j).trans h) g := by
  rw [blockEmbedding_def, lowerBlockGL_zero, mul_one, ← stabilizeGL_eq_reindexGL_fromBlocksGL,
    stabilizeGL_stabilizeGL]

/-- Enlarging the identity block: `diag(·, I)` sends `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` to the
block matrix of the same `g` and `x` of larger size. -/
@[simp]
theorem stabilizeGL_blockEmbedding {p : ℕ} (h : m + j ≤ n) (h' : n ≤ p) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    stabilizeGL R h' (blockEmbedding h g x) = blockEmbedding (h.trans h') g x := by
  rw [blockEmbedding_def, blockEmbedding_def, stabilizeGL_stabilizeGL]

/-- If the last row of `x` vanishes, it can be moved to the identity block: the block matrix of `g`
and `x` is that of `g` and the other rows of `x`. -/
theorem blockEmbedding_of_last_eq_zero (h : m + (j + 1) ≤ n) (g : GL (Fin m) R)
    {x : Matrix (Fin (j + 1)) (Fin m) R} (hx : x (Fin.last j) = 0) :
    blockEmbedding h g x =
      blockEmbedding (Nat.le_of_succ_le h) g (x.submatrix Fin.castSucc id) := by
  ext a b
  rw [coe_blockEmbedding_apply, coe_blockEmbedding_apply]
  split_ifs with hb ha h₁ h₂ h₂
  · rfl
  · rw [submatrix_apply, Fin.castSucc_mk, id]
  · have ha' : (⟨(a : ℕ) - m, by omega⟩ : Fin (j + 1)) = Fin.last j :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [ha', hx, Pi.zero_apply]
  · omega
  · rfl
  · rfl

/-- The row of `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` through the `i`-th row of `x` starts with that
row. -/
theorem coe_blockEmbedding_natAdd_castLE (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) (i : Fin j) (b : Fin m) :
    (blockEmbedding h g x : Matrix (Fin n) (Fin n) R) (Fin.castLE h (Fin.natAdd m i))
      (Fin.castLE ((Nat.le_add_right m j).trans h) b) = x i b := by
  simp [coe_blockEmbedding_apply]

/-- Left multiplication by `diag(u, I)` multiplies `g` by `u` and leaves `x` unchanged. -/
theorem stabilizeGL_mul_blockEmbedding (h : m + j ≤ n) (u g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    stabilizeGL R ((Nat.le_add_right m j).trans h) u * blockEmbedding h g x =
      blockEmbedding h (u * g) x := by
  have key : fromBlocksGL (u, 1) * (fromBlocksGL (g, 1) * lowerBlockGL x) =
      (fromBlocksGL (u * g, 1) * lowerBlockGL x : GL (Fin m ⊕ Fin j) R) := by
    ext1
    simp [coe_lowerBlockGL, coe_fromBlocksGL, fromBlocks_multiply]
  rw [← stabilizeGL_stabilizeGL (Nat.le_add_right m j) h, stabilizeGL_eq_reindexGL_fromBlocksGL,
    blockEmbedding_def, blockEmbedding_def, ← map_mul, ← map_mul, key]

/-- Right multiplication by `diag(k, I)` multiplies both `g` and `x` by `k`. -/
theorem blockEmbedding_mul_stabilizeGL (h : m + j ≤ n) (g k : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x * stabilizeGL R ((Nat.le_add_right m j).trans h) k =
      blockEmbedding h (g * k) (x * (k : Matrix (Fin m) (Fin m) R)) := by
  have key : fromBlocksGL (g, 1) * lowerBlockGL x * fromBlocksGL (k, 1) =
      (fromBlocksGL (g * k, 1) * lowerBlockGL (x * (k : Matrix (Fin m) (Fin m) R)) :
        GL (Fin m ⊕ Fin j) R) := by
    ext1
    simp [coe_lowerBlockGL, coe_fromBlocksGL, fromBlocks_multiply]
  rw [← stabilizeGL_stabilizeGL (Nat.le_add_right m j) h, stabilizeGL_eq_reindexGL_fromBlocksGL,
    blockEmbedding_def, blockEmbedding_def, ← map_mul, ← map_mul, key]

/-- Right multiplication by the lower unipotent matrix of `y` translates `x` by `y`. -/
theorem blockEmbedding_mul_blockEmbedding_one (h : m + j ≤ n) (g : GL (Fin m) R)
    (x y : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x * blockEmbedding h 1 y = blockEmbedding h g (x + y) := by
  rw [blockEmbedding_def, blockEmbedding_def, blockEmbedding_def, ← Prod.one_eq_mk, map_one,
    one_mul, ← map_mul, ← map_mul, mul_assoc, lowerBlockGL_add]

/-- Splitting off the `r`-th row of `x`: the block matrix of `x` is that of `x` with the `r`-th row
replaced by `0`, times the lower unipotent matrix of the `r`-th row. -/
theorem blockEmbedding_eq_updateRow_mul (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) (r : Fin j) :
    blockEmbedding h g x =
      blockEmbedding h g (x.updateRow r 0) * blockEmbedding h 1 (updateRow 0 r (x r)) := by
  rw [blockEmbedding_mul_blockEmbedding_one]
  congr 1
  ext i a
  rcases eq_or_ne i r with rfl | hi <;> simp [*]

/-- For `g = diag(t₁, …, t_m) k` the diagonal factor extends to `diag(t₁, …, t_m, 1, …, 1)`, on the
left of the block matrix of `k`. -/
theorem blockEmbedding_diagGL_mul (h : m + j ≤ n) (t : Fin m → Rˣ)
    (k : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h (GeneralLinearGroup.diagonal t * k) x =
      GeneralLinearGroup.diagonal (fun i : Fin n ↦ if hi : (i : ℕ) < m then t ⟨i, hi⟩ else 1) *
        blockEmbedding h k x := by
  rw [← stabilizeGL_mul_blockEmbedding]
  congr 1
  ext a b
  rw [coe_stabilizeGL_apply, GeneralLinearGroup.coe_diagonal_apply]
  rcases eq_or_ne a b with rfl | hab
  · by_cases ha : (a : ℕ) < m <;> simp [ha]
  · simp [hab, Fin.val_ne_of_ne hab]

@[simp]
theorem det_blockEmbedding {R : Type*} [CommRing R] (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    GeneralLinearGroup.det (blockEmbedding h g x) = GeneralLinearGroup.det g := by
  rw [blockEmbedding_def, det_stabilizeGL, Equiv.det_reindexGL, map_mul,
    GeneralLinearGroup.det_fromBlocksGL]
  ext
  simp [coe_lowerBlockGL]

/-- **Moving a transvection past the block matrix.** Suppose that only the rows of `x` up to `r` are
nonzero. Then the transvection `1 + y E_{a, m+r+1}` on the right of `[[g, 0, 0], [x, I_j, 0],
[0, 0, I]]` is an upper-unitriangular matrix `u` on the left, whose superdiagonal entries have the
sum `x r a * y`. The indices `a` and `m + r` are given as elements `b` and `p` of `Fin (n + 1)` and
`Fin n`. -/
theorem exists_mul_blockEmbedding_eq_mul_transvectionUnit (h : m + j < n + 1) (g : GL (Fin m) R)
    {x : Matrix (Fin j) (Fin m) R} {r : Fin j} (hx : ∀ i, r < i → x i = 0) {a : Fin m}
    {b : Fin (n + 1)} (hb : (b : ℕ) = a) {p : Fin n} (hp : (p : ℕ) = m + r) (hbp : b ≠ p.succ)
    (y : R) :
    ∃ u ∈ upperUnitriangularGroup (Fin (n + 1)) R,
      u * blockEmbedding h.le g x = blockEmbedding h.le g x * transvectionUnit hbp y ∧
        ∑ i : Fin n, u i.castSucc i.succ = x r a * y := by
  have hpv : (p.succ : ℕ) = m + r + 1 := by rw [Fin.val_succ, hp]
  set M := (blockEmbedding h.le g x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) with hM
  -- From the row `p.succ` on, the rows of `M` are unit vectors.
  have hrow (i k) (hi : p.succ ≤ i) :
      M i k = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k := by
    rw [Fin.le_def, hpv] at hi
    rw [hM, coe_blockEmbedding_apply]
    split_ifs with hk h₁ h₂
    · omega
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
      exact congr_fun (hx _ (Fin.lt_def.2 (by simp only; omega))) _
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
    · rfl
  have hcol (i) (hi : p.succ ≤ i) : M i b = 0 :=
    (hrow i b hi).trans (Matrix.one_apply_ne (Fin.ne_of_val_ne (by
      have := Fin.le_def.1 hi
      omega)))
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    1 + vecMulVec (fun i ↦ M i b * y) (Pi.single p.succ 1)
  have hUapp (i k) : U i k = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k +
      if k = p.succ then M i b * y else 0 := by
    simp [U, vecMulVec_apply, Pi.single_apply]
  have hU : U.IsUpperUnitriangular := by
    refine (isUpperUnitriangular_iff _).2 ⟨fun i k hki ↦ ?_, fun i ↦ ?_⟩
    · have hki : k < i := hki
      rw [hUapp, Matrix.one_apply_ne hki.ne', zero_add]
      split_ifs with hk
      · rw [hcol i (hk ▸ hki.le), zero_mul]
      · rfl
    · rw [hUapp, Matrix.one_apply_eq]
      split_ifs with hk
      · rw [hcol i hk.ge, zero_mul, add_zero]
      · rw [add_zero]
  refine ⟨hU.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU, ?_, ?_⟩
  · ext i k
    rw [coe_mul_transvectionUnit_apply, Units.val_mul, hU.coe_toGL, ← hM]
    simp only [U, add_mul, one_mul, Matrix.add_apply, vecMulVec_mul, vecMulVec_apply,
      single_one_vecMul, Matrix.row_apply, hrow _ _ le_rfl]
    rcases eq_or_ne k p.succ with rfl | hk
    · simp
    · simp [Matrix.one_apply_ne hk.symm, hk]
  · rw [Finset.sum_eq_single p (fun i _ hi ↦ ?_) (by simp)]
    · have hMpb : M p.castSucc b = x r a := by
        simp [hM, coe_blockEmbedding_apply, hp, hb]
      simp [hUapp, hMpb, Matrix.one_apply_ne p.castSucc_lt_succ.ne]
    · simp [hUapp, hi, Matrix.one_apply_ne i.castSucc_lt_succ.ne]

end BlockEmbedding

/-- The block matrix depends continuously on `(g, x)`. -/
theorem continuous_blockEmbedding {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] {m j n : ℕ} (h : m + j ≤ n) :
    Continuous fun p : GL (Fin m) R × Matrix (Fin j) (Fin m) R ↦ blockEmbedding h p.1 p.2 := by
  have hent : Continuous fun x : Matrix (Fin j) (Fin m) R ↦
      (blockEmbedding h 1 x : Matrix (Fin n) (Fin n) R) := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [coe_blockEmbedding_apply]
    split_ifs <;> fun_prop
  have hinv (x : Matrix (Fin j) (Fin m) R) :
      (blockEmbedding h 1 x)⁻¹ = blockEmbedding h 1 (-x) := by
    rw [inv_eq_iff_mul_eq_one, blockEmbedding_mul_blockEmbedding_one, add_neg_cancel,
      blockEmbedding_zero, map_one]
  have h1 : Continuous fun x : Matrix (Fin j) (Fin m) R ↦ blockEmbedding h 1 x :=
    Units.continuous_iff.2 ⟨hent, by
      simp only [hinv]
      exact hent.comp continuous_neg⟩
  refine (((continuous_stabilizeGL ((Nat.le_add_right m j).trans h)).comp continuous_fst).mul
    (h1.comp continuous_snd)).congr fun p ↦ ?_
  simp only [Pi.mul_apply, Function.comp_apply, stabilizeGL_mul_blockEmbedding, mul_one]

@[simp]
theorem absDet_blockEmbedding {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] {m j n : ℕ} (h : m + j ≤ n) (g : GL (Fin m) F)
    (x : Matrix (Fin j) (Fin m) F) : absDet (blockEmbedding h g x) = absDet g := by
  rw [absDet_apply, absDet_apply, det_blockEmbedding]

end TauCeti.RankinSelberg
