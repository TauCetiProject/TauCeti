/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.RepresentationTheory.Whittaker.Function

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

* `TauCeti.RankinSelberg.stabilizeGL_mul_blockEmbedding`,
  `TauCeti.RankinSelberg.blockEmbedding_mul_stabilizeGL`: multiplying the block matrix by
  `diag(k, I)` on the left and on the right.
* `TauCeti.IsWhittakerFunction.absDet_cpow_mul`: twists of Whittaker functions by powers of `|det|`
  are Whittaker functions.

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

/-- The matrix `diag(k, I)` of size `n`, as `diag(diag(k, I_j), I)`. -/
private theorem stabilizeGL_eq_stabilizeGL_reindexGL (h : m + j ≤ n) (k : GL (Fin m) R) :
    stabilizeGL R ((Nat.le_add_right m j).trans h) k =
      stabilizeGL R h (finSumFinEquiv.reindexGL R (fromBlocksGL (k, 1))) := by
  rw [← stabilizeGL_eq_reindexGL_fromBlocksGL, stabilizeGL_stabilizeGL]

/-- For `x = 0`, and in particular for `j = 0`, the block embedding is `g ↦ diag(g, I)`. -/
@[simp]
theorem blockEmbedding_zero (h : m + j ≤ n) (g : GL (Fin m) R) :
    blockEmbedding h g 0 = stabilizeGL R ((Nat.le_add_right m j).trans h) g := by
  rw [blockEmbedding_def, lowerBlockGL_zero, mul_one, stabilizeGL_eq_stabilizeGL_reindexGL h]

/-- Left multiplication by `diag(u, I)` multiplies `g` by `u` and leaves `x` unchanged. -/
theorem stabilizeGL_mul_blockEmbedding (h : m + j ≤ n) (u g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    stabilizeGL R ((Nat.le_add_right m j).trans h) u * blockEmbedding h g x =
      blockEmbedding h (u * g) x := by
  have key : fromBlocksGL (u, 1) * (fromBlocksGL (g, 1) * lowerBlockGL x) =
      (fromBlocksGL (u * g, 1) * lowerBlockGL x : GL (Fin m ⊕ Fin j) R) := by
    ext1
    simp [coe_lowerBlockGL, coe_fromBlocksGL, fromBlocks_multiply]
  simp only [stabilizeGL_eq_stabilizeGL_reindexGL h, blockEmbedding_def, ← map_mul, key]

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
  simp only [stabilizeGL_eq_stabilizeGL_reindexGL h, blockEmbedding_def, ← map_mul, key]

/-- Right multiplication by the lower unipotent matrix of `y` translates `x` by `y`. -/
theorem blockEmbedding_mul_blockEmbedding_one (h : m + j ≤ n) (g : GL (Fin m) R)
    (x y : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x * blockEmbedding h 1 y = blockEmbedding h g (x + y) := by
  rw [blockEmbedding_def, blockEmbedding_def, blockEmbedding_def, ← Prod.one_eq_mk, map_one,
    one_mul, ← map_mul, ← map_mul, mul_assoc, lowerBlockGL_add]

@[simp]
theorem det_blockEmbedding {R : Type*} [CommRing R] (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    GeneralLinearGroup.det (blockEmbedding h g x) = GeneralLinearGroup.det g := by
  rw [blockEmbedding_def, det_stabilizeGL, Equiv.det_reindexGL, map_mul,
    GeneralLinearGroup.det_fromBlocksGL]
  ext
  simp [coe_lowerBlockGL]

end BlockEmbedding

@[simp]
theorem absDet_blockEmbedding {F : Type*} [CommRing F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] {m j n : ℕ} (h : m + j ≤ n) (g : GL (Fin m) F)
    (x : Matrix (Fin j) (Fin m) F) : absDet (blockEmbedding h g x) = absDet g := by
  rw [absDet_apply, absDet_apply, det_blockEmbedding]

/-- Twisting a Whittaker function by a power of `|det|` gives a Whittaker function for the same
character. -/
theorem _root_.TauCeti.IsWhittakerFunction.absDet_cpow_mul {F : Type*} [CommRing F]
    [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F] {n : ℕ} {ψ : AddChar F ℂ}
    {W : GL (Fin (n + 1)) F → ℂ} (hW : IsWhittakerFunction ψ W) (t : ℂ) :
    IsWhittakerFunction ψ fun g ↦ ((absDet g : ℝ) : ℂ) ^ t * W g := by
  refine isWhittakerFunction_iff.2 fun u g ↦ ?_
  rw [isWhittakerFunction_iff.1 hW, map_mul, absDet_coe_upperUnitriangularGroup, one_mul,
    mul_left_comm]

end TauCeti.RankinSelberg
