/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Bordered
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence

/-!
# Pfaffians of matrix kernels

A kernel `K : E → E → Matrix (Fin 2) (Fin 2) R` with `(K y x)ᵀ = -K x y` attaches to every family
`x : κ → E` of points indexed by a finite linear order the skew matrix `[K (xᵢ, xⱼ)]` of
`2 × 2` blocks, and its Pfaffian `pf [K (xᵢ, xⱼ)]`. These Pfaffians are the correlation functions
of Pfaffian point processes, in the way in which the determinants `det [K (xᵢ, xⱼ)]` of a scalar
kernel are those of determinantal ones.

The kernels of the finite Pfaffian ensembles have the form `(G x)ᵀ * C * G y - S x y`, where `C` is
a skew matrix, the matrix `G x` has two columns of functions evaluated at `x`, and only the lower
right entry `s x y` of `S x y` is nonzero. Their Pfaffians vanish on families of more points than
`C` has rows, and on families of as many points as `C` has rows they are, up to a constant factor,
the product of the determinant of the first columns and the Pfaffian of `[s (xᵢ, xⱼ)]`.

## Main definitions

* `TauCeti.kernelPairMatrix K x`: the matrix `[K (xᵢ, xⱼ)]`, indexed by `κ ×ₗ Fin 2`.
* `TauCeti.kernelPfaffian K x`: its Pfaffian.
* `TauCeti.finiteRankPairKernel C G s`: the kernel `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]`.

## Main results

* `TauCeti.kernelPfaffian_comp_equiv`: the Pfaffian does not depend on the order of the points.
* `TauCeti.kernelPfaffian_cons`: the dependence of the Pfaffian on one of the points.
* `TauCeti.kernelPfaffian_finiteRankPairKernel_eq_zero`,
  `TauCeti.exists_kernelPfaffian_finiteRankPairKernel_eq`: the Pfaffians of the finite-rank
  kernels.

## References

* C. A. Tracy and H. Widom, *Correlation functions, cluster functions, and spacing distributions
  for random matrices*, J. Stat. Phys. 92 (1998), 809–835.
-/

public section

noncomputable section

open Finset Matrix

namespace TauCeti

variable {E R κ : Type*}

/-- The matrix `[K (xᵢ, xⱼ)]` of `2 × 2` blocks of a matrix kernel at a family of points. -/
def kernelPairMatrix (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : κ → E) :
    Matrix (κ ×ₗ Fin 2) (κ ×ₗ Fin 2) R :=
  of fun p q ↦ K (x (ofLex p).1) (x (ofLex q).1) (ofLex p).2 (ofLex q).2

/-- The entries of `TauCeti.kernelPairMatrix`. -/
@[simp]
theorem kernelPairMatrix_apply (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : κ → E)
    (p q : κ ×ₗ Fin 2) :
    kernelPairMatrix K x p q = K (x (ofLex p).1) (x (ofLex q).1) (ofLex p).2 (ofLex q).2 :=
  (rfl)

variable [CommRing R]

/-- The matrix of a skew kernel is skew-symmetric. -/
theorem kernelPairMatrix_transpose {K : E → E → Matrix (Fin 2) (Fin 2) R}
    (hK : ∀ x y, (K y x)ᵀ = -K x y) (x : κ → E) :
    (kernelPairMatrix K x)ᵀ = -kernelPairMatrix K x := by
  ext p q
  simpa using congrFun₂ (hK (x (ofLex p).1) (x (ofLex q).1)) (ofLex p).2 (ofLex q).2

section Pfaffian

variable [Fintype κ] [LinearOrder κ]

/-- The Pfaffian `pf [K (xᵢ, xⱼ)]` of a matrix kernel at a finite family of points. -/
def kernelPfaffian (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : κ → E) : R :=
  (kernelPairMatrix K x).pfaffian

/-- The defining formula of `TauCeti.kernelPfaffian`. -/
theorem kernelPfaffian_def (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : κ → E) :
    kernelPfaffian K x = (kernelPairMatrix K x).pfaffian :=
  (rfl)

/-- The Pfaffian of a kernel at the empty family is `1`. -/
@[simp]
theorem kernelPfaffian_of_isEmpty [IsEmpty κ] (K : E → E → Matrix (Fin 2) (Fin 2) R)
    (x : κ → E) : kernelPfaffian K x = 1 := by
  have : IsEmpty (κ ×ₗ Fin 2) := toLex.symm.isEmpty
  rw [kernelPfaffian_def, pfaffian_of_isEmpty]

/-- The Pfaffian of a skew kernel does not depend on the order in which the points are listed. -/
theorem kernelPfaffian_comp_equiv {κ' : Type*} [Fintype κ'] [LinearOrder κ']
    {K : E → E → Matrix (Fin 2) (Fin 2) R} (hK : ∀ x y, (K y x)ᵀ = -K x y) (e : κ' ≃ κ)
    (x : κ → E) : kernelPfaffian K (x ∘ e) = kernelPfaffian K x := by
  let o : κ' ≃o κ := (Fintype.orderIsoFinOfCardEq κ' (Fintype.card_congr e)).symm.trans
    (Fintype.orderIsoFinOfCardEq κ rfl)
  let σ : Equiv.Perm κ := o.symm.toEquiv.trans e
  let P : Equiv.Perm (κ × Fin 2) := Equiv.prodCongrLeft fun _ : Fin 2 ↦ σ
  let σ' : Equiv.Perm (κ ×ₗ Fin 2) := (toLex.symm.trans P).trans toLex
  let o' : κ' ×ₗ Fin 2 ≃o κ ×ₗ Fin 2 := Prod.Lex.prodLexCongr o (OrderIso.refl _)
  have h : kernelPairMatrix K (x ∘ e) =
      ((kernelPairMatrix K x).submatrix σ' σ').submatrix o' o' := by
    ext p q
    simp [σ', P, o', σ]
  -- The permutation of the points acts twice, so its sign cancels.
  have hsign (i : DecidableEq (κ ×ₗ Fin 2)) : @Equiv.Perm.sign _ i _ σ' = 1 := by
    have h1 : Equiv.Perm.sign P = 1 := by
      rw [Equiv.Perm.sign_prodCongrLeft]
      simp
    convert (Equiv.Perm.sign_symm_trans_trans P toLex).trans h1
  rw [kernelPfaffian_def, h, pfaffian_submatrix_orderIso,
    pfaffian_submatrix_perm _ _ fun i j _ ↦ ?_, hsign]
  · simp [kernelPfaffian_def]
  · simpa using congrFun₂ (kernelPairMatrix_transpose hK x) i j

/-- The pairs of indices of `k + 1` points: those of the first point come before the others. -/
private def consPairIso (k : ℕ) : Fin 2 ⊕ₗ (Fin k ×ₗ Fin 2) ≃o Fin (k + 1) ×ₗ Fin 2 :=
  StrictMono.orderIsoOfSurjective
    (fun p ↦ Sum.elim (fun σ ↦ toLex (0, σ)) (fun q ↦ toLex ((ofLex q).1.succ, (ofLex q).2))
      (ofLex p))
    (fun p q hpq ↦ by
      induction p using Lex.rec with | _ p
      induction q using Lex.rec with | _ q
      rcases p with p | p <;> rcases q with q | q
      · simpa [Prod.Lex.toLex_lt_toLex, Sum.Lex.toLex_lt_toLex] using hpq
      · simp [Prod.Lex.toLex_lt_toLex]
      · simp at hpq
      · simpa [Prod.Lex.lt_iff, Prod.Lex.toLex_lt_toLex, Sum.Lex.toLex_lt_toLex] using hpq)
    (fun p ↦ by
      induction p using Lex.rec with | _ p
      obtain ⟨i, σ⟩ := p
      induction i using Fin.cases with
      | zero => exact ⟨toLex (.inl σ), rfl⟩
      | succ i => exact ⟨toLex (.inr (toLex (i, σ))), rfl⟩)

private theorem consPairIso_inl (k : ℕ) (σ : Fin 2) :
    consPairIso k (toLex (.inl σ)) = toLex (0, σ) := rfl

private theorem consPairIso_inr (k : ℕ) (q : Fin k ×ₗ Fin 2) :
    consPairIso k (toLex (.inr q)) = toLex ((ofLex q).1.succ, (ofLex q).2) := rfl

/-- **Expansion of a kernel Pfaffian in its first point.** For a skew kernel `K` with alternating
diagonal blocks, `pf` at the points `z, x₀, …, x_{k-1}` is `K(z, z)₀₁` times `pf` at the points `x`,
plus the bilinear form of the Pfaffian adjugate of `[K (xᵢ, xⱼ)]` at the two rows of
`[K (z, xⱼ)]`. -/
theorem kernelPfaffian_cons {K : E → E → Matrix (Fin 2) (Fin 2) R}
    (hK : ∀ x y, (K y x)ᵀ = -K x y) (hK₀ : ∀ x σ, K x x σ σ = 0) {k : ℕ} (z : E) (x : Fin k → E) :
    kernelPfaffian K (Fin.cons z x : Fin (k + 1) → E) = K z z 0 1 * kernelPfaffian K x +
      (fun q : Fin k ×ₗ Fin 2 ↦ K z (x (ofLex q).1) 0 (ofLex q).2) ⬝ᵥ
        pfaffianAdjugate (kernelPairMatrix K x) *ᵥ
          fun q : Fin k ×ₗ Fin 2 ↦ K z (x (ofLex q).1) 1 (ofLex q).2 := by
  have hK' (x y : E) (σ τ : Fin 2) : K y x τ σ = -K x y σ τ := congrFun₂ (hK x y) σ τ
  rw [kernelPfaffian_def, ← pfaffian_submatrix_orderIso _ (consPairIso k), kernelPfaffian_def,
    ← pfaffian_pfaffianBorder (kernelPairMatrix_transpose hK x)]
  congr 1
  ext p q
  induction p using Lex.rec with | _ p
  induction q using Lex.rec with | _ q
  rcases p with p | p <;> rcases q with q | q
  · fin_cases p <;> fin_cases q <;> simp [consPairIso_inl, hK₀, hK' z z 0 1]
  · fin_cases p <;> simp [consPairIso_inl, consPairIso_inr]
  · fin_cases q <;> simp [consPairIso_inl, consPairIso_inr, fun i ↦ hK' z (x i)]
  · simp [consPairIso_inr]

/-- The Pfaffian of a skew kernel with alternating diagonal blocks at one point is the upper right
entry of the diagonal block there. -/
theorem kernelPfaffian_fin_one {K : E → E → Matrix (Fin 2) (Fin 2) R}
    (hK : ∀ x y, (K y x)ᵀ = -K x y) (hK₀ : ∀ x σ, K x x σ σ = 0) (x : Fin 1 → E) :
    kernelPfaffian K x = K (x 0) (x 0) 0 1 := by
  have h := kernelPfaffian_cons hK hK₀ (x 0) (Fin.tail x)
  have : IsEmpty (Fin 0 ×ₗ Fin 2) := toLex.symm.isEmpty
  rw [Fin.cons_self_tail, kernelPfaffian_of_isEmpty K (Fin.tail x), mul_one] at h
  simpa [dotProduct] using h

end Pfaffian

/-! ### Finite-rank kernels -/

section FiniteRank

variable {ι : Type*} [Fintype ι]

/-- The **finite-rank matrix kernel** `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]` of a square matrix
`C`, two columns `G x` of functions evaluated at `x`, and a scalar kernel `s`. -/
def finiteRankPairKernel (C : Matrix ι ι R) (G : E → Matrix ι (Fin 2) R) (s : E → E → R)
    (x y : E) : Matrix (Fin 2) (Fin 2) R :=
  (G x)ᵀ * C * G y - !![0, 0; 0, s x y]

/-- The defining formula of `TauCeti.finiteRankPairKernel`. -/
theorem finiteRankPairKernel_def (C : Matrix ι ι R) (G : E → Matrix ι (Fin 2) R) (s : E → E → R)
    (x y : E) : finiteRankPairKernel C G s x y = (G x)ᵀ * C * G y - !![0, 0; 0, s x y] :=
  (rfl)

variable {C : Matrix ι ι R} {s : E → E → R}

/-- If `C` and `s` are skew, so is the finite-rank matrix kernel. -/
theorem finiteRankPairKernel_transpose (hC : Cᵀ = -C) (hs : ∀ x y, s y x = -s x y)
    (G : E → Matrix ι (Fin 2) R) (x y : E) :
    (finiteRankPairKernel C G s y x)ᵀ = -finiteRankPairKernel C G s x y := by
  have h : (!![0, 0; 0, s y x] : Matrix (Fin 2) (Fin 2) R)ᵀ = -!![0, 0; 0, s x y] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hs x y]
  rw [finiteRankPairKernel_def, finiteRankPairKernel_def, transpose_sub, h, transpose_mul,
    transpose_mul, transpose_transpose, hC, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    neg_sub']

variable [Fintype κ] [LinearOrder κ]

/-- The second columns of the pairs of indices pick out a scalar kernel. -/
private theorem transpose_mul_mul_apply {J : Matrix κ (κ ×ₗ Fin 2) R}
    (hJ : ∀ a q, J a q = if a = (ofLex q).1 ∧ (ofLex q).2 = 1 then 1 else 0) (S : Matrix κ κ R)
    (p q : κ ×ₗ Fin 2) :
    (Jᵀ * S * J) p q = !![0, 0; 0, S (ofLex p).1 (ofLex q).1] (ofLex p).2 (ofLex q).2 := by
  simp only [Matrix.mul_apply, transpose_apply, hJ]
  generalize (ofLex p).2 = σ
  generalize (ofLex q).2 = τ
  fin_cases σ <;> fin_cases τ <;> simp

/-- The rows `G (x a)` and the indicators of the second index of each pair. -/
private def pairRows (G : E → Matrix ι (Fin 2) R) (x : κ → E) : Matrix (ι ⊕ κ) (κ ×ₗ Fin 2) R :=
  fromRows (of fun i q ↦ G (x (ofLex q).1) i (ofLex q).2)
    (of fun a q ↦ if a = (ofLex q).1 ∧ (ofLex q).2 = 1 then 1 else 0)

/-- The kernel matrix of a finite-rank kernel factors through the rows of `C` and the points. -/
private theorem kernelPairMatrix_finiteRankPairKernel (C : Matrix ι ι R)
    (G : E → Matrix ι (Fin 2) R) (s : E → E → R) (x : κ → E) :
    kernelPairMatrix (finiteRankPairKernel C G s) x =
      (pairRows G x)ᵀ * fromBlocks C 0 0 (-of fun a b ↦ s (x a) (x b)) * pairRows G x := by
  rw [pairRows, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext p q
  rw [kernelPairMatrix_apply, finiteRankPairKernel_def, Matrix.sub_apply, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, zero_add, Matrix.add_apply,
    transpose_mul_mul_apply (J := of fun (a : κ) (q : κ ×ₗ Fin 2) ↦
      if a = (ofLex q).1 ∧ (ofLex q).2 = 1 then (1 : R) else 0) (fun _ _ ↦ rfl), sub_eq_add_neg]
  congr 1
  generalize (ofLex p).2 = σ
  generalize (ofLex q).2 = τ
  fin_cases σ <;> fin_cases τ <;> simp

/-- The pairs of indices split into those with second index `0` and those with second index `1`. -/
private def pairSplitEquiv (κ : Type*) : κ ×ₗ Fin 2 ≃ κ ⊕ₗ κ where
  toFun q := toLex (if (ofLex q).2 = 0 then .inl (ofLex q).1 else .inr (ofLex q).1)
  invFun p := toLex (Sum.elim (fun a ↦ (a, 0)) (fun a ↦ (a, 1)) (ofLex p))
  left_inv q := by
    induction q using Lex.rec with | _ q
    obtain ⟨a, σ⟩ := q
    fin_cases σ <;> simp
  right_inv p := by
    induction p using Lex.rec with | _ p
    rcases p with a | a <;> simp

/-- **The Pfaffian of a finite-rank kernel at as many points as `C` has rows** is, up to a constant
factor, the product of the determinant of the first columns of `G` at the points and the Pfaffian
of `[s (xᵢ, xⱼ)]`. -/
theorem exists_kernelPfaffian_finiteRankPairKernel_eq (hC : Cᵀ = -C) (hC₀ : ∀ i, C i i = 0)
    (hs : ∀ x y, s y x = -s x y) (hs₀ : ∀ x, s x x = 0) (G : E → Matrix ι (Fin 2) R) (e : κ ≃ ι) :
    ∃ c : R, ∀ x : κ → E, kernelPfaffian (finiteRankPairKernel C G s) x =
      c * det (of fun a b ↦ G (x b) (e a) 0) * pfaffian (of fun a b ↦ s (x a) (x b)) := by
  let E' : κ ×ₗ Fin 2 ≃ κ ⊕ₗ κ := pairSplitEquiv κ
  obtain ⟨t, ht⟩ := exists_forall_pfaffian_submatrix_equiv R E'
  refine ⟨((t : ℤ) : R) * (C.submatrix e e).pfaffian * (-1) ^ (Fintype.card κ / 2), fun x ↦ ?_⟩
  let S : Matrix κ κ R := of fun a b ↦ s (x a) (x b)
  let D : Matrix (κ ⊕ₗ κ) (κ ⊕ₗ κ) R :=
    (fromBlocks (C.submatrix e e) 0 0 (-S)).submatrix ofLex ofLex
  let F : κ ×ₗ Fin 2 ≃ ι ⊕ κ := (E'.trans ofLex).trans (e.sumCongr (Equiv.refl κ))
  let N : Matrix (κ ×ₗ Fin 2) (κ ×ₗ Fin 2) R := (pairRows G x).submatrix F id
  have hM : kernelPairMatrix (finiteRankPairKernel C G s) x = Nᵀ * D.submatrix E' E' * N := by
    have hF : D.submatrix E' E' = (fromBlocks C 0 0 (-S)).submatrix F F := by
      ext p q
      simp only [D, F, submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply]
      rcases ofLex (E' p) with a | a <;> rcases ofLex (E' q) with b | b <;> simp
    rw [hF, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id,
      kernelPairMatrix_finiteRankPairKernel]
  have hdet : N.det = det (of fun a b ↦ G (x b) (e a) 0) := by
    have hN : N.submatrix (E'.trans ofLex).symm (E'.trans ofLex).symm =
        fromBlocks (of fun a b ↦ G (x b) (e a) 0) (of fun a b ↦ G (x b) (e a) 1) 0 1 := by
      ext p q
      rcases p with a | a <;> rcases q with b | b <;>
        simp [N, F, E', pairSplitEquiv, pairRows, Matrix.one_apply]
    rw [← det_submatrix_equiv_self (E'.trans ofLex).symm N, hN, det_fromBlocks_zero₂₁, det_one,
      mul_one]
  have hD : D.pfaffian =
      (C.submatrix e e).pfaffian * ((-1) ^ (Fintype.card κ / 2) * S.pfaffian) := by
    rw [pfaffian_fromBlocks_zero₁₂, ← neg_one_smul R S, pfaffian_smul]
  have hDt : Dᵀ = -D := by
    have hS : Sᵀ = -S := by
      ext a b
      exact hs _ _
    rw [transpose_submatrix, fromBlocks_transpose, transpose_submatrix, hC, transpose_neg, hS,
      transpose_zero]
    ext p q
    simp only [D, submatrix_apply, Matrix.neg_apply]
    rcases ofLex p with a | a <;> rcases ofLex q with b | b <;> simp
  have hDd (p) : D p p = 0 := by
    simp only [D, S, submatrix_apply]
    rcases ofLex p with a | a <;> simp [hC₀, hs₀]
  have hP := pfaffian_mul_mul_transpose Nᵀ (D.submatrix E' E')
    (by rw [transpose_submatrix, hDt]; ext; simp) fun p ↦ hDd _
  rw [transpose_transpose, ← hM, det_transpose, hdet, ht D fun i j _ ↦ congrFun₂ hDt i j, hD] at hP
  rw [kernelPfaffian_def, hP]
  ring

/-- Enlarging `C` and `G` by zero rows does not change the finite-rank kernel. -/
private theorem finiteRankPairKernel_fromBlocks_zero {ν : Type*} [Fintype ν] (C : Matrix ι ι R)
    (G : E → Matrix ι (Fin 2) R) (s : E → E → R) :
    finiteRankPairKernel (fromBlocks C 0 0 (0 : Matrix ν ν R)) (fun x ↦ fromRows (G x) 0) s =
      finiteRankPairKernel C G s := by
  funext x y
  simp [finiteRankPairKernel_def, transpose_fromRows, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

/-- The Pfaffian of a finite-rank kernel vanishes at more points than `C` has rows. -/
theorem kernelPfaffian_finiteRankPairKernel_eq_zero (hC : Cᵀ = -C) (hC₀ : ∀ i, C i i = 0)
    (hs : ∀ x y, s y x = -s x y) (hs₀ : ∀ x, s x x = 0) (G : E → Matrix ι (Fin 2) R)
    (hcard : Fintype.card ι < Fintype.card κ) (x : κ → E) :
    kernelPfaffian (finiteRankPairKernel C G s) x = 0 := by
  -- Enlarged by zero rows to the number of points, `G` has a vanishing determinant.
  let ν := Fin (Fintype.card κ - Fintype.card ι)
  let e : κ ≃ ι ⊕ ν := Fintype.equivOfCardEq (by simp [ν]; omega)
  obtain ⟨c, hc⟩ := exists_kernelPfaffian_finiteRankPairKernel_eq
    (C := fromBlocks C 0 0 (0 : Matrix ν ν R)) (by simp [fromBlocks_transpose, hC, fromBlocks_neg])
    (by rintro (_ | _) <;> simp [hC₀]) hs hs₀ (fun x ↦ fromRows (G x) 0) e
  have h0 : det (of fun a b ↦ fromRows (G (x b)) (0 : Matrix ν (Fin 2) R) (e a) 0) = 0 :=
    det_eq_zero_of_row_eq_zero (e.symm (.inr ⟨0, by omega⟩)) fun b ↦ by simp
  rw [← finiteRankPairKernel_fromBlocks_zero (ν := ν), hc, h0, mul_zero, zero_mul]

end FiniteRank

end TauCeti
