/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Bordered
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Data.Fin.ProdLex
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.Order.Prod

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
* `Matrix.correctedPairKernel C G s`: the kernel `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]`.

## Main results

* `TauCeti.kernelPfaffian_comp_equiv`: the Pfaffian does not depend on the order of the points.
* `TauCeti.kernelPfaffian_diagonal_mul_mul_diagonal`: a gauge change of the kernel by diagonal
  matrices multiplies the Pfaffian by their determinants at the points.
* `TauCeti.kernelPfaffian_cons`: the dependence of the Pfaffian on one of the points.
* `TauCeti.kernelPfaffian_cons_of_apply_one_eq_zero`: a point at which the second rows of the blocks
  vanish splits off.
* `Matrix.correctedPairKernel_J_apply`: the entries of `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]` for
  the canonical skew matrix `C = Matrix.J`.
* `TauCeti.kernelPfaffian_correctedPairKernel_eq_zero_of_card_lt`,
  `TauCeti.exists_kernelPfaffian_correctedPairKernel_eq`: the Pfaffians of the kernels
  `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]`.
* `TauCeti.exists_kernelPfaffian_correctedPairKernel_eq_of_eq_sum`: the same Pfaffians in terms of
  functions `φⱼ` of which the first columns of `G` are linear combinations.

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

/-- The Pfaffian of a kernel pulled back along `f` is the Pfaffian of the kernel at the images of
the points. -/
theorem kernelPfaffian_comp {F : Type*} (K : F → F → Matrix (Fin 2) (Fin 2) R) (f : E → F)
    (x : κ → E) : kernelPfaffian (fun x y ↦ K (f x) (f y)) x = kernelPfaffian K (f ∘ x) :=
  (rfl)

/-- **Gauge changes of a matrix kernel.** Multiplying `K x y` on the left by `diagonal (d x)` and
on the right by `diagonal (d y)` multiplies the Pfaffian of the kernel by the determinants
`d x 0 * d x 1` at the points. The kernel need not be skew. -/
theorem kernelPfaffian_diagonal_mul_mul_diagonal (d : E → Fin 2 → R)
    (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : κ → E) :
    kernelPfaffian (fun x y ↦ diagonal (d x) * K x y * diagonal (d y)) x =
      (∏ i, d (x i) 0 * d (x i) 1) * kernelPfaffian K x := by
  have h : kernelPairMatrix (fun x y ↦ diagonal (d x) * K x y * diagonal (d y)) x =
      diagonal (fun p : κ ×ₗ Fin 2 ↦ d (x (ofLex p).1) (ofLex p).2) * kernelPairMatrix K x *
        diagonal fun p : κ ×ₗ Fin 2 ↦ d (x (ofLex p).1) (ofLex p).2 := by
    ext p q
    simp only [kernelPairMatrix_apply, mul_diagonal, diagonal_mul]
  rw [kernelPfaffian_def, h, pfaffian_diagonal_mul_mul_diagonal, kernelPfaffian_def,
    ← toLex.prod_comp, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, ofLex_toLex]

/-- **Expansion of a kernel Pfaffian in its first point.** The Pfaffian of a kernel `K` at the
points `z, x₀, …, x_{k-1}` is `K(z, z)₀₁` times its Pfaffian at the points `x`, plus the bilinear
form of the Pfaffian adjugate of `[K (xᵢ, xⱼ)]` at the two rows of `[K (z, xⱼ)]`. -/
theorem kernelPfaffian_cons (K : E → E → Matrix (Fin 2) (Fin 2) R) {k : ℕ} (z : E)
    (x : Fin k → E) :
    kernelPfaffian K (Fin.cons z x : Fin (k + 1) → E) = K z z 0 1 * kernelPfaffian K x +
      (fun q : Fin k ×ₗ Fin 2 ↦ K z (x (ofLex q).1) 0 (ofLex q).2) ⬝ᵥ
        pfaffianAdjugate (kernelPairMatrix K x) *ᵥ
          fun q : Fin k ×ₗ Fin 2 ↦ K z (x (ofLex q).1) 1 (ofLex q).2 := by
  rw [kernelPfaffian_def, ← pfaffian_submatrix_orderIso _ (OrderIso.finSuccProdLex k (Fin 2)).symm,
    kernelPfaffian_def, ← pfaffian_pfaffianBorder]
  refine pfaffian_congr fun p q hpq ↦ ?_
  induction p using Lex.rec with | _ p
  induction q using Lex.rec with | _ q
  rcases p with p | p <;> rcases q with q | q
  · fin_cases p <;> fin_cases q <;> simp_all
  · fin_cases p <;> simp
  · exact absurd hpq Sum.Lex.not_inr_lt_inl
  · simp

/-- If the second rows of the blocks `K(z, xᵢ)` vanish, adding the point `z` to the points `x`
multiplies the Pfaffian of the kernel `K` by `K(z, z)₀₁`. -/
theorem kernelPfaffian_cons_of_apply_one_eq_zero {K : E → E → Matrix (Fin 2) (Fin 2) R} {k : ℕ}
    {z : E} {x : Fin k → E} (h : ∀ i τ, K z (x i) 1 τ = 0) :
    kernelPfaffian K (Fin.cons z x : Fin (k + 1) → E) = K z z 0 1 * kernelPfaffian K x := by
  have h0 : (fun q : Fin k ×ₗ Fin 2 ↦ K z (x (ofLex q).1) 1 (ofLex q).2) = 0 :=
    funext fun q ↦ h _ _
  rw [kernelPfaffian_cons, h0, mulVec_zero, dotProduct_zero, add_zero]

/-- The Pfaffian of a kernel at one point is the upper right entry of the diagonal block there. -/
theorem kernelPfaffian_fin_one (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : Fin 1 → E) :
    kernelPfaffian K x = K (x 0) (x 0) 0 1 := by
  have h := kernelPfaffian_cons K (x 0) (Fin.tail x)
  have : IsEmpty (Fin 0 ×ₗ Fin 2) := toLex.symm.isEmpty
  rw [Fin.cons_self_tail, kernelPfaffian_of_isEmpty K (Fin.tail x), mul_one] at h
  simpa [dotProduct] using h

/-- The Pfaffian of a kernel at two points, in terms of the entries of the kernel above the
diagonal. -/
theorem kernelPfaffian_fin_two (K : E → E → Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → E) :
    kernelPfaffian K x = K (x 0) (x 0) 0 1 * K (x 1) (x 1) 0 1 -
      K (x 0) (x 1) 0 0 * K (x 0) (x 1) 1 1 + K (x 0) (x 1) 0 1 * K (x 0) (x 1) 1 0 := by
  let e : Fin 2 ×ₗ Fin 2 ≃o Fin (2 * 2) :=
    { toEquiv := ofLex.trans finProdFinEquiv
      map_rel_iff' := strictMono_finProdFinEquiv_ofLex.le_iff_le }
  have he (i : Fin (2 * 2)) : ofLex (e.symm i) = (i.divNat, i.modNat) :=
    finProdFinEquiv_symm_apply i
  rw [kernelPfaffian_def, ← pfaffian_submatrix_orderIso _ e.symm, pfaffian_fin_four]
  simp [kernelPairMatrix_apply, he, Fin.divNat, Fin.modNat]

end Pfaffian

/-! ### Finite-rank kernels with a scalar correction -/

section CorrectedPairKernel

variable {ι : Type*} [Fintype ι]

/-- The **corrected pair kernel** `(G x)ᵀ * C * G y - !![0, 0; 0, s x y]` of a square matrix `C`,
two columns `G x` of functions evaluated at `x`, and a scalar kernel `s`. It is the finite-rank
matrix kernel `(G x)ᵀ * C * G y`, corrected by `s` in the lower right entry. -/
def _root_.Matrix.correctedPairKernel (C : Matrix ι ι R) (G : E → Matrix ι (Fin 2) R)
    (s : E → E → R) (x y : E) : Matrix (Fin 2) (Fin 2) R :=
  (G x)ᵀ * C * G y - !![0, 0; 0, s x y]

/-- The defining formula of `Matrix.correctedPairKernel`. -/
theorem _root_.Matrix.correctedPairKernel_def (C : Matrix ι ι R) (G : E → Matrix ι (Fin 2) R)
    (s : E → E → R) (x y : E) :
    correctedPairKernel C G s x y = (G x)ᵀ * C * G y - !![0, 0; 0, s x y] :=
  (rfl)

/-- The entries of the corrected pair kernel of the canonical skew matrix `Matrix.J`: the rows of
`G` at `inl i` and `inr i` are paired with each other. -/
theorem _root_.Matrix.correctedPairKernel_J_apply {l : Type*} [Fintype l] [DecidableEq l]
    (G : E → Matrix (l ⊕ l) (Fin 2) R) (s : E → E → R) (x y : E) (σ τ : Fin 2) :
    correctedPairKernel (J l R) G s x y σ τ =
      ∑ i, (G x (.inr i) σ * G y (.inl i) τ - G x (.inl i) σ * G y (.inr i) τ) -
        !![0, 0; 0, s x y] σ τ := by
  rw [correctedPairKernel_def, Matrix.sub_apply, mul_mul_apply, ← toBilin'_apply',
    toBilin'_J_apply]
  simp only [transpose_apply]

variable {C : Matrix ι ι R}

/-- If `C` and `s` are skew, so is the corrected pair kernel. -/
theorem _root_.Matrix.correctedPairKernel_transpose {s : E → E → R} (hC : Cᵀ = -C)
    (hs : ∀ x y, s y x = -s x y) (G : E → Matrix ι (Fin 2) R) (x y : E) :
    (correctedPairKernel C G s y x)ᵀ = -correctedPairKernel C G s x y := by
  have h : (!![0, 0; 0, s y x] : Matrix (Fin 2) (Fin 2) R)ᵀ = -!![0, 0; 0, s x y] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hs x y]
  rw [correctedPairKernel_def, correctedPairKernel_def, transpose_sub, h, transpose_mul,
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

/-- The rows of the matrices `G a` and the indicators of the second index of each pair. -/
private def pairRows (G : κ → Matrix ι (Fin 2) R) : Matrix (ι ⊕ κ) (κ ×ₗ Fin 2) R :=
  fromRows (of fun i q ↦ G (ofLex q).1 i (ofLex q).2)
    (of fun a q ↦ if a = (ofLex q).1 ∧ (ofLex q).2 = 1 then 1 else 0)

/-- The matrix of a corrected pair kernel on the indices factors through the rows of `C` and the
indices. -/
private theorem kernelPairMatrix_correctedPairKernel (C : Matrix ι ι R)
    (G : κ → Matrix ι (Fin 2) R) (S : Matrix κ κ R) :
    kernelPairMatrix (correctedPairKernel C G fun a b ↦ S a b) id =
      (pairRows G)ᵀ * fromBlocks C 0 0 (-S) * pairRows G := by
  rw [pairRows, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext p q
  rw [kernelPairMatrix_apply, correctedPairKernel_def, Matrix.sub_apply, Matrix.mul_zero,
    Matrix.mul_zero, add_zero, zero_add, Matrix.add_apply,
    transpose_mul_mul_apply (J := of fun (a : κ) (q : κ ×ₗ Fin 2) ↦
      if a = (ofLex q).1 ∧ (ofLex q).2 = 1 then (1 : R) else 0) (fun _ _ ↦ rfl), sub_eq_add_neg]
  congr 1
  generalize (ofLex p).2 = σ
  generalize (ofLex q).2 = τ
  fin_cases σ <;> fin_cases τ <;> simp

/-- The Pfaffian of a corrected pair kernel on the indices, for an alternating scalar kernel `S`.
The constant depends on neither `G` nor `S`. -/
private theorem exists_kernelPfaffian_correctedPairKernel_id_eq (hC : Cᵀ = -C)
    (hC₀ : ∀ i, C i i = 0) (e : κ ≃ ι) :
    ∃ c : R, ∀ (G : κ → Matrix ι (Fin 2) R) (S : Matrix κ κ R), Sᵀ = -S → (∀ a, S a a = 0) →
      kernelPfaffian (correctedPairKernel C G fun a b ↦ S a b) id =
        c * det (of fun a b ↦ G b (e a) 0) * S.pfaffian := by
  -- The pairs split into those with second index `0` and those with second index `1`.
  let E' : κ ×ₗ Fin 2 ≃ κ ⊕ₗ κ := (ofLex.trans (Equiv.prodComm κ (Fin 2))).trans <|
    ((finTwoEquiv.prodCongr (Equiv.refl κ)).trans (Equiv.boolProdEquivSum κ)).trans toLex
  obtain ⟨t, ht⟩ := exists_forall_pfaffian_submatrix_equiv R E'
  refine ⟨((t : ℤ) : R) * (C.submatrix e e).pfaffian * (-1) ^ (Fintype.card κ / 2),
    fun G S hS hS₀ ↦ ?_⟩
  let D : Matrix (κ ⊕ₗ κ) (κ ⊕ₗ κ) R :=
    (fromBlocks (C.submatrix e e) 0 0 (-S)).submatrix ofLex ofLex
  let F : κ ×ₗ Fin 2 ≃ ι ⊕ κ := (E'.trans ofLex).trans (e.sumCongr (Equiv.refl κ))
  let N : Matrix (κ ×ₗ Fin 2) (κ ×ₗ Fin 2) R := (pairRows G).submatrix F id
  have hM : kernelPairMatrix (correctedPairKernel C G fun a b ↦ S a b) id =
      Nᵀ * D.submatrix E' E' * N := by
    have hF : D.submatrix E' E' = (fromBlocks C 0 0 (-S)).submatrix F F := by
      ext p q
      simp only [D, F, submatrix_apply, Equiv.trans_apply, Equiv.sumCongr_apply]
      rcases ofLex (E' p) with a | a <;> rcases ofLex (E' q) with b | b <;> simp
    rw [hF, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id,
      kernelPairMatrix_correctedPairKernel]
  have hdet : N.det = det (of fun a b ↦ G b (e a) 0) := by
    have hN : N.submatrix (E'.trans ofLex).symm (E'.trans ofLex).symm =
        fromBlocks (of fun a b ↦ G b (e a) 0) (of fun a b ↦ G b (e a) 1) 0 1 := by
      ext p q
      rcases p with a | a <;> rcases q with b | b <;>
        simp [N, F, E', finTwoEquiv, pairRows, Matrix.one_apply]
    rw [← det_submatrix_equiv_self (E'.trans ofLex).symm N, hN, det_fromBlocks_zero₂₁, det_one,
      mul_one]
  have hD : D.pfaffian =
      (C.submatrix e e).pfaffian * ((-1) ^ (Fintype.card κ / 2) * S.pfaffian) := by
    rw [pfaffian_fromBlocks_zero₁₂, ← neg_one_smul R S, pfaffian_smul]
  have hDt : Dᵀ = -D := transpose_submatrix_of_transpose_eq_neg (by
    simp [fromBlocks_transpose, fromBlocks_neg, transpose_submatrix_of_transpose_eq_neg hC e, hS]) _
  have hDd (p) : D p p = 0 := by
    simp only [D, submatrix_apply]
    rcases ofLex p with a | a <;> simp [hC₀, hS₀]
  have hP := pfaffian_mul_mul_transpose Nᵀ (D.submatrix E' E')
    (transpose_submatrix_of_transpose_eq_neg hDt E') fun p ↦ hDd _
  rw [transpose_transpose, ← hM, det_transpose, hdet, ht D fun i j _ ↦ congrFun₂ hDt i j, hD] at hP
  rw [kernelPfaffian_def, hP]
  ring

/-- **The Pfaffian of a corrected pair kernel at as many points as `C` has rows** is, up to a
constant factor, the product of the determinant of the first columns of `G` at the points and the
Pfaffian of `[s (xᵢ, xⱼ)]`. -/
theorem exists_kernelPfaffian_correctedPairKernel_eq (hC : Cᵀ = -C) (hC₀ : ∀ i, C i i = 0)
    (G : E → Matrix ι (Fin 2) R) (s : E → E → R) (e : κ ≃ ι) :
    ∃ c : R, ∀ x : κ → E, kernelPfaffian (correctedPairKernel C G s) x =
      c * det (of fun a b ↦ G (x b) (e a) 0) * pfaffian (of fun a b ↦ s (x a) (x b)) := by
  obtain ⟨c, hc⟩ := exists_kernelPfaffian_correctedPairKernel_id_eq hC hC₀ e
  refine ⟨c, fun x ↦ ?_⟩
  -- Both Pfaffians only read `s (xₐ, x_b)` for `a < b`, and these values extend to an alternating
  -- kernel on the indices.
  let S : Matrix κ κ R := ofStrictUpper fun p ↦ s (x p.val.1) (x p.val.2)
  have hS (a b : κ) (hab : a < b) : S a b = s (x a) (x b) :=
    ofStrictUpper_apply_of_lt (fun p ↦ s (x p.val.1) (x p.val.2)) ⟨(a, b), hab⟩
  have hK : kernelPfaffian (correctedPairKernel C G s) x =
      kernelPfaffian (correctedPairKernel C (fun a ↦ G (x a)) fun a b ↦ S a b) id := by
    rw [kernelPfaffian_def, kernelPfaffian_def]
    refine pfaffian_congr fun p q hpq ↦ ?_
    simp only [kernelPairMatrix_apply, correctedPairKernel_def, Matrix.sub_apply, id_eq]
    congr 1
    rcases Prod.Lex.lt_iff.1 hpq with h | ⟨-, h⟩
    · rw [hS _ _ h]
    · have h0 : (ofLex p).2 = 0 := by omega
      simp [h0]
  rw [hK, hc _ _ (transpose_ofStrictUpper _) (ofStrictUpper_apply_diag _)]
  exact congrArg _ (pfaffian_congr hS)

/-- **Change of basis in the Pfaffian of a corrected pair kernel.** If the first columns of `G` are
linear combinations of as many functions `φⱼ` as there are points, the Pfaffian of the corrected
pair kernel at the points is, up to a constant factor, the product of `det [φᵢ(xⱼ)]` and the
Pfaffian of `[s (xᵢ, xⱼ)]`. -/
theorem exists_kernelPfaffian_correctedPairKernel_eq_of_eq_sum (hC : Cᵀ = -C)
    (hC₀ : ∀ i, C i i = 0) {G : E → Matrix ι (Fin 2) R} (s : E → E → R) (e : κ ≃ ι)
    {φ : κ → E → R} (hφ : ∀ i, ∃ v : κ → R, ∀ x, G x i 0 = ∑ j, v j * φ j x) :
    ∃ c : R, ∀ x : κ → E, kernelPfaffian (correctedPairKernel C G s) x =
      c * det (of fun a b ↦ φ a (x b)) * pfaffian (of fun a b ↦ s (x a) (x b)) := by
  obtain ⟨c, hc⟩ := exists_kernelPfaffian_correctedPairKernel_eq hC hC₀ G s e
  choose V hV using hφ
  refine ⟨c * det (of fun a b ↦ V (e a) b), fun x ↦ ?_⟩
  have h : (of fun a b ↦ G (x b) (e a) 0) =
      (of fun a b ↦ V (e a) b) * of fun a b ↦ φ a (x b) := by
    ext a b
    simp only [of_apply, Matrix.mul_apply, hV]
  rw [hc, h, det_mul, ← mul_assoc c]

/-- Enlarging `C` and `G` by zero rows does not change the corrected pair kernel. -/
private theorem correctedPairKernel_fromBlocks_zero {ν : Type*} [Fintype ν] (C : Matrix ι ι R)
    (G : E → Matrix ι (Fin 2) R) (s : E → E → R) :
    correctedPairKernel (fromBlocks C 0 0 (0 : Matrix ν ν R)) (fun x ↦ fromRows (G x) 0) s =
      correctedPairKernel C G s := by
  funext x y
  simp [correctedPairKernel_def, transpose_fromRows, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

/-- The Pfaffian of a corrected pair kernel vanishes at more points than `C` has rows. -/
theorem kernelPfaffian_correctedPairKernel_eq_zero_of_card_lt (hC : Cᵀ = -C)
    (hC₀ : ∀ i, C i i = 0) (G : E → Matrix ι (Fin 2) R) (s : E → E → R)
    (hcard : Fintype.card ι < Fintype.card κ) (x : κ → E) :
    kernelPfaffian (correctedPairKernel C G s) x = 0 := by
  -- Enlarged by zero rows to the number of points, `G` has a vanishing determinant.
  let ν := Fin (Fintype.card κ - Fintype.card ι)
  let e : κ ≃ ι ⊕ ν := Fintype.equivOfCardEq (by simp [ν]; omega)
  obtain ⟨c, hc⟩ := exists_kernelPfaffian_correctedPairKernel_eq
    (C := fromBlocks C 0 0 (0 : Matrix ν ν R)) (by simp [fromBlocks_transpose, hC, fromBlocks_neg])
    (by rintro (_ | _) <;> simp [hC₀]) (fun x ↦ fromRows (G x) 0) s e
  have h0 : det (of fun a b ↦ fromRows (G (x b)) (0 : Matrix ν (Fin 2) R) (e a) 0) = 0 :=
    det_eq_zero_of_row_eq_zero (e.symm (.inr ⟨0, by omega⟩)) fun b ↦ by simp
  rw [← correctedPairKernel_fromBlocks_zero (ν := ν), hc, h0, mul_zero, zero_mul]

end CorrectedPairKernel

end TauCeti
