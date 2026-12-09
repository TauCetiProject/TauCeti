/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.LinearAlgebra.Eigenspace.RealPlane
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Real Schur forms

A real square matrix need not be orthogonally similar to an upper triangular one: its nonreal
eigenvalues come in conjugate pairs, which no real triangular matrix carries on its diagonal. The
real substitute is a block upper triangular matrix with diagonal blocks of order one, carrying the
real eigenvalues, and of order two, each carrying a pair of conjugate nonreal eigenvalues. This
file sets up that normal form, which rests on two facts about real spectra.

* A real `2 × 2` matrix has no real eigenvalue exactly when the discriminant of its characteristic
  polynomial is negative; for `[[a, b], [c, d]]` this discriminant is `(a - d) ^ 2 + 4 b c`. This
  criterion, `Matrix.forall_eval_charpoly_ne_zero_iff_discr_neg`, is proved with the other facts
  about matrix discriminants in `TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant`.
* When all eigenvalues of a real matrix are real, the matrix is orthogonally similar to an upper
  triangular matrix with these eigenvalues on the diagonal, in any prescribed order. The spectrum
  is read in `ℂ`: the hypothesis is that `d` enumerates the complex roots of the characteristic
  polynomial with multiplicity (`Polynomial.IsRootEnumeration`).

The predicate `Matrix.IsRealSchurForm T b` says that `T` is in real Schur form for the block map
`b`, which assigns every index to a block: `b` is monotone, `T` is block upper triangular for `b`,
and every block has order one, or order two and no real eigenvalue. A real Schur form is upper
Hessenberg, and its nonzero entries below the diagonal lie in blocks of order two. Its
characteristic polynomial is the product of those of its diagonal blocks.

## Main definitions

* `Matrix.IsRealSchurForm T b`: `T` is in real Schur form for the block map `b`.

## Main results

* `Matrix.exists_orthogonal_isUpperTriangular_diag_iff`: **real triangularization.** A real
  matrix `A` has an orthogonal `Q` with `Qᵀ A Q` upper triangular with diagonal `d` exactly when
  `d` enumerates the complex eigenvalues of `A` with multiplicity.
* `Matrix.exists_orthogonal_isRealSchurForm_iff`: **ordered real Schur form.** A real matrix `A`
  is orthogonally similar to a real Schur form with prescribed block spectra `s` exactly when each
  `s a` is a real singleton or a nonreal complex conjugate pair and their sum is the complex
  characteristic root multiset of `A`.
* `Matrix.exists_orthogonal_isRealSchurForm`: every real square matrix is orthogonally similar to
  a real Schur form.
* `Matrix.IsRealSchurForm.charpoly_eq_prod`: the characteristic polynomial of a real Schur form is
  the product of those of its diagonal blocks.
* `Matrix.IsRealSchurForm.roots_toSquareBlock` and
  `Matrix.IsRealSchurForm.sum_roots_toSquareBlock`: each block of a real Schur form carries one
  real eigenvalue or a nonreal conjugate pair, and their complex spectra sum to that of the matrix.
* `Matrix.IsRealSchurForm.isUpperHessenberg`: a real Schur form is upper Hessenberg.
* `Matrix.IsRealSchurForm.card_eq_two_of_apply_ne_zero`: a nonzero entry below the diagonal lies
  in a block of order two.
* `Matrix.isRealSchurForm_id_iff`: the real Schur forms with blocks of order one only are the upper
  triangular matrices.
* `Matrix.isRealSchurForm_const_iff_discr_neg`: a real `2 × 2` matrix is a real Schur form with a
  single block exactly when its discriminant is negative.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985:
  Theorem 2.3.1 (p. 79) and Theorem 2.3.4 (p. 82).
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997: Theorem 4.3 (p. 147).
-/

public section

open Polynomial

namespace Matrix

/-- **Real triangularization.** A real matrix `A` is orthogonally similar to an upper triangular
matrix with diagonal `d` exactly when `d` enumerates the eigenvalues of `A` in `ℂ` with their
algebraic multiplicities. In particular, a real matrix whose eigenvalues are all real is
orthogonally similar to an upper triangular matrix with these eigenvalues on the diagonal, in any
prescribed order. -/
theorem exists_orthogonal_isUpperTriangular_diag_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (∃ Q ∈ orthogonalGroup ι ℝ, (Qᵀ * A * Q).IsUpperTriangular ∧ (Qᵀ * A * Q).diag = d) ↔
      A.charpoly.IsRootEnumeration fun i ↦ (d i : ℂ) := by
  refine Iff.trans ?_ (A.charpoly_monic.isRootEnumeration_algebraMap_comp_iff
    A.charpoly_natDegree_eq_dim.le (FaithfulSMul.algebraMap_injective ℝ ℂ)).symm
  rw [← exists_unitary_isUpperTriangular_diag_iff]
  simp only [Subtype.exists, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    exists_prop]

section RealSchurForm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- `T` is in **real Schur form** for the block map `b : ι → α`, which assigns every index to a
block: `b` is monotone, `T` is block upper triangular for `b`, and every block has one index, or
two indices and a diagonal block `T.toSquareBlock b a` without real eigenvalues. Every `a : α`
is a block, so `b` is onto. -/
structure IsRealSchurForm [Preorder ι] (T : Matrix ι ι ℝ) (b : ι → α) : Prop where
  /-- The blocks are intervals of indices, in increasing order. -/
  monotone : Monotone b
  /-- The entries below the diagonal blocks vanish. -/
  blockTriangular : T.BlockTriangular b
  /-- Every block has order one, or order two and no real eigenvalue. -/
  card_eq_one_or : ∀ a, Fintype.card {i // b i = a} = 1 ∨
    Fintype.card {i // b i = a} = 2 ∧ ∀ x : ℝ, (T.toSquareBlock b a).charpoly.eval x ≠ 0

namespace IsRealSchurForm

variable [Preorder ι] {T : Matrix ι ι ℝ} {b : ι → α}

/-- Every block of a real Schur form has at most two indices. -/
theorem card_le_two (hT : IsRealSchurForm T b) (a : α) : Fintype.card {i // b i = a} ≤ 2 := by
  rcases hT.card_eq_one_or a with h | h <;> omega

/-- Every block of a real Schur form is nonempty. -/
theorem surjective (hT : IsRealSchurForm T b) : Function.Surjective b := by
  intro a
  have : 0 < Fintype.card {i // b i = a} := by rcases hT.card_eq_one_or a with h | h <;> omega
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨i, hi⟩

/-- The characteristic polynomial of a real Schur form is the product of the characteristic
polynomials of its diagonal blocks. -/
theorem charpoly_eq_prod [Fintype α] (hT : IsRealSchurForm T b) :
    T.charpoly = ∏ a, (T.toSquareBlock b a).charpoly := by
  rw [hT.blockTriangular.charpoly_eq, Finset.image_univ_of_surjective hT.surjective]

/-- A nonzero entry of a real Schur form on or below the diagonal lies in a diagonal block. -/
theorem eq_of_apply_ne_zero (hT : IsRealSchurForm T b) {i j : ι} (hji : j ≤ i)
    (h : T i j ≠ 0) : b i = b j :=
  ((hT.monotone hji).lt_or_eq.resolve_left fun hlt ↦ h (hT.blockTriangular hlt)).symm

/-- A nonzero entry of a real Schur form strictly below the diagonal lies in a block of order
two. -/
theorem card_eq_two_of_apply_ne_zero (hT : IsRealSchurForm T b) {i j : ι} (hji : j < i)
    (h : T i j ≠ 0) : Fintype.card {k // b k = b i} = 2 := by
  have hb := hT.eq_of_apply_ne_zero hji.le h
  refine le_antisymm (hT.card_le_two _) (Fintype.one_lt_card_iff.mpr ⟨⟨i, rfl⟩, ⟨j, hb.symm⟩, ?_⟩)
  simpa [Subtype.ext_iff] using hji.ne'

/-- A real Schur form is upper Hessenberg: since its blocks have at most two consecutive indices,
the entries more than one place below the diagonal lie below the diagonal blocks. -/
theorem isUpperHessenberg [SuccOrder ι] (hT : IsRealSchurForm T b) : T.IsUpperHessenberg := by
  refine isUpperHessenberg_iff.mpr fun i j hji ↦ ?_
  by_contra h
  have hj : j < Order.succ j :=
    Order.lt_succ_of_not_isMax (not_isMax_of_lt ((Order.le_succ j).trans_lt hji))
  have hb := hT.eq_of_apply_ne_zero (hj.trans hji).le h
  have hs : b (Order.succ j) = b j :=
    le_antisymm (hb ▸ hT.monotone hji.le) (hT.monotone hj.le)
  -- `j`, `succ j` and `i` are three distinct indices of the block of `j`.
  refine (hT.card_le_two (b j)).not_gt (Fintype.two_lt_card_iff.mpr
    ⟨⟨j, rfl⟩, ⟨Order.succ j, hs⟩, ⟨i, hb⟩, ?_, ?_, ?_⟩) <;>
    simp only [ne_eq, Subtype.mk.injEq]
  · exact hj.ne
  · exact (hj.trans hji).ne
  · exact hji.ne

/-- Each diagonal block of a real Schur form has complex characteristic roots consisting of either
a single real eigenvalue or a pair of nonreal complex conjugate eigenvalues. -/
theorem roots_toSquareBlock (hT : IsRealSchurForm T b) (a : α) :
    (∃ r : ℝ, ((T.toSquareBlock b a).map (algebraMap ℝ ℂ)).charpoly.roots = {(r : ℂ)}) ∨
      ∃ z : ℂ, z.im ≠ 0 ∧
        ((T.toSquareBlock b a).map (algebraMap ℝ ℂ)).charpoly.roots = {z, star z} := by
  let M := T.toSquareBlock b a
  rcases hT.card_eq_one_or a with h1 | ⟨h2, hno⟩
  · let e := Fintype.equivFinOfCardEq h1
    let r : ℝ := (M.submatrix e.symm e.symm) 0 0
    refine .inl ⟨r, ?_⟩
    have hdiag : M.submatrix e.symm e.symm = diagonal fun _ ↦ r := by
      ext i j; simp [r, Fin.eq_zero i, Fin.eq_zero j]
    have hchar : M.charpoly = X - C r := by
      rw [← charpoly_reindex e M, reindex_apply, hdiag, charpoly_diagonal, Fin.prod_univ_one]
    rw [charpoly_map, hchar, Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap,
      roots_X_sub_C]
  · refine .inr ?_
    let p := (M.map (algebraMap ℝ ℂ)).charpoly
    have hcard : p.roots.card = 2 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, h2]
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.roots.card)
    have haeval : aeval z M.charpoly = 0 := by
      have hr := isRoot_of_mem_roots hz
      dsimp only [p] at hr
      rw [charpoly_map, Polynomial.IsRoot, eval_map, ← aeval_def] at hr
      exact hr
    have him : z.im ≠ 0 := by
      intro him0
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hzr, ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
        Complex.coe_algebraMap, Complex.ofReal_eq_zero] at haeval
      exact hno z.re haeval
    have hstar_mem : star z ∈ p.roots := by
      rw [mem_roots (charpoly_monic _).ne_zero, IsRoot, charpoly_map, eval_map_algebraMap]
      simpa [Complex.star_def, aeval_conj] using congrArg star haeval
    have hne : star z ≠ z := fun h ↦ him (by
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith)
    have hmem_erase : star z ∈ p.roots.erase z := (Multiset.mem_erase_of_ne hne).mpr hstar_mem
    have hcard_erase : (p.roots.erase z).card = 1 := by
      rw [Multiset.card_erase_of_mem hz, hcard]; rfl
    have hnil : (p.roots.erase z).erase (star z) = 0 :=
      Multiset.card_eq_zero.mp (by rw [Multiset.card_erase_of_mem hmem_erase, hcard_erase]; rfl)
    refine ⟨z, him, ?_⟩
    rw [← Multiset.cons_erase hz, ← Multiset.cons_erase hmem_erase, hnil]
    rfl

/-- The complex characteristic roots of a real Schur form are the sum, with multiplicity, of
those of its diagonal blocks. -/
theorem sum_roots_toSquareBlock [Fintype α] (hT : IsRealSchurForm T b) :
    ∑ a, ((T.toSquareBlock b a).map (algebraMap ℝ ℂ)).charpoly.roots =
      (T.map (algebraMap ℝ ℂ)).charpoly.roots := by
  classical
  rw [charpoly_map, hT.charpoly_eq_prod, Polynomial.map_prod]
  symm
  suffices h : ∀ s : Finset α,
      (∏ a ∈ s, (T.toSquareBlock b a).charpoly.map (algebraMap ℝ ℂ)).roots =
        ∑ a ∈ s, ((T.toSquareBlock b a).map (algebraMap ℝ ℂ)).charpoly.roots from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : ∀ x : α, (T.toSquareBlock b x).charpoly.map (algebraMap ℝ ℂ) ≠ 0 := fun x ↦
      charpoly_map (T.toSquareBlock b x) (algebraMap ℝ ℂ) ▸ (charpoly_monic _).ne_zero
    have hprod : ∏ x ∈ s, (T.toSquareBlock b x).charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ ↦ hne x
    rw [Finset.prod_insert ha, roots_mul (mul_ne_zero (hne a) hprod), ih, Finset.sum_insert ha,
      charpoly_map]

/-- Reindexing a real Schur form and its block map along order isomorphisms yields a real Schur
form. -/
theorem submatrix_orderIso {ι' α' : Type*} [Fintype ι'] [DecidableEq ι']
    [Preorder ι'] [LinearOrder α'] (hT : IsRealSchurForm T b)
    (eι : ι' ≃o ι) (eα : α ≃o α') :
    IsRealSchurForm (T.submatrix eι eι) (eα ∘ b ∘ eι) where
  monotone := eα.monotone.comp (hT.monotone.comp eι.monotone)
  blockTriangular _ _ hij := hT.blockTriangular (eα.lt_iff_lt.mp hij)
  card_eq_one_or a' := by
    let ef : {i' : ι' // (eα ∘ b ∘ eι) i' = a'} ≃ {i : ι // b i = eα.symm a'} :=
      { toFun := fun ⟨i', hi'⟩ ↦ ⟨eι i', eα.eq_symm_apply.mpr hi'⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨eι.symm i, by simp [hi]⟩
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    have hcard : Fintype.card {i' : ι' // (eα ∘ b ∘ eι) i' = a'} =
        Fintype.card {i : ι // b i = eα.symm a'} := Fintype.card_congr ef
    have hchar : ((T.submatrix eι eι).toSquareBlock (eα ∘ b ∘ eι) a').charpoly =
        (T.toSquareBlock b (eα.symm a')).charpoly :=
      charpoly_toSquareBlock_submatrix T b eι.toEquiv eα.toEquiv a'
    rw [hcard, hchar]
    exact hT.card_eq_one_or (eα.symm a')

end IsRealSchurForm

/-- The real Schur forms whose blocks are the single indices are the upper triangular matrices. -/
@[simp]
theorem isRealSchurForm_id_iff [LinearOrder ι] {T : Matrix ι ι ℝ} :
    IsRealSchurForm T id ↔ T.IsUpperTriangular :=
  ⟨IsRealSchurForm.blockTriangular, fun h ↦ ⟨monotone_id, h, fun _ ↦ .inl (by simp)⟩⟩

/-- A real `2 × 2` matrix is a real Schur form with a single block exactly when its discriminant is
negative, that is, when it has no real eigenvalue. -/
theorem isRealSchurForm_const_iff_discr_neg [Preorder ι] (M : Matrix ι ι ℝ)
    (hι : Fintype.card ι = 2) : IsRealSchurForm M (fun _ ↦ ()) ↔ M.discr < 0 := by
  have hcard : Fintype.card {i // (fun _ : ι ↦ ()) i = ()} = 2 := by simp [hι]
  rw [← forall_eval_charpoly_ne_zero_iff_discr_neg M hι, ← charpoly_toSquareBlock_const M ()]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨monotone_const, fun _ _ h ↦ (lt_irrefl _ h).elim,
    fun _ ↦ .inr ⟨hcard, h⟩⟩⟩
  rcases h.card_eq_one_or () with h1 | h2
  · simp [hι] at h1
  · exact h2.2

end RealSchurForm

private theorem isRealSchurForm_reindex_fromBlocks {r m k : ℕ}
    {C : Matrix (Fin r) (Fin r) ℝ} {F : Matrix (Fin r) (Fin m) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    {b' : Fin m → Fin k} (hD : IsRealSchurForm D b')
    (hC : r = 1 ∨ r = 2 ∧ ∀ x : ℝ, C.charpoly.eval x ≠ 0) :
    let T := reindex finSumFinEquiv finSumFinEquiv (fromBlocks C F 0 D)
    let b : Fin (r + m) → Fin (k + 1) :=
      Sum.elim (fun _ ↦ 0) (Fin.succ ∘ b') ∘ finSumFinEquiv.symm
    IsRealSchurForm T b ∧
      (T.toSquareBlock b 0).charpoly = C.charpoly ∧
      ∀ j : Fin k, (T.toSquareBlock b j.succ).charpoly = (D.toSquareBlock b' j).charpoly := by
  intro T b
  have hmono : Monotone b := fun i j hij ↦ by
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    rcases u with i₁ | i₂ <;> rcases v with j₁ | j₂
    · simp [b]
    · simp [b]
    · simp only [Fin.le_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Fin.val_natAdd, Fin.val_castAdd] at hij; omega
    · simp only [b, Equiv.symm_apply_apply, Function.comp_apply, Sum.elim_inr, Fin.succ_le_succ_iff]
      simp only [Fin.le_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hij
      exact hD.monotone (Fin.le_def.mpr (by omega))
  have hbt : T.BlockTriangular b := fun i j hij ↦ by
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective j
    rcases u with i₁ | i₂ <;> rcases v with j₁ | j₂
    · simp [b] at hij
    · simp [b] at hij
    · simp [T]
    · simp only [b, Equiv.symm_apply_apply, Function.comp_apply, Sum.elim_inr,
        Fin.succ_lt_succ_iff] at hij
      simpa [T] using hD.blockTriangular hij
  let e0 : Fin r ≃ {i // b i = 0} :=
    Equiv.ofBijective (fun i ↦ ⟨finSumFinEquiv (Sum.inl i), by simp [b]⟩)
      ⟨fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (Subtype.mk.inj h)), fun ⟨i, hi⟩ ↦ by
        rcases h : finSumFinEquiv.symm i with j | _
        · exact ⟨j, Subtype.ext <| by simp [← h]⟩
        · simp [b, h] at hi⟩
  have hchar0 : (T.toSquareBlock b 0).charpoly = C.charpoly := by
    rw [← charpoly_reindex e0.symm]; exact congrArg charpoly (ext fun _ _ ↦ by simp [e0, T])
  let es (j : Fin k) : {i' : Fin m // b' i' = j} ≃ {i // b i = j.succ} :=
    Equiv.ofBijective (fun ⟨i', hi'⟩ ↦ ⟨finSumFinEquiv (Sum.inr i'), by simp [b, hi']⟩)
      ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (Subtype.mk.inj h))),
       fun ⟨i, hi⟩ ↦ by
         rcases h : finSumFinEquiv.symm i with _ | i'
         · exact False.elim (Fin.succ_ne_zero j (by simpa [b, h] using hi.symm))
         · exact ⟨⟨i', by simpa [b, h] using hi⟩, Subtype.ext <| by simp [← h]⟩⟩
  have hchars (j : Fin k) :
      (T.toSquareBlock b j.succ).charpoly = (D.toSquareBlock b' j).charpoly := by
    rw [← charpoly_reindex (es j).symm]; exact congrArg charpoly (ext fun _ _ ↦ by simp [es, T])
  refine ⟨⟨hmono, hbt, Fin.cases ?_ fun j ↦ ?_⟩, hchar0, hchars⟩
  · rw [← Fintype.card_congr e0, Fintype.card_fin, hchar0]; exact hC
  · rw [← Fintype.card_congr (es j), hchars j]; exact hD.card_eq_one_or j

private theorem exists_orthogonal_isRealSchurForm_step {r m k : ℕ}
    (A : Matrix (Fin (r + m)) (Fin (r + m)) ℝ)
    {U : Matrix (Fin (r + m)) (Fin (r + m)) ℝ} (hU : U ∈ orthogonalGroup (Fin (r + m)) ℝ)
    {C : Matrix (Fin r) (Fin r) ℝ} {F : Matrix (Fin r) (Fin m) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hB : (Uᵀ * A * U).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks C F 0 D)
    (hAprod : A.charpoly = C.charpoly * D.charpoly)
    (hC : r = 1 ∨ r = 2 ∧ ∀ x : ℝ, C.charpoly.eval x ≠ 0)
    {s : Fin (k + 1) → Multiset ℂ}
    (hsum : ∑ j, s j = (A.map (algebraMap ℝ ℂ)).charpoly.roots)
    (hCs : (C.map (algebraMap ℝ ℂ)).charpoly.roots = s 0)
    (ih : ∑ j : Fin k, s j.succ = (D.map (algebraMap ℝ ℂ)).charpoly.roots →
      ∃ V ∈ orthogonalGroup (Fin m) ℝ, ∃ b' : Fin m → Fin k,
        IsRealSchurForm (Vᵀ * D * V) b' ∧
          ∀ j : Fin k,
            (((Vᵀ * D * V).toSquareBlock b' j).map (algebraMap ℝ ℂ)).charpoly.roots = s j.succ) :
    ∃ Q ∈ orthogonalGroup (Fin (r + m)) ℝ, ∃ b : Fin (r + m) → Fin (k + 1),
      IsRealSchurForm (Qᵀ * A * Q) b ∧
        ∀ j, (((Qᵀ * A * Q).toSquareBlock b j).map (algebraMap ℝ ℂ)).charpoly.roots = s j := by
  have hDsum : ∑ j : Fin k, s j.succ = (D.map (algebraMap ℝ ℂ)).charpoly.roots := by
    have hprod : (A.map (algebraMap ℝ ℂ)).charpoly.roots =
        (C.map (algebraMap ℝ ℂ)).charpoly.roots + (D.map (algebraMap ℝ ℂ)).charpoly.roots := by
      rw [charpoly_map, hAprod, Polynomial.map_mul, roots_mul, charpoly_map, charpoly_map]
      exact mul_ne_zero (charpoly_map C (algebraMap ℝ ℂ) ▸ (charpoly_monic _).ne_zero)
        (charpoly_map D (algebraMap ℝ ℂ) ▸ (charpoly_monic _).ne_zero)
    rw [Fin.sum_univ_succ, hprod, hCs] at hsum
    exact add_left_cancel hsum
  obtain ⟨V, hV, b', hD, hDs⟩ := ih hDsum
  let W := UnitaryGroup.fromBlocksOne ℝ r m ⟨V, hV⟩
  have hWsub : W.val.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks 1 0 0 V := by
    rw [UnitaryGroup.coe_fromBlocksOne]
    exact (reindex finSumFinEquiv finSumFinEquiv).symm_apply_apply _
  have hconj : (U * W.val)ᵀ * A * (U * W.val) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks C (F * V) 0 (Vᵀ * D * V)) := by
    have hsub : ((U * W.val)ᵀ * A * (U * W.val)).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks C (F * V) 0 (Vᵀ * D * V) := by
      have h : (U * W.val)ᵀ * A * (U * W.val) = W.valᵀ * (Uᵀ * A * U) * W.val := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [h, ← submatrix_mul_equiv _ _ finSumFinEquiv finSumFinEquiv finSumFinEquiv,
        ← submatrix_mul_equiv _ _ finSumFinEquiv finSumFinEquiv finSumFinEquiv,
        ← transpose_submatrix, hWsub, hB]
      simp [fromBlocks_transpose, fromBlocks_multiply]
    exact ((reindex finSumFinEquiv finSumFinEquiv).symm_apply_eq).mp hsub
  obtain ⟨hschur, hchar0, hchars⟩ := isRealSchurForm_reindex_fromBlocks hD (F := F * V) hC
  refine ⟨U * W.val, mul_mem hU W.property, _, hconj ▸ hschur, Fin.cases ?_ fun j ↦ ?_⟩
  · rw [hconj, charpoly_map, hchar0, ← charpoly_map, hCs]
  · rw [hconj, charpoly_map, hchars j, ← charpoly_map, hDs j]

private theorem exists_orthogonal_real_block {m k : ℕ} (A : Matrix (Fin (1 + m)) (Fin (1 + m)) ℝ)
    {s : Fin (k + 1) → Multiset ℂ} {x : ℝ} (hx : s 0 = {(x : ℂ)})
    (hsum : ∑ j, s j = (A.map (algebraMap ℝ ℂ)).charpoly.roots)
    (ih : ∀ D : Matrix (Fin m) (Fin m) ℝ,
      ∑ j : Fin k, s j.succ = (D.map (algebraMap ℝ ℂ)).charpoly.roots →
        ∃ V ∈ orthogonalGroup (Fin m) ℝ, ∃ b' : Fin m → Fin k,
          IsRealSchurForm (Vᵀ * D * V) b' ∧
            ∀ j : Fin k,
              (((Vᵀ * D * V).toSquareBlock b' j).map (algebraMap ℝ ℂ)).charpoly.roots = s j.succ) :
    ∃ Q ∈ orthogonalGroup (Fin (1 + m)) ℝ, ∃ b : Fin (1 + m) → Fin (k + 1),
      IsRealSchurForm (Qᵀ * A * Q) b ∧
        ∀ j, (((Qᵀ * A * Q).toSquareBlock b j).map (algebraMap ℝ ℂ)).charpoly.roots = s j := by
  have hx_mem : x ∈ A.toEuclideanLin.charpoly.roots := by
    have hroot := isRoot_of_mem_roots (by rw [← hsum, Fin.sum_univ_succ, hx]; simp : (x : ℂ) ∈ _)
    rw [charpoly_map, Polynomial.IsRoot, eval_map, ← aeval_def, ← Complex.coe_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap,
      Complex.ofReal_eq_zero] at hroot
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin (1 + m)) ℝ).toBasis,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    exact (mem_roots (charpoly_monic _).ne_zero).mpr hroot
  obtain ⟨W, hW, hdim, hWroots⟩ :=
    A.toEuclideanLin.exists_invariant_finrank_eq_roots_charpoly_restrict
      (Multiset.singleton_le.mpr hx_mem)
  have hdim1 : Module.finrank ℝ W = 1 := by simpa using hdim
  obtain ⟨U, C, F, D, hB, hCchar, hAprod⟩ :=
    exists_unitary_submatrix_fromBlocks_of_le_comap A hW hdim1
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have hCpoly : C.charpoly = X - Polynomial.C x := by
    rw [hCchar]
    simpa [hWroots] using (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (A.toEuclideanLin.restrict hW).charpoly_monic
      (by rw [hWroots, Multiset.card_singleton, LinearMap.charpoly_natDegree, hdim1])).symm
  have hCs : (C.map (algebraMap ℝ ℂ)).charpoly.roots = s 0 := by
    rw [hx, charpoly_map, hCpoly, Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap,
      roots_X_sub_C]
  exact exists_orthogonal_isRealSchurForm_step A U.property hB hAprod (.inl rfl) hsum hCs (ih D)

private theorem exists_orthogonal_nonreal_block {m k : ℕ} (A : Matrix (Fin (2 + m)) (Fin (2 + m)) ℝ)
    {s : Fin (k + 1) → Multiset ℂ} {z : ℂ} (him : z.im ≠ 0) (hz : s 0 = {z, star z})
    (hsum : ∑ j, s j = (A.map (algebraMap ℝ ℂ)).charpoly.roots)
    (ih : ∀ D : Matrix (Fin m) (Fin m) ℝ,
      ∑ j : Fin k, s j.succ = (D.map (algebraMap ℝ ℂ)).charpoly.roots →
        ∃ V ∈ orthogonalGroup (Fin m) ℝ, ∃ b' : Fin m → Fin k,
          IsRealSchurForm (Vᵀ * D * V) b' ∧
            ∀ j : Fin k,
              (((Vᵀ * D * V).toSquareBlock b' j).map (algebraMap ℝ ℂ)).charpoly.roots = s j.succ) :
    ∃ Q ∈ orthogonalGroup (Fin (2 + m)) ℝ, ∃ b : Fin (2 + m) → Fin (k + 1),
      IsRealSchurForm (Qᵀ * A * Q) b ∧
        ∀ j, (((Qᵀ * A * Q).toSquareBlock b j).map (algebraMap ℝ ℂ)).charpoly.roots = s j := by
  have hzaeval : aeval z A.toEuclideanLin.charpoly = 0 := by
    rw [← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun (Fin (2 + m)) ℝ).toBasis,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, aeval_def, ← eval_map,
      ← charpoly_map]
    exact isRoot_of_mem_roots (by rw [← hsum, Fin.sum_univ_succ, hz]; simp)
  obtain ⟨W, hW, hdim, hWchar⟩ :=
    A.toEuclideanLin.exists_invariant_finrank_two_charpoly_restrict hzaeval him
  obtain ⟨U, C, F, D, hB, hCchar, hAprod⟩ :=
    exists_unitary_submatrix_fromBlocks_of_le_comap A hW hdim
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have hCno : ∀ x : ℝ, C.charpoly.eval x ≠ 0 := fun x hxr ↦ him <| by
    rw [hCchar, hWchar] at hxr
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, Complex.sq_norm,
      Complex.normSq_apply] at hxr
    nlinarith [sq_nonneg (x - z.re), sq_nonneg z.im]
  have hCs : (C.map (algebraMap ℝ ℂ)).charpoly.roots = s 0 := by
    rw [hz, charpoly_map, hCchar, hWchar, map_ofReal_quadratic_eq_mul_star,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    simp [Multiset.insert_eq_cons]
  exact exists_orthogonal_isRealSchurForm_step A U.property hB hAprod (.inr ⟨rfl, hCno⟩) hsum hCs
    (ih D)

private theorem exists_orthogonal_isRealSchurForm_fin {k : ℕ} :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin k → Multiset ℂ),
      (∀ j, (∃ r : ℝ, s j = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s j = {z, star z}) →
      ∑ j, s j = (A.map (algebraMap ℝ ℂ)).charpoly.roots →
      ∃ Q ∈ orthogonalGroup (Fin n) ℝ, ∃ b : Fin n → Fin k,
        IsRealSchurForm (Qᵀ * A * Q) b ∧
          ∀ j, (((Qᵀ * A * Q).toSquareBlock b j).map (algebraMap ℝ ℂ)).charpoly.roots = s j := by
  induction k with
  | zero =>
    intro n A s _ hsum
    have hn : n = 0 := by
      have hcard := congrArg Multiset.card hsum
      rw [Finset.univ_eq_empty, Finset.sum_empty, Multiset.card_zero,
        IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin] at hcard
      exact hcard.symm
    subst hn
    exact ⟨1, one_mem _, Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩,
      fun j ↦ j.elim0⟩
  | succ k ih =>
    intro n A s hs hsum
    have hcard_sum : (∑ j, s j).card = n := by
      rw [hsum, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
    rcases hs 0 with ⟨x, hx⟩ | ⟨z, him, hz⟩
    · have hn1 : 1 ≤ n := by
        rw [← hcard_sum, Fin.sum_univ_succ, Multiset.card_add, hx, Multiset.card_singleton]; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
      exact exists_orthogonal_real_block A hx hsum fun D ↦ ih D _ (fun j ↦ hs j.succ)
    · have hn2 : 2 ≤ n := by
        rw [← hcard_sum, Fin.sum_univ_succ, Multiset.card_add, hz, Multiset.card_pair]; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
      exact exists_orthogonal_nonreal_block A him hz hsum fun D ↦ ih D _ (fun j ↦ hs j.succ)

/-- **Ordered real Schur form.** A real matrix `A` is orthogonally similar to a real Schur form
whose diagonal blocks have complex spectra `s a` in the prescribed order of `α` exactly when
each `s a` is either a single real number or a pair of nonreal complex conjugates and their sum
equals the complex spectrum of `A` with multiplicity. -/
theorem exists_orthogonal_isRealSchurForm_iff {ι α : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype α] [LinearOrder α] (A : Matrix ι ι ℝ) (s : α → Multiset ℂ) :
    (∃ Q ∈ orthogonalGroup ι ℝ, ∃ b : ι → α,
      IsRealSchurForm (Qᵀ * A * Q) b ∧
        ∀ a, (((Qᵀ * A * Q).toSquareBlock b a).map (algebraMap ℝ ℂ)).charpoly.roots = s a) ↔
    (∀ a, (∃ r : ℝ, s a = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s a = {z, star z}) ∧
      ∑ a, s a = (A.map (algebraMap ℝ ℂ)).charpoly.roots := by
  constructor
  · rintro ⟨Q, hQ, b, hT, hs⟩
    refine ⟨fun a ↦ ?_, ?_⟩
    · rw [← hs a]
      exact hT.roots_toSquareBlock a
    · have hconj : (Qᵀ * A * Q).charpoly = A.charpoly := by
        simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
          charpoly_unitary_conj A ⟨Q, hQ⟩
      simp_rw [← hs]
      rw [hT.sum_roots_toSquareBlock, charpoly_map, hconj, ← charpoly_map]
  · rintro ⟨hs, hsum⟩
    let eι := Fintype.orderIsoFinOfCardEq ι rfl
    let eα := Fintype.orderIsoFinOfCardEq α rfl
    have hAmap : ((A.submatrix eι eι).map (algebraMap ℝ ℂ)).charpoly =
        (A.map (algebraMap ℝ ℂ)).charpoly := by
      have hsub : A.submatrix eι eι = reindex eι.symm.toEquiv eι.symm.toEquiv A := rfl
      rw [charpoly_map, charpoly_map, hsub, charpoly_reindex]
    obtain ⟨Q, hQ, b, hschur, hroots⟩ := exists_orthogonal_isRealSchurForm_fin (A.submatrix eι eι)
      (s ∘ eα) (fun j ↦ hs (eα j))
      (by rw [hAmap, ← hsum]; exact Fintype.sum_equiv eα.toEquiv _ _ (fun _ ↦ rfl))
    let Q' : Matrix ι ι ℝ := Q.submatrix eι.symm eι.symm
    have hQ' : Q' ∈ orthogonalGroup ι ℝ := submatrix_equiv_mem_unitary.mpr hQ
    have hconj : Q'ᵀ * A * Q' = (Qᵀ * A.submatrix eι eι * Q).submatrix eι.symm eι.symm := by
      simp only [Q', transpose_submatrix]
      rw [← submatrix_mul_equiv _ _ _ eι.symm.toEquiv _,
        ← submatrix_mul_equiv _ _ _ eι.symm.toEquiv _, submatrix_submatrix]
      congr 2; ext i j; simp
    refine ⟨Q', hQ', eα ∘ b ∘ eι.symm, hconj ▸ hschur.submatrix_orderIso eι.symm eα, fun a ↦ ?_⟩
    have hchar : (((Qᵀ * A.submatrix eι eι * Q).submatrix eι.symm eι.symm).toSquareBlock
        (eα ∘ b ∘ eι.symm) a).charpoly =
        ((Qᵀ * A.submatrix eι eι * Q).toSquareBlock b (eα.symm a)).charpoly :=
      charpoly_toSquareBlock_submatrix _ b eι.symm.toEquiv eα.toEquiv a
    rw [hconj, charpoly_map, hchar, ← charpoly_map, hroots (eα.symm a), Function.comp_apply,
      eα.apply_symm_apply]

/-- **Real Schur form.** Every real square matrix is orthogonally similar to a real Schur form. -/
theorem exists_orthogonal_isRealSchurForm {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) :
    ∃ (k : ℕ), ∃ Q ∈ orthogonalGroup ι ℝ, ∃ b : ι → Fin k, IsRealSchurForm (Qᵀ * A * Q) b := by
  obtain ⟨k, s, hs, hsum⟩ := Polynomial.exists_sum_eq_roots_map_ofReal A.charpoly
  rw [← charpoly_map] at hsum
  obtain ⟨Q, hQ, b, hschur, -⟩ := (exists_orthogonal_isRealSchurForm_iff A s).mpr ⟨hs, hsum⟩
  exact ⟨k, Q, hQ, b, hschur⟩

end Matrix
