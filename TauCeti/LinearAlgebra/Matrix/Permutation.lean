/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Permutation matrices: multiplication, basis action, nonnegative sums, and an indicator

Multiplying a matrix on the left by `Matrix.permMatrixHom σ` permutes its rows by `σ.symm`, and
multiplying on the right permutes its columns by `σ`; so a square matrix commutes with a
permutation matrix exactly when relabelling its rows and columns by the permutation fixes it. In
the standard basis `Finsupp.basisSingleOne`, `Matrix.permMatrixHom σ` is the matrix of the
permutation endomorphism `Finsupp.lmapDomain R R σ`. Over a nontrivial coefficient ring, the
permutation matrix determines the permutation.

Each permutation's weight bounds the entries on its diagonal in a nonnegative weighted
sum of permutation matrices. This lets support arguments recover a whole permutation
diagonal from a positive weight. A positively weighted combination of permutations, each
lying in the support of a matrix `K` and together covering it, has the zero pattern of `K`.

The permutation-matrix indicator `Matrix.permIndicator` is a polynomial in the entries of a
square matrix that, at a `0`/`1` matrix, is `1` at the permutation matrices and `0` elsewhere,
one row or column at a time by `Finset.sum_ite_mul_prod_erase_one_sub_ite`. Multiplying
by it turns a sum over the `0`/`1` matrices into a sum over the permutations, as in the witnesses
of Valiant's class `VNP` that sum over permutations.

## Main results

* `Equiv.Perm.permMatrix_nonneg`: every entry of a permutation matrix is nonnegative.
* `Equiv.Perm.permMatrix_injective`, `Equiv.Perm.permMatrix_inj`: over a nontrivial coefficient
  ring, a permutation is determined by its permutation matrix.
* `Matrix.permMatrixHom_mul`, `Matrix.permMatrixHom_mul_apply`: multiplying on the left by
  `permMatrixHom σ` permutes rows by `σ.symm`.
* `Matrix.mul_permMatrixHom`, `Matrix.mul_permMatrixHom_apply`: multiplying on the right by
  `permMatrixHom σ` permutes columns by `σ`.
* `Matrix.diagonal_mul_permMatrix`: moving a diagonal matrix past a permutation matrix relabels
  its diagonal entries.
* `Matrix.commute_permMatrix_iff`: a square matrix commutes with the permutation matrix of `σ`
  exactly when relabelling its rows and columns by `σ` leaves it unchanged.
* `LinearMap.toMatrix_basisSingleOne_lmapDomain`: in `Finsupp.basisSingleOne`, the matrix of
  `Finsupp.lmapDomain R R σ` is `Matrix.permMatrixHom σ`.
* `Matrix.weight_le_sum_permMatrix`: a nonnegative weighted sum of permutation matrices has entries
  on each included diagonal at least as large as that permutation's weight.
* `Matrix.sum_smul_permMatrix_apply_eq_zero_iff`: a positively weighted sum of permutations
  covering the support of `K` has the zero pattern of `K`.
* `Matrix.permIndicator`: the permutation-matrix indicator of a square matrix;
  `Matrix.permIndicator_of_ite_mem` evaluates it at the indicator matrix of a set of positions.
* `Matrix.permIndicator_permMatrix`: the indicator is `1` at a permutation matrix.
* `Matrix.sum_permIndicator_mul`: weighting a sum over the `0`/`1` matrices by the indicator keeps
  only the permutation matrices.
-/

public section

namespace Equiv.Perm

/-- Every entry of a permutation matrix is nonnegative. -/
theorem permMatrix_nonneg {n R : Type*} [DecidableEq n]
    [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (σ : Equiv.Perm n) (i j : n) :
    0 ≤ σ.permMatrix R i j := by
  simp only [PEquiv.toMatrix_toPEquiv_apply]
  exact (Pi.single_nonneg (α := fun _ : n ↦ R)).2 zero_le_one _

/-- Over a nontrivial coefficient ring, a permutation is determined by its permutation
matrix. -/
theorem permMatrix_injective {n R : Type*} [DecidableEq n] [MulZeroOneClass R] [Nontrivial R] :
    Function.Injective fun σ : Equiv.Perm n ↦ σ.permMatrix R := fun σ τ h ↦
  Equiv.ext fun x ↦ Option.some_injective _ <| by
    simpa only [Equiv.toPEquiv_apply] using PEquiv.ext_iff.mp (PEquiv.toMatrix_injective h) x

/-- Over a nontrivial coefficient ring, two permutations have the same permutation matrix
exactly when they are equal. -/
@[simp]
theorem permMatrix_inj {n R : Type*} [DecidableEq n] [MulZeroOneClass R] [Nontrivial R]
    {σ τ : Equiv.Perm n} : σ.permMatrix R = τ.permMatrix R ↔ σ = τ :=
  permMatrix_injective.eq_iff

end Equiv.Perm

namespace Matrix

/-- Multiplying a matrix on the left by `permMatrixHom σ` permutes its rows by `σ.symm`. -/
theorem permMatrixHom_mul {m k R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (M : Matrix m k R) :
    permMatrixHom (R := R) σ * M = M.submatrix σ.symm id := by
  rw [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.inv_def]

/-- Entrywise form of `Matrix.permMatrixHom_mul`:
`(permMatrixHom σ * M) i j = M (σ.symm i) j`. -/
theorem permMatrixHom_mul_apply {m k R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (M : Matrix m k R) (i : m) (j : k) :
    (permMatrixHom (R := R) σ * M) i j = M (σ.symm i) j := by
  rw [permMatrixHom_mul, submatrix_apply, id]

/-- Multiplying a matrix on the right by `permMatrixHom σ` permutes its columns by `σ`. -/
theorem mul_permMatrixHom {l m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix l m R) (σ : Equiv.Perm m) :
    M * permMatrixHom (R := R) σ = M.submatrix id σ := by
  rw [permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Equiv.Perm.inv_def,
    Equiv.symm_symm]

/-- Entrywise form of `Matrix.mul_permMatrixHom`: `(M * permMatrixHom σ) i j = M i (σ j)`. -/
theorem mul_permMatrixHom_apply {l m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (M : Matrix l m R) (σ : Equiv.Perm m) (i : l) (j : m) :
    (M * permMatrixHom (R := R) σ) i j = M i (σ j) := by
  rw [mul_permMatrixHom, submatrix_apply, id]

/-- Moving a diagonal matrix past the permutation matrix of `σ` relabels its diagonal entries by
`σ.symm`. -/
theorem diagonal_mul_permMatrix {m R : Type*} [Fintype m] [DecidableEq m] [NonAssocSemiring R]
    (σ : Equiv.Perm m) (x : m → R) :
    diagonal x * σ.permMatrix R = σ.permMatrix R * diagonal (x ∘ σ.symm) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Function.comp_apply]
  split_ifs with h
  · subst h
    simp
  · simp

/-- A matrix commutes with the permutation matrix of `σ` exactly when relabelling its rows and
columns by `σ` leaves it unchanged. -/
theorem commute_permMatrix_iff {α R : Type*} [Fintype α] [DecidableEq α] [NonAssocSemiring R]
    (σ : Equiv.Perm α) (M : Matrix α α R) :
    Commute (σ.permMatrix R) M ↔ M.submatrix σ σ = M := by
  rw [Commute, SemiconjBy, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  constructor <;> intro h <;> ext i j
  · simpa using congrFun (congrFun h i) (σ j)
  · simpa using congrFun (congrFun h i) (σ.symm j)

end Matrix

namespace LinearMap

/-- In the standard basis `Finsupp.basisSingleOne`, the matrix of the permutation endomorphism
`Finsupp.lmapDomain R R σ` is `Matrix.permMatrixHom σ`. -/
theorem toMatrix_basisSingleOne_lmapDomain {n R : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] (σ : Equiv.Perm n) :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (Finsupp.lmapDomain R R σ) = Matrix.permMatrixHom (R := R) σ := by
  ext p q
  simp [LinearMap.toMatrix_apply, Finsupp.single_apply, Matrix.permMatrixHom_apply,
    PEquiv.toMatrix_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]

end LinearMap

namespace Matrix

variable {n R : Type*} [DecidableEq n]
  [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- A nonnegative weighted sum of permutation matrices has entries on each included
permutation diagonal at least as large as that permutation's weight. -/
theorem weight_le_sum_permMatrix (s : Finset (Equiv.Perm n)) (w : Equiv.Perm n → R)
    (hw : ∀ τ ∈ s, 0 ≤ w τ) {σ : Equiv.Perm n} (hσ : σ ∈ s) (k : n) :
    w σ ≤ (∑ τ ∈ s, w τ • τ.permMatrix R) k (σ k) := by
  simpa [Matrix.sum_apply, smul_apply, smul_eq_mul, PEquiv.toMatrix_toPEquiv_apply] using
    (Finset.single_le_sum (f := fun τ ↦ w τ * τ.permMatrix R k (σ k))
      (fun τ hτ ↦ mul_nonneg (hw τ hτ) (τ.permMatrix_nonneg k (σ k))) hσ)

end Matrix

namespace Matrix

/-- A combination of permutation matrices over a set `s` of permutations with positive weights
`w`, each of which stays inside the support of `K` and which together cover the support, has the
zero pattern of `K`. -/
theorem sum_smul_permMatrix_apply_eq_zero_iff {n α R : Type*} [DecidableEq n] [Zero α]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] {K : Matrix n n α}
    {s : Finset (Equiv.Perm n)} {w : Equiv.Perm n → R} (hw : ∀ σ ∈ s, 0 < w σ)
    (hsub : ∀ σ ∈ s, ∀ k, K k (σ k) ≠ 0) (hcover : ∀ i j, K i j ≠ 0 → ∃ σ ∈ s, σ i = j)
    (i j : n) :
    (∑ σ ∈ s, w σ • σ.permMatrix R) i j = 0 ↔ K i j = 0 := by
  constructor
  · intro hzero
    by_contra hij
    obtain ⟨σ, hσmem, hσij⟩ := hcover i j hij
    have hle : w σ ≤ (∑ σ ∈ s, w σ • σ.permMatrix R) i j := by
      simpa only [hσij] using
        weight_le_sum_permMatrix s w (fun τ hτ ↦ (hw τ hτ).le) hσmem i
    exact ((hw σ hσmem).trans_le hle).ne' hzero
  · intro hij
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro σ hσ
    have hσij : σ i ≠ j := by
      intro heq
      exact hsub σ hσ i (heq ▸ hij)
    simp only [PEquiv.toMatrix_toPEquiv_apply]
    simp [hσij]

end Matrix

namespace Matrix

open Equiv Finset

section PermIndicator

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]

/-- The permutation-matrix indicator of a square matrix `M`: the product over the rows `a` of
`∑_t M a t ∏_{u ≠ t} (1 - M a u)` times the same product over the columns. At a `0`/`1` matrix it
is `1` exactly when every row and every column has a single `1`, that is, at a permutation matrix
(`Matrix.permIndicator_of_ite_mem`). -/
def permIndicator (M : Matrix ι ι A) : A :=
  (∏ a, ∑ t, M a t * ∏ u ∈ univ.erase t, (1 - M a u)) *
    ∏ t, ∑ a, M a t * ∏ b ∈ univ.erase a, (1 - M b t)

theorem permIndicator_apply (M : Matrix ι ι A) :
    M.permIndicator = (∏ a, ∑ t, M a t * ∏ u ∈ univ.erase t, (1 - M a u)) *
      ∏ t, ∑ a, M a t * ∏ b ∈ univ.erase a, (1 - M b t) :=
  (rfl)

/-- A ring homomorphism commutes with the permutation-matrix indicator. -/
theorem _root_.RingHom.map_permIndicator {B F : Type*} [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (M : Matrix ι ι A) :
    f M.permIndicator = (M.map f).permIndicator := by
  simp [permIndicator_apply, map_prod, map_sum]

/-- At the indicator matrix of `T ⊆ ι × ι`, `Matrix.permIndicator` is `1` when `T` is the graph
`{(τ t, t)}` of a permutation `τ`, and `0` otherwise. -/
theorem permIndicator_of_ite_mem (T : Finset (ι × ι)) :
    (of fun a t ↦ if (a, t) ∈ T then (1 : A) else 0).permIndicator =
      if ∃ τ : Perm ι, ∀ a t, (a, t) ∈ T ↔ a = τ t then 1 else 0 := by
  have hrow := fun a ↦ univ.sum_ite_mul_prod_erase_one_sub_ite (R := A) fun t ↦ (a, t) ∈ T
  have hcol := fun t ↦ univ.sum_ite_mul_prod_erase_one_sub_ite (R := A) fun a ↦ (a, t) ∈ T
  rw [permIndicator_apply]
  simp only [of_apply, hrow, hcol, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one, card_eq_one]
  refine if_congr ⟨fun ⟨hr, hc⟩ ↦ ?_, fun ⟨τ, hτ⟩ ↦ ⟨fun a ↦ ⟨τ⁻¹ a, ?_⟩, fun t ↦ ⟨τ t, ?_⟩⟩⟩
    rfl rfl
  · choose f hf using hc
    have hmem : ∀ a t, (a, t) ∈ T ↔ a = f t := fun a t ↦ by
      simpa using congrArg (a ∈ ·) (hf t)
    have hinj : Function.Injective f := fun t₁ t₂ h ↦ by
      obtain ⟨u, hu⟩ := hr (f t₁)
      have h₁ : t₁ ∈ ({t | (f t₁, t) ∈ T} : Finset ι) := by simp [hmem]
      have h₂ : t₂ ∈ ({t | (f t₁, t) ∈ T} : Finset ι) := by simp [hmem, h]
      rw [hu, mem_singleton] at h₁ h₂
      rw [h₁, h₂]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun a t ↦ by
      simp [hmem]⟩
  · ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hτ, Perm.inv_def]
    exact ⟨fun h ↦ by rw [h, symm_apply_apply], fun h ↦ by rw [h, apply_symm_apply]⟩
  · ext a
    simp [hτ]

/-- The permutation-matrix indicator is `1` at a permutation matrix. -/
@[simp]
theorem permIndicator_permMatrix (σ : Perm ι) : (σ.permMatrix A).permIndicator = 1 := by
  have h : σ.permMatrix A = of fun a t ↦ if (a, t) ∈ ({p | σ p.1 = p.2} : Finset (ι × ι)) then
      (1 : A) else 0 := ext fun a t ↦ by simp [PEquiv.toMatrix_apply]
  rw [h, permIndicator_of_ite_mem, ite_eq_left_iff]
  exact fun hn ↦ absurd ⟨σ⁻¹, fun a t ↦ by simp [Perm.inv_def, eq_symm_apply]⟩ hn

/-- Summing `permIndicator · G` over the `0`/`1` matrices keeps exactly the permutation
matrices: the sum is that of `G` at the permutation matrices `τ.permMatrix A`. -/
theorem sum_permIndicator_mul (G : Matrix ι ι A → A) :
    ∑ T : Finset (ι × ι), (of fun a t ↦ if (a, t) ∈ T then (1 : A) else 0).permIndicator *
        G (of fun a t ↦ if (a, t) ∈ T then 1 else 0) =
      ∑ τ : Perm ι, G (τ.permMatrix A) := by
  let graph : Perm ι → Finset (ι × ι) := fun τ ↦ {p | p.1 = τ p.2}
  have hgraph : ∀ T : Finset (ι × ι),
      (∃ τ : Perm ι, ∀ a t, (a, t) ∈ T ↔ a = τ t) ↔ T ∈ univ.image graph := fun T ↦ by
    simp only [mem_image, mem_univ, true_and]
    refine exists_congr fun τ ↦ ⟨fun h ↦ ?_, fun h a t ↦ ?_⟩
    · ext ⟨a, t⟩
      simp [graph, h]
    · simp [← h, graph]
  have hinj : Function.Injective graph := fun τ₁ τ₂ h ↦ by
    ext t
    have hmem : (τ₁ t, t) ∈ graph τ₂ := by
      rw [← h]
      simp [graph]
    simpa [graph] using hmem
  simp only [permIndicator_of_ite_mem, hgraph, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_image fun τ₁ _ τ₂ _ h ↦ hinj h,
    ← Equiv.sum_comp (Equiv.inv (Perm ι))]
  refine sum_congr rfl fun τ _ ↦ congrArg G (ext fun a t ↦ ?_)
  simp [graph, PEquiv.toMatrix_apply, eq_symm_apply]

end PermIndicator

end Matrix
