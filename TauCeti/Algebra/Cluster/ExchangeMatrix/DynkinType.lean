/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Bipartite
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Components
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import Mathlib.Data.Multiset.Basic

import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.FiniteType
import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
import TauCeti.Data.Fintype.Fiber
import TauCeti.Data.Multiset.Fintype
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Determinant
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.RootLength
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Dynkin-type classification of finite-type exchange matrices

Every connected finite-type skew-symmetrizable integer matrix `B` determines a unique valid
`TauCeti.DynkinType` `t` such that some matrix in the mutation class of `B` has Cartan companion
equal (after simultaneous relabelling) to `t.cartanMatrixᵀ`. Here `t.cartanMatrix` uses the
Bourbaki `(αᵢ, αⱼ^∨)` convention, whereas Fomin–Zelevinsky's Cartan companion convention is its
transpose `t.cartanMatrixᵀ`. Determinant and root-length comparison along acyclic Cartan companions
distinguishes `Bₙ` from `Cₙ` (`n ≥ 3`) as well as `Aₙ`, `Dₙ`, and `Eₙ`.

Conversely, every valid `DynkinType` is realized by a bipartite connected finite-type exchange
matrix with Cartan companion `t.cartanMatrixᵀ`. Thus two connected finite-type skew-symmetrizable
matrices have equivalent mutation classes up to simultaneous relabelling if and only if they share
the same Dynkin type.

For general finite-type skew-symmetrizable matrices, decomposition along connected components
assigns a multiset of valid Dynkin types whose mutation classes agree up to simultaneous relabelling
if and only if their Dynkin-type multisets agree.

## Main definitions

* `TauCeti.DynkinType.toSymmetrizableDatumTranspose`: packages `t.cartanMatrixᵀ` with the root
  length vector `t.rootLength` as a `TauCeti.SymmetrizableDatum`.
* `Matrix.IsSkewSymmetrizer.dynkinTypeOfConnected`: the unique valid `DynkinType` of a connected
  finite-type skew-symmetrizable mutation class.
* `Matrix.IsSkewSymmetrizer.dynkinTypeMultiset`: the multiset of Dynkin types of the connected
  components of a finite-type skew-symmetrizable matrix.
* `TauCeti.ExchangeMatrix.dynkinTypeOfConnected` and `TauCeti.ExchangeMatrix.dynkinTypeMultiset`:
  bundled square exchange-matrix versions.

## Main results

* `TauCeti.DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose`: every valid `DynkinType`
  is realized by a bipartite connected finite-type exchange matrix.
* `Matrix.IsSkewSymmetrizer.existsUnique_dynkinType_of_connected`: existence and uniqueness of the
  Dynkin type in the transpose convention `t.cartanMatrixᵀ`.
* `Matrix.IsSkewSymmetrizer.exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq`:
  connected finite-type mutation classes agree up to relabelling iff their Dynkin types agree.
* `Matrix.IsSkewSymmetrizer.exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq`:
  general finite-type mutation classes agree up to relabelling iff their Dynkin-type multisets
  agree.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §§1, 7, and 9.
-/

public section

open scoped _root_.Matrix

namespace TauCeti

private theorem diagramGraph_transpose {I : Type*} (A : Matrix I I ℤ) :
    diagramGraph Aᵀ = diagramGraph A := by
  ext i j
  simp only [diagramGraph_adj, Matrix.transpose_apply]
  exact and_congr Iff.rfl and_comm

private theorem finite_connectedComponent {K : Type*} [Finite K] (G : SimpleGraph K) :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk Quot.exists_rep

private theorem matrixMutationWord_submatrix_equiv' {K₁ K₂ : Type*}
    [DecidableEq K₁] [DecidableEq K₂] (e : K₁ ≃ K₂) (B : Matrix K₂ K₂ ℤ) (w : List K₁) :
    matrixMutationWord (Function.Embedding.refl K₁) (B.submatrix e e) w =
      (matrixMutationWord (Function.Embedding.refl K₂) B (w.map e)).submatrix e e := by
  have h := matrixMutationWord_submatrix (row := Function.Embedding.refl K₂)
    (row' := Function.Embedding.refl K₁) e.injective (fun _ ↦ rfl) B w
  simp only [Function.Embedding.refl_apply] at h
  exact h

private theorem matrixMutationWord_submatrix_equiv {K₁ K₂ : Type*}
    [DecidableEq K₁] [DecidableEq K₂] (e : K₁ ≃ K₂) (B : Matrix K₂ K₂ ℤ) (w : List K₂) :
    matrixMutationWord (Function.Embedding.refl K₁) (B.submatrix e e) (w.map e.symm) =
      (matrixMutationWord (Function.Embedding.refl K₂) B w).submatrix e e := by
  rw [matrixMutationWord_submatrix_equiv' e B (w.map e.symm)]
  simp [List.map_map, Function.comp_def]

private theorem isSkewSymmetrizer_comp_of_cartanCompanion_eq_transpose {K : Type*}
    [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s)
    {t : DynkinType} (e : K ≃ Fin t.rank)
    (hcomp : ∀ i j, B.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j)) :
    B.IsSkewSymmetrizer (fun i ↦ t.rootLength (e i)) where
  pos i := t.rootLength_pos (e i)
  mul_apply i j := by
    by_cases hij : i = j
    · subst j; simp [h.apply_self]
    have habs : t.rootLength (e i) * |B i j| = t.rootLength (e j) * |B j i| := by
      have h1 : B.cartanCompanion i j = -|B i j| := B.cartanCompanion_apply_of_ne hij
      have h2 : B.cartanCompanion j i = -|B j i| := B.cartanCompanion_apply_of_ne (Ne.symm hij)
      rw [hcomp i j, Matrix.transpose_apply] at h1
      rw [hcomp j i, Matrix.transpose_apply] at h2
      have hm := t.cartanMatrix_mul_rootLength (e j) (e i)
      rw [h1, h2] at hm
      linarith
    rcases lt_trichotomy (B i j) 0 with hneg | hzero | hpos
    · have hji_pos : 0 < B j i := by
        have hmul := h.mul_apply i j; have hsi := h.pos i; have hsj := h.pos j; nlinarith
      rw [abs_of_neg hneg, abs_of_pos hji_pos] at habs
      linarith
    · simp [hzero, h.apply_eq_zero_iff.mp hzero]
    · have hji_neg : B j i < 0 := by
        have hmul := h.mul_apply i j; have hsi := h.pos i; have hsj := h.pos j; nlinarith
      rw [abs_of_pos hpos, abs_of_neg hji_neg] at habs
      linarith

namespace DynkinType

section Realization

/-- Package the transposed Cartan matrix `t.cartanMatrixᵀ` with the root length vector
`t.rootLength` as a `TauCeti.SymmetrizableDatum`. -/
def toSymmetrizableDatumTranspose (t : DynkinType) :
    SymmetrizableDatum (Fin t.rank) where
  cartan := t.cartanMatrixᵀ
  diag i := by simp
  offDiag_nonpos _ _ hij := t.cartanMatrix_apply_le_zero_of_ne hij.symm
  zero_comm i j := by
    simpa only [Matrix.transpose_apply] using (t.cartanMatrix_apply_eq_zero_iff_symm j i)
  symmetrizer i := (t.rootLength i).toNat
  symmetrizer_pos i := Int.pos_iff_toNat_pos.mp (t.rootLength_pos i)
  symmetrizes i j := by
    rw [Int.toNat_of_nonneg (t.rootLength_pos i).le, Int.toNat_of_nonneg (t.rootLength_pos j).le]
    simpa only [Matrix.transpose_apply, mul_comm] using t.cartanMatrix_mul_rootLength j i

@[simp]
theorem toSymmetrizableDatumTranspose_cartan (t : DynkinType) :
    t.toSymmetrizableDatumTranspose.cartan = t.cartanMatrixᵀ := (rfl)

/-- **Realization of every valid Dynkin type.** Each `t : DynkinType` with `t.Valid` admits a
bipartite connected finite-type exchange matrix whose Cartan companion is `t.cartanMatrixᵀ`. -/
theorem exists_exchangeMatrix_cartanCompanion_eq_transpose (t : DynkinType) (ht : t.Valid) :
    ∃ B : ExchangeMatrix (Function.Embedding.refl (Fin t.rank)),
      B.matrix.cartanCompanion = t.cartanMatrixᵀ ∧
        B.matrix.IsBipartite ∧
        TauCeti.IsFiniteType B.matrix.cartanCompanion ∧
        (diagramGraph B.matrix.cartanCompanion).Connected := by
  have hft : TauCeti.IsFiniteType t.cartanMatrixᵀ := t.isFiniteType_cartanMatrix.transpose
  have hcol : (diagramGraph t.toSymmetrizableDatumTranspose.cartan).Coloring Bool :=
    hft.isAcyclic_diagramGraph.colorable_two.toColoring (α := Bool) (by simp)
  refine ⟨t.toSymmetrizableDatumTranspose.bipartiteExchangeMatrix hcol,
    by simp, by simp, by simpa using hft, ?_⟩
  simp only [SymmetrizableDatum.bipartiteExchangeMatrix_matrix,
    SymmetrizableDatum.cartanCompanion_bipartiteMatrix, toSymmetrizableDatumTranspose_cartan,
    diagramGraph_transpose]
  exact connected_diagramGraph_cartanMatrix ht

end Realization

end DynkinType

end TauCeti

namespace Matrix.IsSkewSymmetrizer

section ConnectedClassification

open TauCeti

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
  {B : Matrix K K ℤ} {s : K → ℤ} {B₁ : Matrix K₁ K₁ ℤ} {s₁ : K₁ → ℤ}
  {B₂ : Matrix K₂ K₂ ℤ} {s₂ : K₂ → ℤ}

private theorem scalar_mul_of_cartanCompanion_eq_transpose
    (h : B.IsSkewSymmetrizer s) (hconn : (diagramGraph B.cartanCompanion).Connected)
    {t : DynkinType} {w : List K} (e : K ≃ Fin t.rank)
    (hw : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
        t.cartanMatrixᵀ (e i) (e j)) :
    ∃ q : ℚ, 0 < q ∧ ∀ i, (t.rootLength (e i) : ℚ) = q * (s i : ℚ) := by
  let M := matrixMutationWord (Function.Embedding.refl K) B w
  have hm : M.IsSkewSymmetrizer s := h.matrixMutationWord w
  have hl := isSkewSymmetrizer_comp_of_cartanCompanion_eq_transpose hm e hw
  obtain ⟨c, hc_pos, hc⟩ := hm.exists_pos_and_intCast_eq_connectedComponentMk_mul hl
  have hconnM : (diagramGraph M.cartanCompanion).Connected :=
    (h.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w).mpr hconn
  obtain ⟨i₀⟩ := hconn.nonempty
  refine ⟨c ((SimpleGraph.fromRel fun a b ↦ M a b ≠ 0).connectedComponentMk i₀), hc_pos _,
    fun i ↦ ?_⟩
  have hrel := hm.diagramGraph_cartanCompanion_eq_fromRel ▸ hconnM
  have hmk := SimpleGraph.ConnectedComponent.eq.mpr (hrel.preconnected i i₀)
  simpa [hmk] using hc i

private theorem rootLength_comp_eq_of_cartanCompanion_eq_transpose
    (h : B.IsSkewSymmetrizer s) (hconn : (diagramGraph B.cartanCompanion).Connected)
    {t₁ t₂ : DynkinType} (ht₁ : t₁.Valid) (ht₂ : t₂.Valid)
    {w₁ w₂ : List K} (e₁ : K ≃ Fin t₁.rank) (e₂ : K ≃ Fin t₂.rank)
    (hw₁ : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K) B w₁).cartanCompanion i j =
        t₁.cartanMatrixᵀ (e₁ i) (e₁ j))
    (hw₂ : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K) B w₂).cartanCompanion i j =
        t₂.cartanMatrixᵀ (e₂ i) (e₂ j)) :
    ∀ i, t₁.rootLength (e₁ i) = t₂.rootLength (e₂ i) := by
  obtain ⟨q₁, _, hq₁⟩ := scalar_mul_of_cartanCompanion_eq_transpose h hconn e₁ hw₁
  obtain ⟨q₂, _, hq₂⟩ := scalar_mul_of_cartanCompanion_eq_transpose h hconn e₂ hw₂
  obtain ⟨a₁, ha₁⟩ := DynkinType.exists_rootLength_eq_one ht₁
  obtain ⟨a₂, ha₂⟩ := DynkinType.exists_rootLength_eq_one ht₂
  have hq₁₂ : q₁ ≤ q₂ := by
    have h1 : (1 : ℚ) ≤ (t₂.rootLength (e₂ (e₁.symm a₁)) : ℚ) := by
      exact_mod_cast t₂.rootLength_pos (e₂ (e₁.symm a₁))
    have hmul : q₁ * (s (e₁.symm a₁) : ℚ) ≤ q₂ * (s (e₁.symm a₁) : ℚ) := by
      rw [← hq₁, ← hq₂, e₁.apply_symm_apply, ha₁]; simpa using h1
    exact (mul_le_mul_iff_left₀ (Int.cast_pos.mpr (h.pos (e₁.symm a₁)) : (0 : ℚ) < _)).mp hmul
  have hq₂₁ : q₂ ≤ q₁ := by
    have h2 : (1 : ℚ) ≤ (t₁.rootLength (e₁ (e₂.symm a₂)) : ℚ) := by
      exact_mod_cast t₁.rootLength_pos (e₁ (e₂.symm a₂))
    have hmul : q₂ * (s (e₂.symm a₂) : ℚ) ≤ q₁ * (s (e₂.symm a₂) : ℚ) := by
      rw [← hq₁, ← hq₂, e₂.apply_symm_apply, ha₂]; simpa using h2
    exact (mul_le_mul_iff_left₀ (Int.cast_pos.mpr (h.pos (e₂.symm a₂)) : (0 : ℚ) < _)).mp hmul
  intro i
  exact Int.cast_injective (α := ℚ) (by rw [hq₁ i, hq₂ i, le_antisymm hq₁₂ hq₂₁])

private theorem eq_of_cartanCompanion_eq_transpose_of_connected
    (h : B.IsSkewSymmetrizer s) (hconn : (diagramGraph B.cartanCompanion).Connected)
    {t₁ t₂ : DynkinType} (ht₁ : t₁.Valid) (ht₂ : t₂.Valid)
    {w₁ w₂ : List K} (e₁ : K ≃ Fin t₁.rank) (e₂ : K ≃ Fin t₂.rank)
    (hw₁ : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K) B w₁).cartanCompanion i j =
        t₁.cartanMatrixᵀ (e₁ i) (e₁ j))
    (hw₂ : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K) B w₂).cartanCompanion i j =
        t₂.cartanMatrixᵀ (e₂ i) (e₂ j)) :
    t₁ = t₂ := by
  have : Finite K := Finite.of_equiv (Fin t₁.rank) e₁.symm
  let _ := Fintype.ofFinite K
  let M₁ := matrixMutationWord (Function.Embedding.refl K) B w₁
  let M₂ := matrixMutationWord (Function.Embedding.refl K) B w₂
  have hM₁ : M₁.cartanCompanion = t₁.cartanMatrixᵀ.submatrix e₁ e₁ := by ext i j; exact hw₁ i j
  have hM₂ : M₂.cartanCompanion = t₂.cartanMatrixᵀ.submatrix e₂ e₂ := by ext i j; exact hw₂ i j
  have hft₁ : TauCeti.IsFiniteType M₁.cartanCompanion := by
    rw [hM₁]; exact t₁.isFiniteType_cartanMatrix.transpose.submatrix e₁.injective
  have hft₂ : TauCeti.IsFiniteType M₂.cartanCompanion := by
    rw [hM₂]; exact t₂.isFiniteType_cartanMatrix.transpose.submatrix e₂.injective
  have hM₂_word : matrixMutationWord (Function.Embedding.refl K) M₁ (w₁.reverse ++ w₂) = M₂ := by
    rw [matrixMutationWord_append]; simp [M₁, M₂]
  have hdet_eq := (h.matrixMutationWord w₁).det_cartanCompanion_matrixMutationWord_eq hft₁
    (w₁.reverse ++ w₂) (hM₂_word ▸ hft₂.isAcyclic_diagramGraph)
  rw [hM₂_word, hM₁, hM₂, Matrix.det_submatrix_equiv_self e₁,
    Matrix.det_submatrix_equiv_self e₂, Matrix.det_transpose, Matrix.det_transpose] at hdet_eq
  have hlen := rootLength_comp_eq_of_cartanCompanion_eq_transpose h hconn ht₁ ht₂ e₁ e₂ hw₁ hw₂
  refine DynkinType.eq_of_valid_of_det_eq_of_rootLength_eq ht₁ ht₂ (e₁.symm.trans e₂) hdet_eq.symm
    fun j ↦ ?_
  simpa using hlen (e₁.symm j)

/-- **Unique Dynkin type of a connected finite-type skew-symmetrizable matrix.**
Every connected finite-type mutation class has a unique valid `DynkinType` `t` whose transposed
Cartan matrix `t.cartanMatrixᵀ` appears as a Cartan companion in the mutation class. -/
theorem existsUnique_dynkinType_of_connected (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ∃! t : DynkinType, t.Valid ∧ ∃ (w : List K) (e : K ≃ Fin t.rank),
      ∀ i j, (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
        t.cartanMatrixᵀ (e i) (e j) := by
  obtain ⟨w, hw⟩ := hft
  have hconn_w : (diagramGraph
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanionᵀ).Connected := by
    rw [diagramGraph_transpose]
    exact (h.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w).mpr hconn
  obtain ⟨t, ⟨ht, e, he⟩, _⟩ := hw.transpose.existsUnique_dynkinType hconn_w
  refine ⟨t, ⟨ht, w, e, fun i j ↦ ?_⟩, ?_⟩
  · simpa [Matrix.transpose_apply] using he j i
  · rintro t' ⟨ht', w', e', he'⟩
    exact eq_of_cartanCompanion_eq_transpose_of_connected h hconn ht' ht e' e he' fun i j ↦ by
      simpa [Matrix.transpose_apply] using he j i

/-- The unique valid `DynkinType` attached to a connected finite-type skew-symmetrizable
mutation class. -/
noncomputable def dynkinTypeOfConnected (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    DynkinType :=
  (h.existsUnique_dynkinType_of_connected hconn hft).choose

/-- The Dynkin type of a connected finite-type mutation class is valid. -/
theorem valid_dynkinTypeOfConnected (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    (h.dynkinTypeOfConnected hconn hft).Valid :=
  (h.existsUnique_dynkinType_of_connected hconn hft).choose_spec.1.1

/-- Some matrix in the connected finite-type mutation class realizes the transposed Cartan matrix
of `h.dynkinTypeOfConnected hconn hft`. -/
theorem exists_matrixMutationWord_dynkinTypeOfConnected (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ∃ (w : List K) (e : K ≃ Fin (h.dynkinTypeOfConnected hconn hft).rank),
      ∀ i j, (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
        (h.dynkinTypeOfConnected hconn hft).cartanMatrixᵀ (e i) (e j) :=
  (h.existsUnique_dynkinType_of_connected hconn hft).choose_spec.1.2

/-- Uniqueness characterization of `dynkinTypeOfConnected`: any valid Dynkin type whose
transposed Cartan matrix appears as a Cartan companion in the mutation class equals
`h.dynkinTypeOfConnected hconn hft`. -/
theorem dynkinTypeOfConnected_eq_of_valid (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    {t : DynkinType} (ht : t.Valid) (w : List K) (e : K ≃ Fin t.rank)
    (he : ∀ i j, (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
      t.cartanMatrixᵀ (e i) (e j)) :
    h.dynkinTypeOfConnected hconn hft = t :=
  ((h.existsUnique_dynkinType_of_connected hconn hft).choose_spec.2 t ⟨ht, w, e, he⟩).symm

/-- `dynkinTypeOfConnected` is independent of the choice of skew-symmetrizer. -/
theorem dynkinTypeOfConnected_congr_symmetrizer {s' : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (h' : B.IsSkewSymmetrizer s')
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (hft' : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeOfConnected hconn hft = h'.dynkinTypeOfConnected hconn hft' := by
  obtain ⟨w, e, he⟩ := h'.exists_matrixMutationWord_dynkinTypeOfConnected hconn hft'
  exact h.dynkinTypeOfConnected_eq_of_valid hconn hft
    (h'.valid_dynkinTypeOfConnected hconn hft') w e he

/-- Mutating a connected finite-type exchange matrix preserves its Dynkin type. -/
@[simp]
theorem dynkinTypeOfConnected_matrixMutationWord (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (u : List K) :
    (h.matrixMutationWord u).dynkinTypeOfConnected
        ((h.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff u).mpr hconn)
        (by
          obtain ⟨w, hw⟩ := hft
          exact ⟨u.reverse ++ w, by simpa [matrixMutationWord_append] using hw⟩) =
      h.dynkinTypeOfConnected hconn hft := by
  obtain ⟨w, e, he⟩ := h.exists_matrixMutationWord_dynkinTypeOfConnected hconn hft
  refine (h.matrixMutationWord u).dynkinTypeOfConnected_eq_of_valid _ _
    (h.valid_dynkinTypeOfConnected hconn hft) (u.reverse ++ w) e fun i j ↦ ?_
  rw [matrixMutationWord_append, matrixMutationWord_matrixMutationWord_reverse]
  exact he i j

/-- Simultaneous relabelling along an equivalence preserves `dynkinTypeOfConnected`. -/
@[simp]
theorem dynkinTypeOfConnected_submatrix (e : K₁ ≃ K₂) (h : B₂.IsSkewSymmetrizer s₂)
    (hconn : (diagramGraph B₂.cartanCompanion).Connected)
    (hft : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (h.submatrix e).dynkinTypeOfConnected
        (by
          rw [cartanCompanion_submatrix _ e.injective, diagramGraph_submatrix e.injective]
          exact (SimpleGraph.Iso.comap e (diagramGraph B₂.cartanCompanion)).symm.connected_iff.mp
            hconn)
        (by
          obtain ⟨w, hw⟩ := hft
          refine ⟨w.map e.symm, ?_⟩
          rw [matrixMutationWord_submatrix_equiv e B₂ w, cartanCompanion_submatrix _ e.injective]
          exact hw.submatrix e.injective) =
      h.dynkinTypeOfConnected hconn hft := by
  obtain ⟨w, e₂, he₂⟩ := h.exists_matrixMutationWord_dynkinTypeOfConnected hconn hft
  refine (h.submatrix e).dynkinTypeOfConnected_eq_of_valid _ _
    (h.valid_dynkinTypeOfConnected hconn hft) (w.map e.symm) (e.trans e₂) fun i j ↦ ?_
  rw [matrixMutationWord_submatrix_equiv e B₂ w, cartanCompanion_submatrix _ e.injective,
    Matrix.submatrix_apply]
  exact he₂ (e i) (e j)

private theorem exists_equiv_matrixMutationWord_eq_of_dynkinType_eq
    (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    {t : DynkinType}
    {w₁ : List K₁} (e₁ : K₁ ≃ Fin t.rank)
    (hw₁ : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w₁).cartanCompanion i j =
        t.cartanMatrixᵀ (e₁ i) (e₁ j))
    {w₂ : List K₂} (e₂ : K₂ ≃ Fin t.rank)
    (hw₂ : ∀ i j,
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w₂).cartanCompanion i j =
        t.cartanMatrixᵀ (e₂ i) (e₂ j)) :
    ∃ (e : K₁ ≃ K₂) (w : List K₂),
      B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e := by
  let e : K₁ ≃ K₂ := e₁.trans e₂.symm
  let M₁ := matrixMutationWord (Function.Embedding.refl K₁) B₁ w₁
  let M₂ := (matrixMutationWord (Function.Embedding.refl K₂) B₂ w₂).submatrix e e
  have hcomp : M₁.cartanCompanion = M₂.cartanCompanion := by
    ext i j
    rw [hw₁ i j, cartanCompanion_submatrix _ e.injective, Matrix.submatrix_apply, hw₂ (e i) (e j)]
    simp [e]
  have hM₁_ft : TauCeti.IsFiniteType M₁.cartanCompanion := by
    have hm : M₁.cartanCompanion = t.cartanMatrixᵀ.submatrix e₁ e₁ := by ext i j; exact hw₁ i j
    rw [hm]
    exact t.isFiniteType_cartanMatrix.transpose.submatrix e₁.injective
  have : Finite K₁ := Finite.of_equiv (Fin t.rank) e₁.symm
  obtain ⟨u, -, hu⟩ := (h₁.matrixMutationWord w₁).exists_matrixMutationWord_eq_of_isFiniteType
    ((h₂.matrixMutationWord w₂).submatrix e) hcomp hM₁_ft
  refine ⟨e, w₂ ++ (w₁ ++ u).reverse.map e, ?_⟩
  have hwu : matrixMutationWord (Function.Embedding.refl K₁) B₁ (w₁ ++ u) = M₂ := by
    rw [matrixMutationWord_append]; exact hu
  have hrev := congrArg (fun M ↦ matrixMutationWord (Function.Embedding.refl K₁) M
    (w₁ ++ u).reverse) hwu
  rw [matrixMutationWord_matrixMutationWord_reverse, matrixMutationWord_submatrix_equiv' e] at hrev
  rw [matrixMutationWord_append]
  exact hrev

/-- **Connected finite-type classification modulo mutation and relabelling.**
Two connected finite-type skew-symmetrizable matrices are related by a mutation word and
simultaneous relabelling iff their Dynkin types coincide. -/
theorem exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    (h₁ : B₁.IsSkewSymmetrizer s₁) (hc₁ : (diagramGraph B₁.cartanCompanion).Connected)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizer s₂) (hc₂ : (diagramGraph B₂.cartanCompanion).Connected)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ (e : K₁ ≃ K₂) (w : List K₂),
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e) ↔
      h₁.dynkinTypeOfConnected hc₁ hft₁ = h₂.dynkinTypeOfConnected hc₂ hft₂ := by
  constructor
  · rintro ⟨e, w, hB₁⟩
    have h₁' := (h₂.matrixMutationWord w).submatrix e
    have hcongr := dynkinTypeOfConnected_congr_symmetrizer h₁ (hB₁ ▸ h₁') hc₁ hft₁
      (hB₁ ▸ (by
        obtain ⟨w', hw'⟩ := hft₂
        refine ⟨(w.reverse ++ w').map e.symm, ?_⟩
        rw [matrixMutationWord_submatrix_equiv e, matrixMutationWord_append,
          matrixMutationWord_matrixMutationWord_reverse, cartanCompanion_submatrix _ e.injective]
        exact hw'.submatrix e.injective))
    rw [hcongr]
    have hEq := (h₂.matrixMutationWord w).dynkinTypeOfConnected_submatrix e
      ((h₂.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w).mpr hc₂)
      (by
        obtain ⟨w', hw'⟩ := hft₂
        exact ⟨w.reverse ++ w', by simpa [matrixMutationWord_append] using hw'⟩)
    have hEq2 := h₂.dynkinTypeOfConnected_matrixMutationWord hc₂ hft₂ w
    subst hB₁
    exact hEq.trans hEq2
  · intro heq
    obtain ⟨w₁, e₁, hw₁⟩ := h₁.exists_matrixMutationWord_dynkinTypeOfConnected hc₁ hft₁
    obtain ⟨w₂, e₂, hw₂⟩ := h₂.exists_matrixMutationWord_dynkinTypeOfConnected hc₂ hft₂
    let e₂' : K₂ ≃ Fin (h₁.dynkinTypeOfConnected hc₁ hft₁).rank :=
      e₂.trans (Equiv.cast (congrArg (fun d ↦ Fin d.rank) heq.symm))
    refine exists_equiv_matrixMutationWord_eq_of_dynkinType_eq h₁ h₂ e₁ hw₁ (w₂ := w₂) e₂'
      fun i j ↦ ?_
    rw [hw₂ i j]
    simp only [e₂', Equiv.trans_apply]
    have hcast : ∀ (t₁ t₂ : DynkinType) (h : t₁ = t₂) (a b : Fin t₂.rank),
        t₂.cartanMatrixᵀ a b =
          t₁.cartanMatrixᵀ (Equiv.cast (congrArg (fun d ↦ Fin d.rank) h.symm) a)
            (Equiv.cast (congrArg (fun d ↦ Fin d.rank) h.symm) b) := by
      rintro t₁ _ rfl a b; rfl
    exact hcast _ _ heq (e₂ i) (e₂ j)

/-- Two connected finite-type skew-symmetrizable matrices have the same mutation class up to
simultaneous relabelling iff their Dynkin types coincide. -/
theorem exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    (h₁ : B₁.IsSkewSymmetrizer s₁) (hc₁ : (diagramGraph B₁.cartanCompanion).Connected)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizer s₂) (hc₂ : (diagramGraph B₂.cartanCompanion).Connected)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ e : K₁ ≃ K₂, Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂)) ↔
      h₁.dynkinTypeOfConnected hc₁ hft₁ = h₂.dynkinTypeOfConnected hc₂ hft₂ :=
  (exists_equiv_range_matrixMutationWord_eq_iff B₁ B₂).trans
    (exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq h₁ hc₁ hft₁ h₂ hc₂ hft₂)

end ConnectedClassification

section MultisetClassification

open TauCeti

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
  {B : Matrix K K ℤ} {s : K → ℤ} {B₁ : Matrix K₁ K₁ ℤ} {s₁ : K₁ → ℤ}
  {B₂ : Matrix K₂ K₂ ℤ} {s₂ : K₂ → ℤ}

open scoped Classical in
/-- The multiset of Dynkin types of the connected components of a finite-type skew-symmetrizable
matrix. -/
noncomputable def dynkinTypeMultiset (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    Multiset DynkinType :=
  have : Finite K := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Finite (diagramGraph B.cartanCompanion).ConnectedComponent :=
    finite_connectedComponent _
  letI : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  Finset.univ.val.map fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
    (h.submatrix Subtype.val).dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 C)

/-- Express `dynkinTypeMultiset` using any `Fintype` instance on the connected components. -/
theorem dynkinTypeMultiset_eq_map_univ
    [Fintype (diagramGraph B.cartanCompanion).ConnectedComponent]
    (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft =
      Finset.univ.val.map fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
        (h.submatrix Subtype.val).dynkinTypeOfConnected
          (connected_diagramGraph_cartanCompanion_component C)
          ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 C) := by
  classical
  have : Finite K := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Finite (diagramGraph B.cartanCompanion).ConnectedComponent :=
    finite_connectedComponent _
  exact congrArg (fun inst ↦ (@Finset.univ _ inst).val.map _) (Subsingleton.elim _ _)

/-- Every Dynkin type occurring in `h.dynkinTypeMultiset hft` is valid. -/
theorem valid_of_mem_dynkinTypeMultiset (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    {t : DynkinType} (ht : t ∈ h.dynkinTypeMultiset hft) : t.Valid := by
  classical
  have : Finite K := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Finite (diagramGraph B.cartanCompanion).ConnectedComponent :=
    finite_connectedComponent _
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  rw [h.dynkinTypeMultiset_eq_map_univ hft, Multiset.mem_map] at ht
  obtain ⟨C, -, rfl⟩ := ht
  exact (h.submatrix Subtype.val).valid_dynkinTypeOfConnected _ _

/-- On a connected diagram, `dynkinTypeMultiset` is the singleton `{h.dynkinTypeOfConnected}`. -/
@[simp]
theorem dynkinTypeMultiset_of_connected (h : B.IsSkewSymmetrizer s)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft = {h.dynkinTypeOfConnected hconn hft} := by
  classical
  have : Finite K := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Unique (diagramGraph B.cartanCompanion).ConnectedComponent := by
    refine ⟨⟨(diagramGraph B.cartanCompanion).connectedComponentMk hconn.nonempty.some⟩, fun C ↦ ?_⟩
    induction C using SimpleGraph.ConnectedComponent.ind with | h i =>
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected i hconn.nonempty.some)
  rw [h.dynkinTypeMultiset_eq_map_univ hft, Finset.univ_unique, Finset.singleton_val,
    Multiset.map_singleton, Multiset.singleton_inj]
  let C₀ : (diagramGraph B.cartanCompanion).ConnectedComponent := default
  let eC : C₀.supp ≃ K :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Subsingleton.elim _ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hftC : ∃ w : List C₀.supp, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl C₀.supp) (B.submatrix eC eC)
        w).cartanCompanion := by
    obtain ⟨w, hw⟩ := hft
    refine ⟨w.map eC.symm, ?_⟩
    rw [matrixMutationWord_submatrix_equiv eC B w, cartanCompanion_submatrix _ eC.injective]
    exact hw.submatrix eC.injective
  have hcC : (diagramGraph (B.submatrix eC eC).cartanCompanion).Connected :=
    connected_diagramGraph_cartanCompanion_component C₀
  refine (dynkinTypeOfConnected_congr_symmetrizer (h.submatrix Subtype.val)
    (h.submatrix eC) hcC _ hftC).trans ?_
  exact h.dynkinTypeOfConnected_submatrix eC hconn hft

/-- On an empty index type, `dynkinTypeMultiset` is zero. -/
@[simp]
theorem dynkinTypeMultiset_of_isEmpty [IsEmpty K] (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft = 0 := by
  classical
  have : IsEmpty (diagramGraph B.cartanCompanion).ConnectedComponent := ⟨fun C ↦ by
    induction C using SimpleGraph.ConnectedComponent.ind with | h i => exact isEmptyElim i⟩
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofIsEmpty
  rw [h.dynkinTypeMultiset_eq_map_univ hft]
  simp

/-- `dynkinTypeMultiset` is independent of the choice of skew-symmetrizer. -/
theorem dynkinTypeMultiset_congr_symmetrizer {s' : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (h' : B.IsSkewSymmetrizer s')
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (hft' : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeMultiset hft = h'.dynkinTypeMultiset hft' := by
  classical
  have : Finite K := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Finite (diagramGraph B.cartanCompanion).ConnectedComponent :=
    finite_connectedComponent _
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  rw [h.dynkinTypeMultiset_eq_map_univ hft, h'.dynkinTypeMultiset_eq_map_univ hft']
  congr 1

private theorem dynkinTypeOfConnected_congr_matrix {I : Type*} [DecidableEq I]
    {M₁ M₂ : Matrix I I ℤ} (hM : M₁ = M₂) {t₁ t₂ : I → ℤ}
    (ht₁ : M₁.IsSkewSymmetrizer t₁) (ht₂ : M₂.IsSkewSymmetrizer t₂)
    (hc₁ : (diagramGraph M₁.cartanCompanion).Connected)
    (hc₂ : (diagramGraph M₂.cartanCompanion).Connected)
    (hft₁ : ∃ w, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl I) M₁ w).cartanCompanion)
    (hft₂ : ∃ w, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl I) M₂ w).cartanCompanion) :
    ht₁.dynkinTypeOfConnected hc₁ hft₁ = ht₂.dynkinTypeOfConnected hc₂ hft₂ := by
  subst hM
  exact dynkinTypeOfConnected_congr_symmetrizer ht₁ ht₂ hc₁ hft₁ hft₂

/-- Mutating a finite-type exchange matrix preserves `dynkinTypeMultiset`. -/
@[simp]
theorem dynkinTypeMultiset_matrixMutationWord (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (u : List K) :
    (h.matrixMutationWord u).dynkinTypeMultiset
        (by
          obtain ⟨w, hw⟩ := hft
          exact ⟨u.reverse ++ w, by simpa [matrixMutationWord_append] using hw⟩) =
      h.dynkinTypeMultiset hft := by
  classical
  have : Finite K := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Finite (diagramGraph B.cartanCompanion).ConnectedComponent :=
    finite_connectedComponent _
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let eC := h.connectedComponentEquivMatrixMutationWord u
  let Bu := matrixMutationWord (Function.Embedding.refl K) B u
  let _ : Fintype (diagramGraph Bu.cartanCompanion).ConnectedComponent :=
    Fintype.ofEquiv _ eC
  rw [(h.matrixMutationWord u).dynkinTypeMultiset_eq_map_univ _,
    h.dynkinTypeMultiset_eq_map_univ hft]
  refine (Multiset.map_univ_val_eq_of_equiv eC fun C ↦ ?_).symm
  have hsupp : C.supp = (eC C).supp :=
    Set.ext fun a ↦ (h.mem_supp_connectedComponentEquivMatrixMutationWord u C a).symm
  let eV : C.supp ≃ (eC C).supp :=
    { toFun := fun x ↦ ⟨x.val, hsupp ▸ x.property⟩
      invFun := fun x ↦ ⟨x.val, hsupp.symm ▸ x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hB :
      matrixMutationWord (Function.Embedding.refl C.supp)
          (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
          (filterComponentWord C u) =
        ((matrixMutationWord (Function.Embedding.refl K) B u).submatrix
          (fun x : (eC C).supp ↦ x.val) (fun x : (eC C).supp ↦ x.val)).submatrix eV eV := by
    rw [← submatrix_matrixMutationWord_component h C u]; rfl
  have hft_u : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K)
        (matrixMutationWord (Function.Embedding.refl K) B u) w).cartanCompanion := by
    obtain ⟨w, hw⟩ := hft
    exact ⟨u.reverse ++ w, by simpa [matrixMutationWord_append] using hw⟩
  have h1 := ((h.matrixMutationWord u).submatrix Subtype.val).dynkinTypeOfConnected_submatrix
    eV (connected_diagramGraph_cartanCompanion_component (eC C))
    (((h.matrixMutationWord u).exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft_u).2
      (eC C))
  have h2 := (h.submatrix Subtype.val).dynkinTypeOfConnected_matrixMutationWord
    (connected_diagramGraph_cartanCompanion_component C)
    ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 C)
    (filterComponentWord C u)
  rw [← h2, ← h1]
  exact dynkinTypeOfConnected_congr_matrix hB _ _ _ _ _ _

private def relabel_diagramGraph_iso (e : K₁ ≃ K₂) (B : Matrix K₂ K₂ ℤ) :
    diagramGraph (B.submatrix e e).cartanCompanion ≃g diagramGraph B.cartanCompanion where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    rw [cartanCompanion_submatrix _ e.injective, diagramGraph_submatrix e.injective,
      SimpleGraph.comap_adj]

private def relabelComponentEquivSupp (e : K₁ ≃ K₂) {B : Matrix K₂ K₂ ℤ}
    (C : (diagramGraph (B.submatrix e e).cartanCompanion).ConnectedComponent) :
    C.supp ≃ ((relabel_diagramGraph_iso e B).connectedComponentEquiv C).supp where
  toFun x := ⟨e x.val, by
    induction C using SimpleGraph.ConnectedComponent.ind with | h b =>
    have hx : (diagramGraph (B.submatrix e e).cartanCompanion).Reachable x.val b :=
      SimpleGraph.ConnectedComponent.eq.mp x.property
    have hmk : (relabel_diagramGraph_iso e B).connectedComponentEquiv
        ((diagramGraph (B.submatrix e e).cartanCompanion).connectedComponentMk b) =
        (diagramGraph B.cartanCompanion).connectedComponentMk (e b) := rfl
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hmk, SimpleGraph.ConnectedComponent.eq]
    exact (relabel_diagramGraph_iso e B).reachable_iff.mpr hx⟩
  invFun y := ⟨e.symm y.val, by
    induction C using SimpleGraph.ConnectedComponent.ind with | h b =>
    have hmk : (relabel_diagramGraph_iso e B).connectedComponentEquiv
        ((diagramGraph (B.submatrix e e).cartanCompanion).connectedComponentMk b) =
        (diagramGraph B.cartanCompanion).connectedComponentMk (e b) := rfl
    have hy : (diagramGraph B.cartanCompanion).Reachable (e (e.symm y.val)) (e b) := by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff, hmk,
        SimpleGraph.ConnectedComponent.eq] using y.property
    have hy' : (diagramGraph (B.submatrix e e).cartanCompanion).Reachable (e.symm y.val) b :=
      (relabel_diagramGraph_iso e B).reachable_iff.mp hy
    exact SimpleGraph.ConnectedComponent.eq.mpr hy'⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Simultaneous relabelling preserves `dynkinTypeMultiset`. -/
@[simp]
theorem dynkinTypeMultiset_submatrix (e : K₁ ≃ K₂) (h : B₂.IsSkewSymmetrizer s₂)
    (hft : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (h.submatrix e).dynkinTypeMultiset
        (by
          obtain ⟨w, hw⟩ := hft
          refine ⟨w.map e.symm, ?_⟩
          rw [matrixMutationWord_submatrix_equiv e B₂ w, cartanCompanion_submatrix _ e.injective]
          exact hw.submatrix e.injective) =
      h.dynkinTypeMultiset hft := by
  classical
  have : Finite K₂ := (h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).1
  have : Finite K₁ := Finite.of_equiv K₂ e.symm
  have : Finite (diagramGraph B₂.cartanCompanion).ConnectedComponent :=
    finite_connectedComponent _
  let _ : Fintype (diagramGraph B₂.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let eC := (relabel_diagramGraph_iso e B₂).connectedComponentEquiv
  let _ : Fintype (diagramGraph (B₂.submatrix e e).cartanCompanion).ConnectedComponent :=
    Fintype.ofEquiv _ eC.symm
  rw [(h.submatrix e).dynkinTypeMultiset_eq_map_univ _, h.dynkinTypeMultiset_eq_map_univ hft]
  refine Multiset.map_univ_val_eq_of_equiv eC fun C ↦ ?_
  let eV := relabelComponentEquivSupp e C
  have hB :
      (B₂.submatrix e e).submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
        (B₂.submatrix (fun x : (eC C).supp ↦ x.val)
          (fun x : (eC C).supp ↦ x.val)).submatrix eV eV := rfl
  have h1 := (h.submatrix Subtype.val).dynkinTypeOfConnected_submatrix eV
    (connected_diagramGraph_cartanCompanion_component (eC C))
    ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 (eC C))
  refine Eq.trans ?_ h1
  exact dynkinTypeOfConnected_congr_symmetrizer _ (hB ▸ ((h.submatrix Subtype.val).submatrix eV))
    _ _ _

/-- The sum of the ranks of the Dynkin types in `h.dynkinTypeMultiset hft` equals the cardinality
of `K`. -/
theorem sum_rank_dynkinTypeMultiset [Fintype K] (h : B.IsSkewSymmetrizer s)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ((h.dynkinTypeMultiset hft).map DynkinType.rank).sum = Fintype.card K := by
  classical
  let G := diagramGraph B.cartanCompanion
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ (C : G.ConnectedComponent) : Fintype C.supp := Fintype.ofFinite _
  rw [h.dynkinTypeMultiset_eq_map_univ hft, Multiset.map_map, Function.comp_def]
  have hrank : ∀ C : G.ConnectedComponent,
      ((h.submatrix Subtype.val).dynkinTypeOfConnected
        (connected_diagramGraph_cartanCompanion_component C)
        ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 C)).rank =
      Fintype.card C.supp := fun C ↦ by
    obtain ⟨_, e, -⟩ := (h.submatrix Subtype.val).exists_matrixMutationWord_dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 C)
    simpa using (Fintype.card_congr e).symm.trans (Fintype.card_congr (Equiv.refl C.supp))
  have hsum :
      (Finset.univ.val.map fun C : G.ConnectedComponent ↦
          ((h.submatrix Subtype.val).dynkinTypeOfConnected
            (connected_diagramGraph_cartanCompanion_component C)
            ((h.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft).2 C)).rank).sum =
        ∑ C : G.ConnectedComponent, Fintype.card C.supp := by
    rw [Finset.sum_eq_multiset_sum]
    congr 1
    exact Multiset.map_congr rfl fun C _ ↦ hrank C
  rw [hsum, ← Fintype.card_sigma]
  exact (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm

private theorem exists_component_equiv_and_word_of_dynkinTypeMultiset_eq
    (h₁ : B₁.IsSkewSymmetrizer s₁)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion)
    (hm : h₁.dynkinTypeMultiset hft₁ = h₂.dynkinTypeMultiset hft₂) :
    ∃ (eC : (diagramGraph B₁.cartanCompanion).ConnectedComponent ≃
        (diagramGraph B₂.cartanCompanion).ConnectedComponent)
      (eBlk : ∀ C : (diagramGraph B₁.cartanCompanion).ConnectedComponent, C.supp ≃ (eC C).supp)
      (w : List K₂),
      ∀ C : (diagramGraph B₁.cartanCompanion).ConnectedComponent,
        B₁.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
          ((matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix
            (fun x : (eC C).supp ↦ x.val) (fun x : (eC C).supp ↦ x.val)).submatrix
              (eBlk C) (eBlk C) := by
  classical
  have : Finite K₁ := (h₁.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft₁).1
  have : Finite K₂ := (h₂.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft₂).1
  have : Finite (diagramGraph B₁.cartanCompanion).ConnectedComponent := finite_connectedComponent _
  have : Finite (diagramGraph B₂.cartanCompanion).ConnectedComponent := finite_connectedComponent _
  let _ : Fintype (diagramGraph B₁.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (diagramGraph B₂.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  let f₁ (C : (diagramGraph B₁.cartanCompanion).ConnectedComponent) : DynkinType :=
    (h₁.submatrix Subtype.val).dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h₁.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft₁).2 C)
  let f₂ (C : (diagramGraph B₂.cartanCompanion).ConnectedComponent) : DynkinType :=
    (h₂.submatrix Subtype.val).dynkinTypeOfConnected
      (connected_diagramGraph_cartanCompanion_component C)
      ((h₂.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft₂).2 C)
  have hocc : ∀ t : DynkinType, Function.occCount f₁ t = Function.occCount f₂ t := fun t ↦ by
    rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ,
      ← h₁.dynkinTypeMultiset_eq_map_univ hft₁, ← h₂.dynkinTypeMultiset_eq_map_univ hft₂, hm]
  obtain ⟨eC, heC⟩ := Function.exists_equiv_of_occCount_eq hocc
  have hpair : ∀ C : (diagramGraph B₁.cartanCompanion).ConnectedComponent,
      ∃ (eB : C.supp ≃ (eC C).supp) (wC : List (eC C).supp),
        B₁.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
          (matrixMutationWord (Function.Embedding.refl (eC C).supp)
            (B₂.submatrix (fun x : (eC C).supp ↦ x.val) (fun x : (eC C).supp ↦ x.val))
            wC).submatrix eB eB := fun C ↦
    (exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
      (h₁.submatrix Subtype.val) (connected_diagramGraph_cartanCompanion_component C)
      ((h₁.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft₁).2 C)
      (h₂.submatrix Subtype.val) (connected_diagramGraph_cartanCompanion_component (eC C))
      ((h₂.exists_isFiniteType_cartanCompanion_iff_forall_component.mp hft₂).2 (eC C))).mpr
        (congrFun heC C).symm
  choose eBlk wC hwC using hpair
  let wC' (D : (diagramGraph B₂.cartanCompanion).ConnectedComponent) : List D.supp :=
    Equiv.cast (congrArg (fun C' : (diagramGraph B₂.cartanCompanion).ConnectedComponent ↦
      List C'.supp) (eC.apply_symm_apply D)) (wC (eC.symm D))
  obtain ⟨w, hw⟩ := h₂.exists_matrixMutationWord_forall_component wC'
  refine ⟨eC, eBlk, w, fun C ↦ ?_⟩
  have hCw : ∀ (D₀ : (diagramGraph B₁.cartanCompanion).ConnectedComponent)
      (_ : D₀ = C) (hL : List (eC D₀).supp = List (eC C).supp),
      Equiv.cast hL (wC D₀) = wC C := by
    rintro _ rfl _; rfl
  rw [hw (eC C)]
  dsimp only [wC']
  rw [hCw (eC.symm (eC C)) (eC.symm_apply_apply C)]
  exact hwC C

private theorem eq_zero_of_ne_connectedComponentMk_sigmaCongr
    (h₁ : B₁.IsSkewSymmetrizer s₁) (h₂ : B₂.IsSkewSymmetrizer s₂)
    (eC : (diagramGraph B₁.cartanCompanion).ConnectedComponent ≃
      (diagramGraph B₂.cartanCompanion).ConnectedComponent)
    (eBlk : ∀ C : (diagramGraph B₁.cartanCompanion).ConnectedComponent, C.supp ≃ (eC C).supp)
    (w : List K₂) {i j : K₁}
    (hcomp : (diagramGraph B₁.cartanCompanion).connectedComponentMk i ≠
      (diagramGraph B₁.cartanCompanion).connectedComponentMk j) :
    let e : K₁ ≃ K₂ :=
      (diagramGraph B₁.cartanCompanion).verticesEquivSigmaConnectedComponent.trans
        ((Equiv.sigmaCongr eC eBlk).trans
          (diagramGraph B₂.cartanCompanion).verticesEquivSigmaConnectedComponent.symm)
    B₁ i j = matrixMutationWord (Function.Embedding.refl K₂) B₂ w (e i) (e j) := by
  intro e
  have hB₁_zero : B₁ i j = 0 := by
    by_contra hne
    exact hcomp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (h₁.diagramGraph_cartanCompanion_adj_iff.mpr hne))
  have hcomp2 : (diagramGraph B₂.cartanCompanion).connectedComponentMk (e i) ≠
      (diagramGraph B₂.cartanCompanion).connectedComponentMk (e j) := by
    have h1 : (diagramGraph B₂.cartanCompanion).connectedComponentMk (e i) =
        eC ((diagramGraph B₁.cartanCompanion).connectedComponentMk i) :=
      (eBlk ((diagramGraph B₁.cartanCompanion).connectedComponentMk i) ⟨i, rfl⟩).property
    have h2 : (diagramGraph B₂.cartanCompanion).connectedComponentMk (e j) =
        eC ((diagramGraph B₁.cartanCompanion).connectedComponentMk j) :=
      (eBlk ((diagramGraph B₁.cartanCompanion).connectedComponentMk j) ⟨j, rfl⟩).property
    intro heq
    exact hcomp (eC.injective (h1.symm.trans (heq.trans h2)))
  have hreach2 : ¬(diagramGraph
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion).Reachable
        (e i) (e j) := by
    rw [h₂.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff]
    intro hr
    exact hcomp2 (SimpleGraph.ConnectedComponent.eq.mpr hr)
  have hBw_zero : matrixMutationWord (Function.Embedding.refl K₂) B₂ w (e i) (e j) = 0 := by
    by_contra hne
    exact hreach2
      (((h₂.matrixMutationWord w).diagramGraph_cartanCompanion_adj_iff.mpr hne).reachable)
  rw [hB₁_zero, hBw_zero]

/-- **General finite-type classification modulo mutation and relabelling.**
Two finite-type skew-symmetrizable matrices are related by a mutation word and simultaneous
relabelling iff their Dynkin-type multisets coincide. -/
theorem exists_equiv_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq
    (h₁ : B₁.IsSkewSymmetrizer s₁)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ (e : K₁ ≃ K₂) (w : List K₂),
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e) ↔
      h₁.dynkinTypeMultiset hft₁ = h₂.dynkinTypeMultiset hft₂ := by
  constructor
  · rintro ⟨e, w, hB₁⟩
    have h₁' := (h₂.matrixMutationWord w).submatrix e
    have hcongr := dynkinTypeMultiset_congr_symmetrizer h₁ (hB₁ ▸ h₁') hft₁
      (hB₁ ▸ (by
        obtain ⟨w', hw'⟩ := hft₂
        refine ⟨(w.reverse ++ w').map e.symm, ?_⟩
        rw [matrixMutationWord_submatrix_equiv e, matrixMutationWord_append,
          matrixMutationWord_matrixMutationWord_reverse, cartanCompanion_submatrix _ e.injective]
        exact hw'.submatrix e.injective))
    rw [hcongr]
    subst hB₁
    have hft_w : ∃ w', TauCeti.IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K₂)
          (matrixMutationWord (Function.Embedding.refl K₂) B₂ w) w').cartanCompanion := by
      obtain ⟨w', hw'⟩ := hft₂
      exact ⟨w.reverse ++ w', by simpa [matrixMutationWord_append] using hw'⟩
    rw [dynkinTypeMultiset_submatrix e (h₂.matrixMutationWord w) hft_w,
      dynkinTypeMultiset_matrixMutationWord]
  · intro hm
    obtain ⟨eC, eBlk, w, hw⟩ :=
      exists_component_equiv_and_word_of_dynkinTypeMultiset_eq h₁ hft₁ h₂ hft₂ hm
    let G₁ := diagramGraph B₁.cartanCompanion
    let G₂ := diagramGraph B₂.cartanCompanion
    let e : K₁ ≃ K₂ :=
      G₁.verticesEquivSigmaConnectedComponent.trans
        ((Equiv.sigmaCongr eC eBlk).trans G₂.verticesEquivSigmaConnectedComponent.symm)
    refine ⟨e, w, ?_⟩
    ext i j
    rw [Matrix.submatrix_apply]
    by_cases hcomp : G₁.connectedComponentMk i = G₁.connectedComponentMk j
    · set C := G₁.connectedComponentMk i
      have hblk := congrArg (fun M : Matrix C.supp C.supp ℤ ↦ M ⟨i, rfl⟩ ⟨j, hcomp.symm⟩) (hw C)
      have he_eq : ∀ (x : K₁) {C' : G₁.ConnectedComponent} (hx : G₁.connectedComponentMk x = C'),
          e x = (eBlk C' ⟨x, hx⟩).val := fun x C' hx ↦ by subst hx; rfl
      simpa [he_eq i rfl, he_eq j hcomp.symm] using hblk
    · exact eq_zero_of_ne_connectedComponentMk_sigmaCongr h₁ h₂ eC eBlk w hcomp

/-- Two finite-type skew-symmetrizable matrices have the same mutation class up to simultaneous
relabelling iff their Dynkin-type multisets coincide. -/
theorem exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq
    (h₁ : B₁.IsSkewSymmetrizer s₁)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizer s₂)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ e : K₁ ≃ K₂, Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂)) ↔
      h₁.dynkinTypeMultiset hft₁ = h₂.dynkinTypeMultiset hft₂ :=
  (exists_equiv_range_matrixMutationWord_eq_iff B₁ B₂).trans
    (exists_equiv_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq h₁ hft₁ h₂ hft₂)

end MultisetClassification

end Matrix.IsSkewSymmetrizer

namespace TauCeti.ExchangeMatrix

section Classification

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]

private theorem isSkewSymmetrizer_matrix {K : Type*}
    (B : ExchangeMatrix (Function.Embedding.refl K)) :
    B.matrix.IsSkewSymmetrizer B.symmetrizer :=
  ⟨B.isSkewSymmetrizer.pos, fun i j ↦ B.isSkewSymmetrizer.mul_apply i j⟩

/-- Unique Dynkin type of a connected finite-type square `ExchangeMatrix`. -/
theorem existsUnique_dynkinType_of_connected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    ∃! t : DynkinType, t.Valid ∧ ∃ (w : List K) (e : K ≃ Fin t.rank),
      ∀ i j, (B.mutationWord w).matrix.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j) := by
  simpa only [mutationWord_matrix] using
    B.isSkewSymmetrizer_matrix.existsUnique_dynkinType_of_connected hconn
      (by simpa only [mutationWord_matrix] using hft)

/-- The unique valid `DynkinType` of a connected finite-type square `ExchangeMatrix`. -/
noncomputable def dynkinTypeOfConnected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    DynkinType :=
  B.isSkewSymmetrizer_matrix.dynkinTypeOfConnected hconn
    (by simpa only [mutationWord_matrix] using hft)

/-- `B.dynkinTypeOfConnected` is valid. -/
theorem valid_dynkinTypeOfConnected (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    (B.dynkinTypeOfConnected hconn hft).Valid :=
  B.isSkewSymmetrizer_matrix.valid_dynkinTypeOfConnected hconn _

/-- Uniqueness characterization of `ExchangeMatrix.dynkinTypeOfConnected`. -/
theorem dynkinTypeOfConnected_eq_of_valid (B : ExchangeMatrix (Function.Embedding.refl K))
    (hconn : (diagramGraph B.matrix.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion)
    {t : DynkinType} (ht : t.Valid) (w : List K) (e : K ≃ Fin t.rank)
    (he : ∀ i j, (B.mutationWord w).matrix.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j)) :
    B.dynkinTypeOfConnected hconn hft = t :=
  B.isSkewSymmetrizer_matrix.dynkinTypeOfConnected_eq_of_valid hconn _ ht w e
    (by simpa only [mutationWord_matrix] using he)

/-- The multiset of Dynkin types of the connected components of a finite-type square
`ExchangeMatrix`. -/
noncomputable def dynkinTypeMultiset (B : ExchangeMatrix (Function.Embedding.refl K))
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion) :
    Multiset DynkinType :=
  B.isSkewSymmetrizer_matrix.dynkinTypeMultiset (by simpa only [mutationWord_matrix] using hft)

/-- Every Dynkin type in `B.dynkinTypeMultiset hft` is valid. -/
theorem valid_of_mem_dynkinTypeMultiset (B : ExchangeMatrix (Function.Embedding.refl K))
    (hft : ∃ w : List K, TauCeti.IsFiniteType (B.mutationWord w).matrix.cartanCompanion)
    {t : DynkinType} (ht : t ∈ B.dynkinTypeMultiset hft) : t.Valid :=
  B.isSkewSymmetrizer_matrix.valid_of_mem_dynkinTypeMultiset _ ht

/-- Block-diagonal decomposition of a square `ExchangeMatrix` along connected components of
`diagramGraph B.matrix.cartanCompanion`. -/
theorem submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'
    (B : ExchangeMatrix (Function.Embedding.refl K))
    [DecidableEq (diagramGraph B.matrix.cartanCompanion).ConnectedComponent] :
    B.matrix.submatrix
        (diagramGraph B.matrix.cartanCompanion).verticesEquivSigmaConnectedComponent.symm
        (diagramGraph B.matrix.cartanCompanion).verticesEquivSigmaConnectedComponent.symm =
      Matrix.blockDiagonal' fun C : (diagramGraph B.matrix.cartanCompanion).ConnectedComponent ↦
        B.matrix.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) :=
  B.isSkewSymmetrizer_matrix.submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'

/-- Two finite-type square exchange matrices have the same underlying matrix mutation class up to
simultaneous relabelling iff their Dynkin-type multisets agree. -/
theorem exists_equiv_range_mutationWord_matrix_eq_iff_dynkinTypeMultiset_eq
    (B₁ : ExchangeMatrix (Function.Embedding.refl K₁))
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType (B₁.mutationWord w).matrix.cartanCompanion)
    (B₂ : ExchangeMatrix (Function.Embedding.refl K₂))
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType (B₂.mutationWord w).matrix.cartanCompanion) :
    (∃ e : K₁ ≃ K₂, Set.range (fun w ↦ (B₁.mutationWord w).matrix) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (fun w ↦ (B₂.mutationWord w).matrix)) ↔
      B₁.dynkinTypeMultiset hft₁ = B₂.dynkinTypeMultiset hft₂ := by
  simpa only [dynkinTypeMultiset, mutationWord_matrix] using
    B₁.isSkewSymmetrizer_matrix.exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeMultiset_eq
      (by simpa only [mutationWord_matrix] using hft₁) B₂.isSkewSymmetrizer_matrix
      (by simpa only [mutationWord_matrix] using hft₂)

end Classification

section Examples

private theorem adj_false_zero_fin_two
    (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1))
    {u v : Fin 2} (hadj : (diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).Adj u v) :
    False := by
  rw [h.diagramGraph_cartanCompanion_adj_iff] at hadj
  exact hadj rfl

private theorem eq_of_reachable_zero_fin_two
    (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1))
    {u v : Fin 2}
    (hr : (diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).Reachable u v) :
    u = v := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | @cons _ _ _ hadj _ => exact (adj_false_zero_fin_two h hadj).elim

private theorem subsingleton_supp_zero_fin_two
    (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1)) (a : Fin 2) :
    Subsingleton
      ((diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).connectedComponentMk a).supp :=
  ⟨fun x y ↦ Subtype.ext
    ((eq_of_reachable_zero_fin_two h (SimpleGraph.ConnectedComponent.eq.mp x.property)).trans
      (eq_of_reachable_zero_fin_two h (SimpleGraph.ConnectedComponent.eq.mp y.property)).symm)⟩

private theorem isFiniteType_zero_fin_two
    (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1)) :
    ∃ w : List (Fin 2), TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl (Fin 2)) (0 : Matrix (Fin 2) (Fin 2) ℤ)
        w).cartanCompanion := by
  refine ⟨[], ?_⟩
  rw [matrixMutationWord_nil]
  refine (h.isFiniteType_cartanCompanion_iff_forall_component).mpr fun C ↦ ?_
  induction C using SimpleGraph.ConnectedComponent.ind with | h a =>
  have := subsingleton_supp_zero_fin_two h a
  let e : ((diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).connectedComponentMk
      a).supp ≃ Fin (DynkinType.A 1).rank :=
    ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨a, rfl⟩,
      fun _ ↦ Subsingleton.elim _ _,
      fun x ↦ Fin.ext (by simp only [DynkinType.rank_A] at x ⊢; omega)⟩
  have he : ((0 : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (fun x ↦ x.val) (fun x ↦ x.val)).cartanCompanion =
      (DynkinType.A 1).cartanMatrix.submatrix e e := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [Matrix.cartanCompanion_apply_self, Matrix.submatrix_apply]
    exact (DynkinType.cartanMatrix_apply_same (.A 1) _).symm
  rw [he]
  exact (DynkinType.A 1).isFiniteType_cartanMatrix.submatrix e.injective

/-- The `2 × 2` zero matrix has Dynkin-type multiset `{A₁, A₁}`. -/
example :
    ∃ (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1))
      (hft : ∃ w : List (Fin 2), TauCeti.IsFiniteType
        (matrixMutationWord (Function.Embedding.refl (Fin 2)) (0 : Matrix (Fin 2) (Fin 2) ℤ)
          w).cartanCompanion),
      h.dynkinTypeMultiset hft = {.A 1, .A 1} := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := 0
  have h : B.IsSkewSymmetrizer (fun _ ↦ 1) := ⟨fun _ ↦ one_pos, fun i j ↦ by simp [B]⟩
  have hft := isFiniteType_zero_fin_two h
  refine ⟨h, hft, ?_⟩
  classical
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  have hrep : ({.A 1, .A 1} : Multiset DynkinType) = Multiset.replicate 2 (.A 1) := rfl
  rw [h.dynkinTypeMultiset_eq_map_univ hft, hrep, Multiset.eq_replicate]
  have hcard : Fintype.card (diagramGraph B.cartanCompanion).ConnectedComponent = 2 := by
    have hinj : Function.Injective (diagramGraph B.cartanCompanion).connectedComponentMk :=
      fun i j hij ↦ eq_of_reachable_zero_fin_two h (SimpleGraph.ConnectedComponent.eq.mp hij)
    exact (Fintype.card_of_bijective ⟨hinj, Quot.exists_rep⟩).symm.trans (Fintype.card_fin 2)
  refine ⟨by simp [hcard], fun t ht ↦ ?_⟩
  rw [Multiset.mem_map] at ht
  obtain ⟨C, -, rfl⟩ := ht
  induction C using SimpleGraph.ConnectedComponent.ind with | h a =>
  have := subsingleton_supp_zero_fin_two h a
  let e : ((diagramGraph B.cartanCompanion).connectedComponentMk a).supp ≃
      Fin (DynkinType.A 1).rank :=
    ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨a, rfl⟩,
      fun _ ↦ Subsingleton.elim _ _,
      fun x ↦ Fin.ext (by simp only [DynkinType.rank_A] at x ⊢; omega)⟩
  exact (h.submatrix Subtype.val).dynkinTypeOfConnected_eq_of_valid _ _ (by decide)
    [] e fun i j ↦ by
      have hij : i = j := Subsingleton.elim i j
      subst hij
      simp only [matrixMutationWord_nil, Matrix.cartanCompanion_apply_self, Matrix.transpose_apply]
      exact (DynkinType.cartanMatrix_apply_same (.A 1) _).symm

/-- The rank-2 exchange matrix `!![0, 1; -3, 0]` has Dynkin type `G₂`. -/
example :
    ∃ (h : (!![(0 : ℤ), 1; -3, 0]).IsSkewSymmetrizer ![3, 1])
      (hconn : (diagramGraph (!![(0 : ℤ), 1; -3, 0]).cartanCompanion).Connected)
      (hft : ∃ w : List (Fin 2), TauCeti.IsFiniteType
        (matrixMutationWord (Function.Embedding.refl (Fin 2)) !![(0 : ℤ), 1; -3, 0]
          w).cartanCompanion),
      h.dynkinTypeOfConnected hconn hft = .G2 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -3, 0]
  have h : B.IsSkewSymmetrizer ![3, 1] :=
    ⟨fun i ↦ by fin_cases i <;> decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  have hcomp : B.cartanCompanion = DynkinType.G2.cartanMatrixᵀ.submatrix
      (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, DynkinType.cartanMatrix_G2, CartanMatrix.G₂]
  have hconn : (diagramGraph B.cartanCompanion).Connected := by
    refine ⟨fun i j ↦ ?_⟩
    have h01 : (diagramGraph B.cartanCompanion).Adj 0 1 :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr (by simp [B])
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01.reachable
    · exact h01.symm.reachable
    · rfl
  have hft : ∃ w : List (Fin 2), TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl (Fin 2)) B w).cartanCompanion := by
    refine ⟨[], ?_⟩
    rw [matrixMutationWord_nil, hcomp]
    exact DynkinType.G2.isFiniteType_cartanMatrix.transpose.submatrix (Equiv.injective _)
  refine ⟨h, hconn, hft, h.dynkinTypeOfConnected_eq_of_valid hconn hft (by decide) []
    (Equiv.swap (0 : Fin 2) 1) fun i j ↦ ?_⟩
  rw [matrixMutationWord_nil, hcomp]
  rfl

private theorem not_exists_equiv_matrixMutationWord_of_dynkinType_ne {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (hne : t₁ ≠ t₂) :
    ∃ (B₁ : ExchangeMatrix (Function.Embedding.refl (Fin t₁.rank)))
      (B₂ : ExchangeMatrix (Function.Embedding.refl (Fin t₂.rank))),
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin t₁.rank ≃ Fin t₂.rank) (w : List (Fin t₂.rank)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin t₂.rank))
          B₂.matrix w).submatrix e e := by
  obtain ⟨B₁, hB₁, -, hft₁, hc₁⟩ := DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose
    t₁ ht₁
  obtain ⟨B₂, hB₂, -, hft₂, hc₂⟩ := DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose
    t₂ ht₂
  refine ⟨B₁, B₂, hft₁, hft₂, fun hmut ↦ hne ?_⟩
  have ht₁' := B₁.isSkewSymmetrizer_matrix.dynkinTypeOfConnected_eq_of_valid hc₁
    ⟨[], by simpa using hft₁⟩ ht₁ [] (Equiv.refl _) fun i j ↦ by
      simpa using congrArg (fun M ↦ M i j) hB₁
  have ht₂' := B₂.isSkewSymmetrizer_matrix.dynkinTypeOfConnected_eq_of_valid hc₂
    ⟨[], by simpa using hft₂⟩ ht₂ [] (Equiv.refl _) fun i j ↦ by
      simpa using congrArg (fun M ↦ M i j) hB₂
  rw [← ht₁', ← ht₂']
  exact (Matrix.IsSkewSymmetrizer.exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    B₁.isSkewSymmetrizer_matrix hc₁ ⟨[], by simpa using hft₁⟩
    B₂.isSkewSymmetrizer_matrix hc₂ ⟨[], by simpa using hft₂⟩).mp hmut

/-- Realizations of distinct valid Dynkin types of the same rank (`B₃` vs `C₃`, and `A₆` vs `D₆`
vs `E₆`) have distinct mutation classes up to simultaneous relabelling. -/
example :
    ∃ (B₁ B₂ : ExchangeMatrix (Function.Embedding.refl (Fin 3))),
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin 3 ≃ Fin 3) (w : List (Fin 3)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin 3)) B₂.matrix w).submatrix
          e e :=
  not_exists_equiv_matrixMutationWord_of_dynkinType_ne (t₁ := .B 3) (t₂ := .C 3)
    (by decide) (by decide) (fun h ↦ by cases h)

example :
    ∃ (B₁ B₂ : ExchangeMatrix (Function.Embedding.refl (Fin 6))),
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin 6 ≃ Fin 6) (w : List (Fin 6)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin 6)) B₂.matrix w).submatrix
          e e :=
  not_exists_equiv_matrixMutationWord_of_dynkinType_ne (t₁ := .A 6) (t₂ := .E6)
    (by decide) (by decide) (fun h ↦ by cases h)

end Examples

end TauCeti.ExchangeMatrix
