/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Components
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.Algebra.Cluster.ExchangeMatrix.DynkinType.Realization
import TauCeti.Algebra.Cluster.ExchangeMatrix.DynkinType.RootLength
import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.FiniteType
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.FiniteType
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Determinant
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin

/-!
# Connected mutation classes of finite Dynkin type

A connected skew-symmetrizable matrix admitting a finite-type Cartan companion after mutation
has a unique valid Dynkin type. Rank, determinant and root-length counts distinguish the types.
The resulting invariant classifies connected finite-type mutation classes up to simultaneous
relabelling of rows and columns.

## Main results

* `Matrix.IsSkewSymmetrizable.existsUnique_dynkinType_of_connected` gives existence and uniqueness.
* `Matrix.IsSkewSymmetrizable.exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq`
  characterizes equality of mutation classes up to relabelling.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1, Theorem 1.7 (the classification by Cartan type).
-/

public section

open scoped _root_.Matrix

namespace Matrix.IsSkewSymmetrizable

section ConnectedClassification

open TauCeti

variable {K K₁ K₂ : Type*} [DecidableEq K] [DecidableEq K₁] [DecidableEq K₂]
  {B : Matrix K K ℤ} {s : K → ℤ} {B₁ : Matrix K₁ K₁ ℤ} {s₁ : K₁ → ℤ}
  {B₂ : Matrix K₂ K₂ ℤ} {s₂ : K₂ → ℤ}

private theorem eq_of_cartanCompanion_eq_transpose
    (h : B.IsSkewSymmetrizer s)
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
  set M₁ := matrixMutationWord (Function.Embedding.refl K) B w₁ with hM₁def
  let M₂ := matrixMutationWord (Function.Embedding.refl K) B w₂
  have hM₁ : M₁.cartanCompanion = t₁.cartanMatrixᵀ.submatrix e₁ e₁ := by ext i j; exact hw₁ i j
  have hM₂ : M₂.cartanCompanion = t₂.cartanMatrixᵀ.submatrix e₂ e₂ := by ext i j; exact hw₂ i j
  have hft₁ := t₁.isFiniteType_of_eq_cartanMatrix_transpose_submatrix e₁.toEmbedding hM₁
  have hft₂ := t₂.isFiniteType_of_eq_cartanMatrix_transpose_submatrix e₂.toEmbedding hM₂
  obtain ⟨u, hM₂_word⟩ : M₂ ∈ Set.range (matrixMutationWord (Function.Embedding.refl K) M₁) := by
    rw [hM₁def, range_matrixMutationWord_matrixMutationWord]
    exact ⟨w₂, rfl⟩
  have hdet_eq := (h.matrixMutationWord w₁).det_cartanCompanion_matrixMutationWord_eq hft₁
    u (hM₂_word ▸ hft₂.isAcyclic_diagramGraph)
  rw [hM₂_word, hM₁, hM₂, Matrix.det_submatrix_equiv_self e₁,
    Matrix.det_submatrix_equiv_self e₂, Matrix.det_transpose, Matrix.det_transpose] at hdet_eq
  exact DynkinType.eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq ht₁ ht₂
    (by simpa using Nat.card_congr (e₁.symm.trans e₂)) hdet_eq.symm
    ((h.matrixMutationWord w₁).occCount_rootLength_eq_of_cartanCompanion_eq
      (h.matrixMutationWord w₂) ht₁ ht₂ e₁ e₂ hM₁ hM₂ 2)

/-- **Unique Dynkin type of a connected finite-type skew-symmetrizable matrix.**
Every connected finite-type mutation class has a unique valid `DynkinType` `t` such that some
matrix in the mutation class has Cartan companion equal to `t.cartanMatrixᵀ` after simultaneous
relabelling of its indices along an equivalence `e : K ≃ Fin t.rank`. -/
theorem existsUnique_dynkinType_of_connected (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ∃! t : DynkinType, t.Valid ∧ ∃ (w : List K) (e : K ≃ Fin t.rank),
      ∀ i j, (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
        t.cartanMatrixᵀ (e i) (e j) := by
  obtain ⟨s, h⟩ := isSkewSymmetrizable_iff.mp h
  obtain ⟨w, hw⟩ := hft
  have hconn_w : (diagramGraph
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanionᵀ).Connected := by
    rw [diagramGraph_transpose]
    exact (h.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w).mpr hconn
  obtain ⟨t, ⟨ht, e, he⟩, _⟩ := hw.transpose.existsUnique_dynkinType hconn_w
  refine ⟨t, ⟨ht, w, e, fun i j ↦ ?_⟩, ?_⟩
  · simpa [Matrix.transpose_apply] using he j i
  · rintro t' ⟨ht', w', e', he'⟩
    exact eq_of_cartanCompanion_eq_transpose h ht' ht e' e he' fun i j ↦ by
      simpa [Matrix.transpose_apply] using he j i

/-- The unique valid `DynkinType` attached to a connected finite-type skew-symmetrizable
mutation class. -/
noncomputable def dynkinTypeOfConnected (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    DynkinType :=
  (h.existsUnique_dynkinType_of_connected hconn hft).choose

/-- The Dynkin type of a connected finite-type mutation class is valid. -/
theorem valid_dynkinTypeOfConnected (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    (h.dynkinTypeOfConnected hconn hft).Valid :=
  (h.existsUnique_dynkinType_of_connected hconn hft).choose_spec.1.1

/-- Some matrix in the connected finite-type mutation class has Cartan companion equal to the
transposed Cartan matrix of `h.dynkinTypeOfConnected hconn hft` after simultaneous relabelling of
its indices along an equivalence `e`. -/
theorem exists_matrixMutationWord_dynkinTypeOfConnected (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    ∃ (w : List K) (e : K ≃ Fin (h.dynkinTypeOfConnected hconn hft).rank),
      ∀ i j, (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
        (h.dynkinTypeOfConnected hconn hft).cartanMatrixᵀ (e i) (e j) :=
  (h.existsUnique_dynkinType_of_connected hconn hft).choose_spec.1.2

/-- Uniqueness characterization of `dynkinTypeOfConnected`: any valid Dynkin type whose
transposed Cartan matrix equals, after simultaneous relabelling along an equivalence `e`, the Cartan
companion of some matrix in the mutation class is `h.dynkinTypeOfConnected hconn hft`. -/
theorem dynkinTypeOfConnected_eq_of_valid (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    {t : DynkinType} (ht : t.Valid) (w : List K) (e : K ≃ Fin t.rank)
    (he : ∀ i j, (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
      t.cartanMatrixᵀ (e i) (e j)) :
    h.dynkinTypeOfConnected hconn hft = t :=
  ((h.existsUnique_dynkinType_of_connected hconn hft).choose_spec.2 t ⟨ht, w, e, he⟩).symm

/-- Mutating a connected finite-type exchange matrix preserves its Dynkin type. -/
@[simp]
theorem dynkinTypeOfConnected_matrixMutationWord (h : B.IsSkewSymmetrizable)
    (hconn : (diagramGraph B.cartanCompanion).Connected)
    (hft : ∃ w : List K, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (u : List K) :
    (h.matrixMutationWord u).dynkinTypeOfConnected
        ((h.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff u).mpr hconn)
        ((exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff B u).mpr
          hft) =
      h.dynkinTypeOfConnected hconn hft := by
  obtain ⟨w, e, he⟩ := h.exists_matrixMutationWord_dynkinTypeOfConnected hconn hft
  obtain ⟨v, hv⟩ : matrixMutationWord (Function.Embedding.refl K) B w ∈ Set.range
      (matrixMutationWord (Function.Embedding.refl K)
        (matrixMutationWord (Function.Embedding.refl K) B u)) := by
    rw [range_matrixMutationWord_matrixMutationWord]
    exact ⟨w, rfl⟩
  refine (h.matrixMutationWord u).dynkinTypeOfConnected_eq_of_valid _ _
    (h.valid_dynkinTypeOfConnected hconn hft) v e fun i j ↦ ?_
  rw [hv, he]

/-- Simultaneous relabelling along an equivalence preserves `dynkinTypeOfConnected`. -/
@[simp]
theorem dynkinTypeOfConnected_submatrix (e : K₁ ≃ K₂) (h : B₂.IsSkewSymmetrizable)
    (hconn : (diagramGraph B₂.cartanCompanion).Connected)
    (hft : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (h.submatrix e).dynkinTypeOfConnected
        (by
          rw [Matrix.cartanCompanion_submatrix B₂ e.injective, diagramGraph_submatrix e.injective]
          exact (SimpleGraph.Iso.comap e _).connected_iff.mpr hconn)
        ((exists_isFiniteType_cartanCompanion_matrixMutationWord_submatrix_iff e B₂).mpr hft) =
      h.dynkinTypeOfConnected hconn hft := by
  obtain ⟨w, e₂, he₂⟩ := h.exists_matrixMutationWord_dynkinTypeOfConnected hconn hft
  refine (h.submatrix e).dynkinTypeOfConnected_eq_of_valid _ _
    (h.valid_dynkinTypeOfConnected hconn hft) (w.map e.symm) (e.trans e₂) fun i j ↦ ?_
  rw [matrixMutationWord_refl_submatrix_equiv_map_symm e B₂ w,
    cartanCompanion_submatrix _ e.injective, Matrix.submatrix_apply]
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
  set M₁ := matrixMutationWord (Function.Embedding.refl K₁) B₁ w₁ with hM₁def
  set M₂ := matrixMutationWord (Function.Embedding.refl K₂) B₂ w₂ with hM₂def
  have hcomp : M₁.cartanCompanion = M₂.cartanCompanion.submatrix e e := by
    ext i j
    rw [hw₁ i j, Matrix.submatrix_apply, hw₂ (e i) (e j)]
    simp [e]
  have hM₁_ft := t.isFiniteType_of_eq_cartanMatrix_transpose_submatrix e₁.toEmbedding
    (M := M₁.cartanCompanion) (Matrix.ext hw₁)
  obtain ⟨u, hu⟩ := exists_matrixMutationWord_submatrix_eq_of_cartanCompanion_eq
    (h₁.matrixMutationWord w₁) ((h₂.matrixMutationWord w₂).submatrix e) hcomp hM₁_ft
  have hr := (range_matrixMutationWord_eq_image_submatrix_iff e M₁ M₂).mpr ⟨u, hu⟩
  rw [hM₁def, hM₂def, range_matrixMutationWord_matrixMutationWord,
    range_matrixMutationWord_matrixMutationWord] at hr
  exact ⟨e, (range_matrixMutationWord_eq_image_submatrix_iff e B₁ B₂).mp hr⟩

/-- **Connected finite-type classification modulo mutation and relabelling.**
Two connected finite-type skew-symmetrizable matrices are related by a mutation word and
simultaneous relabelling iff their Dynkin types coincide. -/
theorem exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    (h₁ : B₁.IsSkewSymmetrizable) (hc₁ : (diagramGraph B₁.cartanCompanion).Connected)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizable) (hc₂ : (diagramGraph B₂.cartanCompanion).Connected)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ (e : K₁ ≃ K₂) (w : List K₂),
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e) ↔
      h₁.dynkinTypeOfConnected hc₁ hft₁ = h₂.dynkinTypeOfConnected hc₂ hft₂ := by
  constructor
  · rintro ⟨e, w, rfl⟩
    exact ((h₂.matrixMutationWord w).dynkinTypeOfConnected_submatrix e
      ((h₂.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w).mpr hc₂)
      ((exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff B₂ w).mpr
        hft₂)).trans (h₂.dynkinTypeOfConnected_matrixMutationWord hc₂ hft₂ w)
  · intro heq
    obtain ⟨w₁, e₁, hw₁⟩ := h₁.exists_matrixMutationWord_dynkinTypeOfConnected hc₁ hft₁
    have hex := h₂.exists_matrixMutationWord_dynkinTypeOfConnected hc₂ hft₂
    rw [← heq] at hex
    obtain ⟨w₂, e₂, hw₂⟩ := hex
    exact exists_equiv_matrixMutationWord_eq_of_dynkinType_eq
      (isSkewSymmetrizable_iff.mp h₁).choose_spec (isSkewSymmetrizable_iff.mp h₂).choose_spec
      e₁ hw₁ e₂ hw₂

/-- Two connected finite-type skew-symmetrizable matrices have the same mutation class up to
simultaneous relabelling iff their Dynkin types coincide. -/
theorem exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    (h₁ : B₁.IsSkewSymmetrizable) (hc₁ : (diagramGraph B₁.cartanCompanion).Connected)
    (hft₁ : ∃ w : List K₁, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₁) B₁ w).cartanCompanion)
    (h₂ : B₂.IsSkewSymmetrizable) (hc₂ : (diagramGraph B₂.cartanCompanion).Connected)
    (hft₂ : ∃ w : List K₂, TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).cartanCompanion) :
    (∃ e : K₁ ≃ K₂, Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂)) ↔
      h₁.dynkinTypeOfConnected hc₁ hft₁ = h₂.dynkinTypeOfConnected hc₂ hft₂ :=
  (exists_equiv_range_matrixMutationWord_eq_iff B₁ B₂).trans
    (exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq h₁ hc₁ hft₁ h₂ hc₂ hft₂)

end ConnectedClassification

end Matrix.IsSkewSymmetrizable

namespace TauCeti.ExchangeMatrix

open scoped _root_.Matrix

/-- Distinct valid Dynkin types have realizations in different mutation classes, even after
simultaneous relabelling of their indices. -/
theorem exists_inequivalent_realizations_of_dynkinType_ne {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (hne : t₁ ≠ t₂) :
    ∃ (B₁ : ExchangeMatrix (Function.Embedding.refl (Fin t₁.rank)))
      (B₂ : ExchangeMatrix (Function.Embedding.refl (Fin t₂.rank))),
      B₁.matrix.cartanCompanion = t₁.cartanMatrixᵀ ∧ B₂.matrix.cartanCompanion = t₂.cartanMatrixᵀ ∧
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin t₁.rank ≃ Fin t₂.rank) (w : List (Fin t₂.rank)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin t₂.rank))
          B₂.matrix w).submatrix e e := by
  obtain ⟨B₁, hB₁, -, hft₁, hc₁⟩ := DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose
    t₁ ht₁
  obtain ⟨B₂, hB₂, -, hft₂, hc₂⟩ := DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose
    t₂ ht₂
  refine ⟨B₁, B₂, hB₁, hB₂, hft₁, hft₂, fun hmut ↦ hne ?_⟩
  have hs₁ : B₁.matrix.IsSkewSymmetrizable := B₁.isSkewSymmetrizer.isSkewSymmetrizable
  have hs₂ : B₂.matrix.IsSkewSymmetrizable := B₂.isSkewSymmetrizer.isSkewSymmetrizable
  have ht₁' := hs₁.dynkinTypeOfConnected_eq_of_valid hc₁
    ⟨[], by simpa using hft₁⟩ ht₁ [] (Equiv.refl _) fun i j ↦ by
      simpa using congrArg (fun M ↦ M i j) hB₁
  have ht₂' := hs₂.dynkinTypeOfConnected_eq_of_valid hc₂
    ⟨[], by simpa using hft₂⟩ ht₂ [] (Equiv.refl _) fun i j ↦ by
      simpa using congrArg (fun M ↦ M i j) hB₂
  rw [← ht₁', ← ht₂']
  exact (Matrix.IsSkewSymmetrizable.exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    hs₁ hc₁ ⟨[], by simpa using hft₁⟩
    hs₂ hc₂ ⟨[], by simpa using hft₂⟩).mp hmut

end TauCeti.ExchangeMatrix
