/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Components
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.Algebra.Cluster.ExchangeMatrix.DynkinType.RootLength
import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.FiniteType
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.FiniteType
import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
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

* `Matrix.IsSkewSymmetrizer.existsUnique_dynkinType_of_connected` gives existence and uniqueness.
* `Matrix.IsSkewSymmetrizer.exists_equiv_range_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq`
  characterizes equality of mutation classes up to relabelling.
-/

public section

open scoped _root_.Matrix

namespace Matrix.IsSkewSymmetrizer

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
  exact DynkinType.eq_of_valid_of_rank_eq_of_det_eq_of_occCount_eq ht₁ ht₂
    (by simpa using Nat.card_congr (e₁.symm.trans e₂)) hdet_eq.symm
    ((h.matrixMutationWord w₁).occCount_rootLength_eq_of_cartanCompanion_eq
      (h.matrixMutationWord w₂) ht₁ ht₂ e₁ e₂ hM₁ hM₂ 2)

/-- **Unique Dynkin type of a connected finite-type skew-symmetrizable matrix.**
Every connected finite-type mutation class has a unique valid `DynkinType` `t` such that some
matrix in the mutation class has Cartan companion equal to `t.cartanMatrixᵀ` after simultaneous
relabelling of its indices along an equivalence `e : K ≃ Fin t.rank`. -/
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
    exact eq_of_cartanCompanion_eq_transpose h ht' ht e' e he' fun i j ↦ by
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

/-- Some matrix in the connected finite-type mutation class has Cartan companion equal to the
transposed Cartan matrix of `h.dynkinTypeOfConnected hconn hft` after simultaneous relabelling of
its indices along an equivalence `e`. -/
theorem exists_matrixMutationWord_dynkinTypeOfConnected (h : B.IsSkewSymmetrizer s)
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
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) :
    h.dynkinTypeOfConnected hconn hft = h'.dynkinTypeOfConnected hconn hft := by
  obtain ⟨w, e, he⟩ := h'.exists_matrixMutationWord_dynkinTypeOfConnected hconn hft
  exact h.dynkinTypeOfConnected_eq_of_valid hconn hft
    (h'.valid_dynkinTypeOfConnected hconn hft) w e he

/-- Mutating a connected finite-type exchange matrix preserves its Dynkin type. -/
@[simp]
theorem dynkinTypeOfConnected_matrixMutationWord (h : B.IsSkewSymmetrizer s)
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
          rw [cartanCompanion_submatrix B₂ e.injective, diagramGraph_submatrix e.injective]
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
  rw [matrixMutationWord_matrixMutationWord_reverse,
    matrixMutationWord_submatrix (row := Function.Embedding.refl K₂) (g := e) e.injective
      (fun _ ↦ rfl)] at hrev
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
  · rintro ⟨e, w, rfl⟩
    rw [dynkinTypeOfConnected_congr_symmetrizer h₁ ((h₂.matrixMutationWord w).submatrix e) hc₁
      hft₁]
    exact ((h₂.matrixMutationWord w).dynkinTypeOfConnected_submatrix e
      ((h₂.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w).mpr hc₂)
      ((exists_isFiniteType_cartanCompanion_matrixMutationWord_matrixMutationWord_iff B₂ w).mpr
        hft₂)).trans (h₂.dynkinTypeOfConnected_matrixMutationWord hc₂ hft₂ w)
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

end Matrix.IsSkewSymmetrizer
