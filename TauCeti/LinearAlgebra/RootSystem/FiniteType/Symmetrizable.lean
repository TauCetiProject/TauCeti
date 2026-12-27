/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.LacingNumber

import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible

/-!
# Symmetrizers of indecomposable finite-type Cartan matrices

For a generalized Cartan matrix on a finite index type, connectedness of its diagram graph is
equivalent to nonemptiness together with `Matrix.IsIndecomposable`
(`Matrix.IsGeneralizedCartan.connected_diagramGraph_iff`). Combined with the classification of
connected finite-type Cartan matrices (`TauCeti.IsFiniteType.existsUnique_dynkinType`), this shows
that the nonempty indecomposable matrices of finite type are those which have a valid Dynkin type.

For a `TauCeti.SymmetrizableDatum` with such a matrix, the uniqueness of the normalized symmetrizer
(`TauCeti.SymmetrizableDatum.normalizeSymmetrizer_eq_of_isIndecomposable`) then identifies it with
the relative squared root lengths of the type. Its entries take values in `{1, r}` for a lacing
number `r ∈ {1, 2, 3}`, attaining both `1` and `r`
(`TauCeti.SymmetrizableDatum.exists_lacing_normalizeSymmetrizer_of_isFiniteType`).

## Conventions

In the matrix `A.cartan` of a datum, the entry `(i, j)` is the value of the root `j` on the coroot
`i`, whereas in `TauCeti.DynkinType.cartanMatrix` it is the value of the root `i` on the coroot `j`.
So here a matrix `M` has Dynkin type `t` if it is the transpose of `t.cartanMatrix` up to a
numbering of the indices.

## Main results

* `Matrix.IsGeneralizedCartan.connected_diagramGraph_iff`: on a finite index type, the diagram of a
  generalized Cartan matrix is connected if and only if the index type is nonempty and the matrix is
  indecomposable.
* `TauCeti.isFiniteType_of_dynkinType`, `TauCeti.isIndecomposable_of_dynkinType` and
  `TauCeti.IsFiniteType.exists_dynkinType`: the nonempty indecomposable matrices of finite type are
  those which have a valid Dynkin type.
* `TauCeti.SymmetrizableDatum.normalizeSymmetrizer_symmetrizer_eq_rootLength`: the normalized
  symmetrizer of a datum of a given valid Dynkin type consists of its relative squared root lengths.
* `TauCeti.SymmetrizableDatum.exists_normalizeSymmetrizer_symmetrizer_eq_iff`: the values of the
  normalized symmetrizer of a datum of a given valid Dynkin type are `1` and the lacing number.
* `TauCeti.SymmetrizableDatum.exists_lacing_normalizeSymmetrizer_of_isFiniteType`: the normalized
  symmetrizer of a nonempty indecomposable finite-type datum has range `{1, r}` with
  `r ∈ {1, 2, 3}`.
-/

public section

namespace TauCeti

section Matrix

variable {B : Type*} {M : Matrix B B ℤ}

/-- On a finite index type, the diagram of a generalized Cartan matrix is connected if and only if
the index type is nonempty and the matrix is indecomposable. -/
theorem _root_.Matrix.IsGeneralizedCartan.connected_diagramGraph_iff [Finite B]
    (hM : M.IsGeneralizedCartan) :
    (diagramGraph M).Connected ↔ Nonempty B ∧ M.IsIndecomposable := by
  rw [SimpleGraph.connected_iff, and_comm, Matrix.isIndecomposable_iff_reflTransGen]
  refine and_congr_right fun _ ↦ ⟨fun hpre i j ↦ ?_, fun hind i j ↦ ?_⟩
  · obtain ⟨w⟩ := hpre i j
    induction w with
    | nil => exact .refl
    | @cons u v z hadj _ ih =>
      exact Relation.ReflTransGen.head (diagramGraph_adj.mp hadj).2.1 ih
  · induction hind i j with
    | refl => exact .refl _
    | @tail k l _ hkl ih =>
      rcases eq_or_ne k l with rfl | hne
      · exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable
          (diagramGraph_adj.mpr ⟨hne, hkl, (hM.zero_comm k l).not.mp hkl⟩))

/-- A matrix which is the transpose of `t.cartanMatrix`, up to a numbering of the indices, is of
finite type. -/
theorem isFiniteType_of_dynkinType {t : DynkinType} (e : B ≃ Fin t.rank)
    (he : ∀ i j, M i j = t.cartanMatrix (e j) (e i)) : IsFiniteType M := by
  rw [show M = t.cartanMatrix.transpose.submatrix e e from Matrix.ext he]
  exact (DynkinType.isFiniteType_cartanMatrix t).transpose.submatrix e.injective

/-- A matrix which is the transpose of `t.cartanMatrix`, up to a numbering of the indices, for a
valid Dynkin type `t`, is indecomposable. -/
theorem isIndecomposable_of_dynkinType {t : DynkinType} (ht : t.Valid) (e : B ≃ Fin t.rank)
    (he : ∀ i j, M i j = t.cartanMatrix (e j) (e i)) : M.IsIndecomposable := by
  have hft := isFiniteType_of_dynkinType e he
  have := hft.finite
  refine (hft.isGeneralizedCartan.connected_diagramGraph_iff.mp ?_).2
  rw [show M = t.cartanMatrix.transpose.submatrix e e from Matrix.ext he,
    diagramGraph_submatrix e.injective, diagramGraph_transpose]
  exact (SimpleGraph.Iso.comap e _).connected_iff.mpr
    (DynkinType.connected_diagramGraph_cartanMatrix ht)

/-- A nonempty indecomposable matrix of finite type has a valid Dynkin type `t`: it is the transpose
of `t.cartanMatrix` up to a numbering of the indices. -/
theorem IsFiniteType.exists_dynkinType [Nonempty B] (h : IsFiniteType M)
    (hM : M.IsIndecomposable) :
    ∃ t : DynkinType, t.Valid ∧
      ∃ e : B ≃ Fin t.rank, ∀ i j, M i j = t.cartanMatrix (e j) (e i) := by
  have := h.finite
  have hconn : (diagramGraph M.transpose).Connected := by
    rw [diagramGraph_transpose]
    exact h.isGeneralizedCartan.connected_diagramGraph_iff.mpr ⟨‹Nonempty B›, hM⟩
  obtain ⟨t, ⟨ht, e, he⟩, -⟩ := h.transpose.existsUnique_dynkinType hconn
  exact ⟨t, ht, e, fun i j ↦ he j i⟩

end Matrix

namespace SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

/-- **The normalized symmetrizer of a datum of known type.** If, for a valid Dynkin type `t`, the
matrix `A.cartan` is the transpose of `t.cartanMatrix` up to a numbering of the indices, then the
entries of the normalized symmetrizer are the relative squared root lengths of `t`. The transpose
occurs because `A.cartan i j` is the value of the root `j` on the coroot `i`, and `t.cartanMatrix i
j` the value of the root `i` on the coroot `j`. -/
theorem normalizeSymmetrizer_symmetrizer_eq_rootLength [Fintype I] {t : DynkinType}
    (ht : t.Valid) (e : I ≃ Fin t.rank)
    (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) (i : I) :
    (A.normalizeSymmetrizer.symmetrizer i : ℤ) = t.rootLength (e i) := by
  have hA := isIndecomposable_of_dynkinType ht e he
  let A₀ : SymmetrizableDatum I := t.toSymmetrizableDatumTranspose.restrict e.toEmbedding
  have hA₀ : A₀.cartan = A.cartan := by
    ext i j
    simp [A₀, he]
  obtain ⟨k, hk⟩ := DynkinType.exists_rootLength_eq_one ht
  have hgcd : Finset.univ.gcd A₀.symmetrizer = 1 := by
    refine Nat.dvd_one.mp ((A₀.gcd_symmetrizer_dvd (e.symm k)).trans (dvd_of_eq ?_))
    simp [A₀, hk]
  rw [← A.normalizeSymmetrizer_eq_of_isIndecomposable hA hA₀, normalizeSymmetrizer_symmetrizer,
    hgcd, Nat.div_one]
  simpa [A₀] using (t.rootLength_pos (e i)).le

/-- **The values of the normalized symmetrizer of a datum of known type.** If, for a valid Dynkin
type `t`, the matrix `A.cartan` is the transpose of `t.cartanMatrix` up to a numbering of the
indices, then the normalized symmetrizer takes exactly the values `1` and `t.lacingNumber`. -/
theorem exists_normalizeSymmetrizer_symmetrizer_eq_iff [Fintype I] {t : DynkinType} (ht : t.Valid)
    (e : I ≃ Fin t.rank) (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) {x : ℕ} :
    (∃ i, A.normalizeSymmetrizer.symmetrizer i = x) ↔ x = 1 ∨ (x : ℤ) = t.lacingNumber := by
  have hx : (x : ℤ) ∈ Set.range t.rootLength ↔ x = 1 ∨ (x : ℤ) = t.lacingNumber := by
    rw [DynkinType.range_rootLength ht]
    simp
  rw [← hx, Set.mem_range, ← e.exists_congr_right]
  exact exists_congr fun i ↦ by
    rw [← A.normalizeSymmetrizer_symmetrizer_eq_rootLength ht e he, Nat.cast_inj]

/-- **Normalized symmetrizer of an indecomposable finite-type datum.** On a nonempty index type, if
`A.cartan` is indecomposable of finite type, there is a lacing number `r ∈ {1, 2, 3}` such that
`A.normalizeSymmetrizer.symmetrizer` takes values in `{1, r}` and attains both `1` and `r`. -/
theorem exists_lacing_normalizeSymmetrizer_of_isFiniteType [Fintype I] [Nonempty I]
    (hft : IsFiniteType A.cartan) (hA : A.cartan.IsIndecomposable) :
    ∃ r ∈ ({1, 2, 3} : Set ℕ),
      (∃ i, A.normalizeSymmetrizer.symmetrizer i = 1) ∧
      (∃ j, A.normalizeSymmetrizer.symmetrizer j = r) ∧
      ∀ k, A.normalizeSymmetrizer.symmetrizer k ∈ ({1, r} : Set ℕ) := by
  obtain ⟨t, ht, e, he⟩ := hft.exists_dynkinType hA
  obtain ⟨r, hr, hrt⟩ : ∃ r ∈ ({1, 2, 3} : Set ℕ), (r : ℤ) = t.lacingNumber := by
    cases t <;> simp
  have hval {x : ℕ} : (∃ i, A.normalizeSymmetrizer.symmetrizer i = x) ↔ x = 1 ∨ x = r := by
    rw [A.exists_normalizeSymmetrizer_symmetrizer_eq_iff ht e he, ← hrt, Nat.cast_inj]
  exact ⟨r, hr, hval.mpr (.inl rfl), hval.mpr (.inr rfl), fun k ↦ hval.mp ⟨k, rfl⟩⟩

end SymmetrizableDatum

end TauCeti
