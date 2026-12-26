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

For a `TauCeti.SymmetrizableDatum` on a finite index type, connectedness of its diagram graph is
equivalent to nonemptiness together with `Matrix.IsIndecomposable`
(`TauCeti.SymmetrizableDatum.connected_diagramGraph_iff`). Combined with the classification of
connected finite-type Cartan matrices (`TauCeti.IsFiniteType.existsUnique_dynkinType`) and the
uniqueness of the normalized symmetrizer of an indecomposable datum
(`TauCeti.SymmetrizableDatum.normalizeSymmetrizer_eq_of_isIndecomposable`), this identifies the
normalized symmetrizer of any nonempty indecomposable finite-type datum: its entries take values in
`{1, r}` for a lacing number `r ∈ {1, 2, 3}`, attaining both `1` and `r`
(`TauCeti.SymmetrizableDatum.exists_lacing_normalizeSymmetrizer_of_isFiniteType`).

## Main results

* `TauCeti.SymmetrizableDatum.normalizeSymmetrizer_symmetrizer_eq_rootLength`: the normalized
  symmetrizer of a datum of a given valid Dynkin type consists of its relative squared root lengths.
* `TauCeti.SymmetrizableDatum.isFiniteType_of_dynkinType`,
  `TauCeti.SymmetrizableDatum.isIndecomposable_of_dynkinType` and
  `TauCeti.SymmetrizableDatum.exists_dynkinType_of_isFiniteType`: the nonempty indecomposable data
  of finite type are those which have a valid Dynkin type.
* `TauCeti.SymmetrizableDatum.connected_diagramGraph_iff`: on a finite index type, the diagram of
  `A.cartan` is connected if and only if the index type is nonempty and `A.cartan` is
  indecomposable.
* `TauCeti.SymmetrizableDatum.exists_lacing_normalizeSymmetrizer_of_isFiniteType`: the normalized
  symmetrizer of a nonempty indecomposable finite-type datum has range `{1, r}` with
  `r ∈ {1, 2, 3}`.
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

/-- On a finite index type, the diagram of `A` is connected if and only if `I` is nonempty and
`A.cartan` is indecomposable. -/
theorem connected_diagramGraph_iff [Finite I] :
    (diagramGraph A.cartan).Connected ↔ Nonempty I ∧ A.cartan.IsIndecomposable := by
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
          (diagramGraph_adj.mpr ⟨hne, hkl, (A.isGeneralizedCartan.zero_comm k l).not.mp hkl⟩))

/-- A datum whose matrix is the transpose of `t.cartanMatrix`, up to a numbering of the indices, is
of finite type. -/
theorem isFiniteType_of_dynkinType {t : DynkinType} (e : I ≃ Fin t.rank)
    (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) : IsFiniteType A.cartan := by
  have h : A.cartan = t.cartanMatrix.transpose.submatrix e e := Matrix.ext he
  rw [h]
  exact (DynkinType.isFiniteType_cartanMatrix t).transpose.submatrix e.injective

/-- A datum whose matrix is the transpose of `t.cartanMatrix`, up to a numbering of the indices, for
a valid Dynkin type `t`, is indecomposable. -/
theorem isIndecomposable_of_dynkinType {t : DynkinType} (ht : t.Valid) (e : I ≃ Fin t.rank)
    (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) : A.cartan.IsIndecomposable := by
  have : Finite I := Finite.of_equiv _ e.symm
  let f : diagramGraph A.cartan ≃g diagramGraph t.cartanMatrix :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        rw [diagramGraph_adj, diagramGraph_adj, he, he, e.injective.ne_iff, and_comm (a := _ ≠ 0)] }
  exact (A.connected_diagramGraph_iff.mp
    (f.connected_iff.mpr (DynkinType.connected_diagramGraph_cartanMatrix ht))).2

/-- **The normalized symmetrizer of a datum of known type.** If, for a valid Dynkin type `t`, the
matrix `A.cartan` is the transpose of `t.cartanMatrix` up to a numbering of the indices, then the
entries of the normalized symmetrizer are the relative squared root lengths of `t`. The transpose
occurs because `A.cartan i j` is the value of the root `j` on the coroot `i`, and `t.cartanMatrix i
j` the value of the root `i` on the coroot `j`. -/
theorem normalizeSymmetrizer_symmetrizer_eq_rootLength [Fintype I] {t : DynkinType}
    (ht : t.Valid) (e : I ≃ Fin t.rank)
    (he : ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i)) (i : I) :
    (A.normalizeSymmetrizer.symmetrizer i : ℤ) = t.rootLength (e i) := by
  have hA := A.isIndecomposable_of_dynkinType ht e he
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

/-- A nonempty indecomposable datum of finite type has a valid Dynkin type `t`: its matrix is the
transpose of `t.cartanMatrix` up to a numbering of the indices. -/
theorem exists_dynkinType_of_isFiniteType [Finite I] [Nonempty I] (hft : IsFiniteType A.cartan)
    (hA : A.cartan.IsIndecomposable) :
    ∃ t : DynkinType, t.Valid ∧
      ∃ e : I ≃ Fin t.rank, ∀ i j, A.cartan i j = t.cartanMatrix (e j) (e i) := by
  have hconn : (diagramGraph A.cartan.transpose).Connected := by
    rw [diagramGraph_transpose]
    exact A.connected_diagramGraph_iff.mpr ⟨‹Nonempty I›, hA⟩
  obtain ⟨t, ⟨ht, e, he⟩, -⟩ := hft.transpose.existsUnique_dynkinType hconn
  exact ⟨t, ht, e, fun i j ↦ he j i⟩

/-- **Normalized symmetrizer of an indecomposable finite-type datum.** On a nonempty index type, if
`A.cartan` is indecomposable of finite type, there is a lacing number `r ∈ {1, 2, 3}` such that
`A.normalizeSymmetrizer.symmetrizer` takes values in `{1, r}` and attains both `1` and `r`. -/
theorem exists_lacing_normalizeSymmetrizer_of_isFiniteType [Fintype I] [Nonempty I]
    (hft : IsFiniteType A.cartan) (hA : A.cartan.IsIndecomposable) :
    ∃ r ∈ ({1, 2, 3} : Set ℕ),
      (∃ i, A.normalizeSymmetrizer.symmetrizer i = 1) ∧
      (∃ j, A.normalizeSymmetrizer.symmetrizer j = r) ∧
      ∀ k, A.normalizeSymmetrizer.symmetrizer k ∈ ({1, r} : Set ℕ) := by
  obtain ⟨t, ht, e, he⟩ := A.exists_dynkinType_of_isFiniteType hft hA
  have hd := A.normalizeSymmetrizer_symmetrizer_eq_rootLength ht e he
  obtain ⟨r, hr, hrt⟩ : ∃ r ∈ ({1, 2, 3} : Set ℕ), (r : ℤ) = t.lacingNumber := by
    cases t <;> simp
  have hrange := DynkinType.range_rootLength ht
  have hmem (x : ℕ) : (∃ i, A.normalizeSymmetrizer.symmetrizer i = x) ↔ x = 1 ∨ x = r := by
    have hx : (x : ℤ) ∈ Set.range t.rootLength ↔ x = 1 ∨ x = r := by
      rw [hrange, ← hrt]
      simp
    rw [← hx, Set.mem_range, ← e.exists_congr_right]
    exact exists_congr fun i ↦ by rw [← hd, Nat.cast_inj]
  exact ⟨r, hr, (hmem 1).mpr (.inl rfl), (hmem r).mpr (.inr rfl), fun k ↦ (hmem _).mp ⟨k, rfl⟩⟩

end TauCeti.SymmetrizableDatum
