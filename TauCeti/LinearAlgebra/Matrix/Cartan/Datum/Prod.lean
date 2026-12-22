/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
public import TauCeti.LinearAlgebra.PerfectPairing.Prod

/-!
# Products of Cartan data

The product of two Cartan data on lattices `(X, Y)` and `(X', Y')` is the datum on
`(X × X', Y × Y')` whose simple roots and coroots are those of the two factors. Its Cartan matrix is
block-diagonal. Not every datum with a disconnected Dynkin diagram is such a product, since the
lattices need not split: the datum of `SO₄` is an example.

## Main definitions

* `TauCeti.CartanDatum.prod`: the product of two Cartan data.

## Main results

* `TauCeti.CartanDatum.toSymmetrizableDatum_prod`: the matrix datum of a product is the direct sum
  `TauCeti.SymmetrizableDatum.sum` of the matrix data.
* `TauCeti.CartanDatum.isDominant_prod_iff`: a weight is dominant for the product exactly when both
  components are dominant.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §2.2.
-/

public section

namespace TauCeti.CartanDatum

variable {ι κ X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] (D : CartanDatum ι X Y) (D' : CartanDatum κ X' Y')

/-- The orthogonal sum of the pairings of two Cartan data. -/
private abbrev prodPairing : X × X' →ₗ[ℤ] Y × Y' →ₗ[ℤ] ℤ :=
  D.pairing.compl₁₂ (.fst ℤ X X') (.fst ℤ Y Y') + D'.pairing.compl₁₂ (.snd ℤ X X') (.snd ℤ Y Y')

/-- The pairings of the simple roots and coroots of the two factors are the entries of the direct
sum of the two matrix data. -/
private lemma prodPairing_root_coroot (i j : ι ⊕ κ) :
    prodPairing D D' (Sum.elim (fun i => (D.root i, 0)) (fun j => (0, D'.root j)) j)
        (Sum.elim (fun i => (D.coroot i, 0)) (fun j => (0, D'.coroot j)) i) =
      (D.toSymmetrizableDatum.sum D'.toSymmetrizableDatum).cartan i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [prodPairing]

/-- The product of two Cartan data: the pairing is the orthogonal sum of the two pairings, and the
simple roots, simple coroots and symmetrizers are those of the two factors. -/
def prod : CartanDatum (ι ⊕ κ) (X × X') (Y × Y') where
  pairing := prodPairing D D'
  root := Sum.elim (fun i => (D.root i, 0)) fun j => (0, D'.root j)
  coroot := Sum.elim (fun i => (D.coroot i, 0)) fun j => (0, D'.coroot j)
  linearIndependent_root := by
    simpa [Function.comp_def] using
      linearIndependent_inl_union_inr' D.linearIndependent_root D'.linearIndependent_root
  linearIndependent_coroot := by
    simpa [Function.comp_def] using
      linearIndependent_inl_union_inr' D.linearIndependent_coroot D'.linearIndependent_coroot
  pairing_root_coroot_self i := by
    rw [prodPairing_root_coroot, SymmetrizableDatum.cartan_apply_self]
  pairing_root_coroot_nonpos hij := by
    rw [prodPairing_root_coroot]
    exact (D.toSymmetrizableDatum.sum D'.toSymmetrizableDatum).isGeneralizedCartan.offDiag_nonpos
      _ _ hij
  symmetrizer := (D.toSymmetrizableDatum.sum D'.toSymmetrizableDatum).symmetrizer
  symmetrizer_pos := (D.toSymmetrizableDatum.sum D'.toSymmetrizableDatum).symmetrizer_pos
  symmetrizer_mul_pairing i j := by
    rw [prodPairing_root_coroot, prodPairing_root_coroot]
    exact (D.toSymmetrizableDatum.sum D'.toSymmetrizableDatum).symmetrizes i j

-- `(rfl)`, not `rfl`: the body of `prod` is not exposed.
@[simp]
lemma prod_pairing_apply (x : X × X') (y : Y × Y') :
    (D.prod D').pairing x y = D.pairing x.1 y.1 + D'.pairing x.2 y.2 := (rfl)

@[simp] lemma prod_root_inl (i : ι) : (D.prod D').root (.inl i) = (D.root i, 0) := (rfl)
@[simp] lemma prod_root_inr (j : κ) : (D.prod D').root (.inr j) = (0, D'.root j) := (rfl)
@[simp] lemma prod_coroot_inl (i : ι) : (D.prod D').coroot (.inl i) = (D.coroot i, 0) := (rfl)
@[simp] lemma prod_coroot_inr (j : κ) : (D.prod D').coroot (.inr j) = (0, D'.coroot j) := (rfl)

@[simp]
lemma prod_symmetrizer : (D.prod D').symmetrizer = Sum.elim D.symmetrizer D'.symmetrizer :=
  (SymmetrizableDatum.sum_symmetrizer D.toSymmetrizableDatum D'.toSymmetrizableDatum).trans <| by
    rw [toSymmetrizableDatum_symmetrizer, toSymmetrizableDatum_symmetrizer]

@[simp]
lemma prod_coweight_inl (lam : X × X') (i : ι) :
    (D.prod D').coweight lam (.inl i) = D.coweight lam.1 i := by
  simp [coweight_def]

@[simp]
lemma prod_coweight_inr (lam : X × X') (j : κ) :
    (D.prod D').coweight lam (.inr j) = D'.coweight lam.2 j := by
  simp [coweight_def]

/-- The Cartan matrix of a product is block-diagonal. -/
@[simp]
lemma prod_cartan : (D.prod D').cartan = Matrix.fromBlocks D.cartan 0 0 D'.cartan := by
  ext (i | i) (j | j) <;> simp [cartan_apply _ (Sum.inl _), cartan_apply _ (Sum.inr _)]

@[simp]
lemma prod_simpleTorus_inl (i : ι) :
    (D.prod D').simpleTorus (.inl i) = (D.simpleTorus i, 0) := by
  simp [simpleTorus_def]

@[simp]
lemma prod_simpleTorus_inr (j : κ) :
    (D.prod D').simpleTorus (.inr j) = (0, D'.simpleTorus j) := by
  simp [simpleTorus_def]

/-- The matrix datum of a product is the direct sum of the matrix data. -/
@[simp]
theorem toSymmetrizableDatum_prod :
    (D.prod D').toSymmetrizableDatum = D.toSymmetrizableDatum.sum D'.toSymmetrizableDatum := by
  ext <;> simp

/-- A weight is dominant for a product of data exactly when both components are dominant. -/
@[simp]
theorem isDominant_prod_iff {lam : X × X'} :
    (D.prod D').IsDominant lam ↔ D.IsDominant lam.1 ∧ D'.IsDominant lam.2 := by
  simp [isDominant_iff]

end TauCeti.CartanDatum
