/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Indecomposable
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates

/-!
# The isometry group of `E₈ ⊕ E₈`, of order `2 · 696729600²`

The E₈ lattice is orthogonally indecomposable: its eight simple roots are roots of an even positive
definite lattice, hence orthogonally irreducible, they span the lattice, and the E₈ Dynkin diagram
is connected. By Eichler's theorem every isometry of `E₈ ⊕ E₈` either preserves or exchanges the
two copies of `E₈` (`TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_self`), so

```text
O(E₈ ⊕ E₈) = O(E₈) ≀ S₂,   |O(E₈ ⊕ E₈)| = 2 · |W(E₈)|² = 2 · 696729600² = 970864271032320000,
```

using `|O(E₈)| = |W(E₈)| = 696729600` (`TauCeti.IntegralLattice.card_isometry_typeE₈RootLattice`).
The lattice `E₈²` on `ℚ¹⁶` (`TauCeti.IntegralLattice.e8PowLattice 2`), a lattice in the genus of
even unimodular positive definite lattices of rank sixteen, is isometric to the orthogonal sum
`E₈ ⊕ E₈` of two copies of `typeE₈RootLattice`, and so has the same isometry group order. Its
reciprocal is the contribution of the class of `E₈²` to the mass of that genus.

## Main results

* `TauCeti.IntegralLattice.isOrthIndecomposable_integralForm_typeE₈RootLattice`: the E₈ lattice
  is orthogonally indecomposable.
* `TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_typeE₈RootLattice`:
  `|O(E₈ ⊕ E₈)| = 2 · 696729600²`.
* `TauCeti.IntegralLattice.nonempty_isometry_e8PowLattice_two_orthogonalSum`: `E₈²` on `ℚ¹⁶` is
  isometric to `E₈ ⊕ E₈`.
* `TauCeti.IntegralLattice.natCard_isometry_e8PowLattice_two`: `|O(E₈²)| = 2 · 696729600²`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 16, §1.
* G. Chenevier and J. Lannes, *Automorphic Forms and Even Unimodular Lattices*, Chapter II, §3.
-/

public section

open Module

namespace TauCeti.IntegralLattice

/-! ## The E₈ lattice is indecomposable -/

/-- The simple roots of `E₈`, as a basis of the lattice. -/
private noncomputable def typeE₈SimpleRootBasis : Basis (Fin 8) ℤ typeE₈RootLattice :=
  (Pi.basisFun ℤ (Fin 8)).map typeE₈CoordinateEquiv

/-- The simple roots of `E₈` pair by the Cartan matrix. -/
private theorem integralForm_typeE₈SimpleRootBasis (i j : Fin 8) :
    typeE₈RootLattice.integralForm (typeE₈SimpleRootBasis i) (typeE₈SimpleRootBasis j) =
      CartanMatrix.E 8 i j := by
  simp [typeE₈SimpleRootBasis]

/-- The graph of the nonzero off-diagonal entries of the E₈ Cartan matrix is connected, since it
contains the connected E₈ Dynkin diagram. -/
private theorem connected_fromRel_cartanMatrix_E8 :
    (SimpleGraph.fromRel fun i j : Fin 8 ↦ CartanMatrix.E 8 i j ≠ 0).Connected := by
  have h := DynkinType.connected_diagramGraph_cartanMatrix DynkinType.valid_E8
  simp only [DynkinType.rank_E8, DynkinType.cartanMatrix_E8] at h
  exact h.mono fun i j hij ↦ by
    rw [diagramGraph_adj] at hij
    exact (SimpleGraph.fromRel_adj _ i j).mpr ⟨hij.1, Or.inl hij.2.1⟩

/-- **The E₈ lattice is orthogonally indecomposable**: it is not the orthogonal sum of two nonzero
sublattices. -/
theorem isOrthIndecomposable_integralForm_typeE₈RootLattice :
    typeE₈RootLattice.integralForm.IsOrthIndecomposable ⊤ := by
  have hgraph : (fun i j ↦ typeE₈RootLattice.integralForm (typeE₈SimpleRootBasis i)
      (typeE₈SimpleRootBasis j) ≠ 0) = fun i j : Fin 8 ↦ CartanMatrix.E 8 i j ≠ 0 := by
    simp only [integralForm_typeE₈SimpleRootBasis]
  refine LinearMap.BilinForm.isOrthIndecomposable_top_of_connected
    typeE₈RootLattice.isSymm_integralForm.isRefl
    isPosDef_typeE₈RootLattice.posDef_toQuadraticMap_integralForm.anisotropic (fun i ↦ ?_)
    typeE₈SimpleRootBasis.span_eq (hgraph ▸ connected_fromRel_cartanMatrix_E8)
  refine isPosDef_typeE₈RootLattice.isOrthIrreducible_of_mem_vectorsOfNorm_two
    isEven_typeE₈RootLattice ?_
  rw [mem_vectorsOfNorm, ← integralNorm_cast, integralNorm_apply,
    integralForm_typeE₈SimpleRootBasis, CartanMatrix.E_diag]
  norm_num

/-! ## The isometry group of `E₈ ⊕ E₈` -/

/-- **The isometry group of `E₈ ⊕ E₈` has order `2 · 696729600² = 970864271032320000`**: it is the
wreath product of `O(E₈)` with the group of order two exchanging the two copies. -/
theorem natCard_isometry_orthogonalSum_typeE₈RootLattice :
    Nat.card (Isometry (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)
      (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)) = 2 * 696729600 ^ 2 := by
  rw [natCard_isometry_orthogonalSum_self isPosDef_typeE₈RootLattice
    isOrthIndecomposable_integralForm_typeE₈RootLattice, card_isometry_typeE₈RootLattice]

/-! ## The lattice `E₈²` on `ℚ¹⁶` -/

/-- The coordinates of `ℚ¹⁶` split into the two blocks of eight coordinates of `E₈ ⊕ E₈`. -/
private def e8PowTwoIndexEquiv : Fin (8 * 2) ≃ Fin 8 ⊕ Fin 8 :=
  (e8PowIndexEquiv 2).trans ((Equiv.prodCongr finTwoEquiv (Equiv.refl _)).trans
    (Equiv.boolProdEquivSum _))

/-- The Gram matrix of `E₈²` in the standard basis of `ℚ¹⁶`: two diagonal blocks `E₈`. -/
private def e8PowTwoGram : Matrix (Fin (8 * 2)) (Fin (8 * 2)) ℤ :=
  (Matrix.fromBlocks (CartanMatrix.E 8) 0 0 (CartanMatrix.E 8)).submatrix e8PowTwoIndexEquiv
    e8PowTwoIndexEquiv

private theorem e8PowTwoGram_isSymm : e8PowTwoGram.IsSymm :=
  ((Matrix.isSymm_fromBlocks_iff).mpr ⟨CartanMatrix.E_isSymm 8, rfl, rfl,
    CartanMatrix.E_isSymm 8⟩).submatrix _

/-- `E₈²` is the lattice presented by its block-diagonal Gram matrix. -/
private theorem e8PowLattice_two_eq :
    e8PowLattice 2 = ofGramMatrix (Pi.basisFun ℚ _) e8PowTwoGram e8PowTwoGram_isSymm := by
  refine eq_ofGramMatrix_basisFun _ _ (mem_e8PowLattice_carrier_iff 2) fun i j ↦ ?_
  obtain ⟨⟨a, k⟩, rfl⟩ := (e8PowIndexEquiv 2).symm.surjective i
  obtain ⟨⟨b, l⟩, rfl⟩ := (e8PowIndexEquiv 2).symm.surjective j
  rw [form_e8PowLattice_basisFun]
  fin_cases a <;> fin_cases b <;> simp [e8PowTwoGram, e8PowTwoIndexEquiv, finTwoEquiv]

/-- **`E₈²` on `ℚ¹⁶` is isometric to the orthogonal sum `E₈ ⊕ E₈`.** -/
theorem nonempty_isometry_e8PowLattice_two_orthogonalSum :
    Nonempty (Isometry (e8PowLattice 2) (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)) := by
  let b := (ofGramMatrix.basis (Pi.basisFun ℚ _) e8PowTwoGram e8PowTwoGram_isSymm).reindex
    e8PowTwoIndexEquiv
  let b' := orthogonalSumBasis _ _ typeE₈SimpleRootBasis typeE₈SimpleRootBasis
  have hgram : (ofGramMatrix (Pi.basisFun ℚ _) e8PowTwoGram e8PowTwoGram_isSymm).gramMatrix b =
      (typeE₈RootLattice.orthogonalSum typeE₈RootLattice).gramMatrix b' := by
    have hE : typeE₈RootLattice.gramMatrix typeE₈SimpleRootBasis = CartanMatrix.E 8 := by
      ext i j
      rw [gramMatrix_apply, integralForm_typeE₈SimpleRootBasis]
    rw [gramMatrix_reindex, gramMatrix_ofGramMatrix, gramMatrix_orthogonalSum, hE, e8PowTwoGram,
      Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  exact ⟨(Isometry.ofEq e8PowLattice_two_eq).trans (Isometry.ofGramMatrixEq b b' hgram)⟩

/-- **The isometry group of `E₈²` on `ℚ¹⁶` has order `2 · 696729600² = 970864271032320000`.** -/
theorem natCard_isometry_e8PowLattice_two :
    Nat.card (Isometry (e8PowLattice 2) (e8PowLattice 2)) = 2 * 696729600 ^ 2 :=
  (Isometry.natCard_isometry_eq nonempty_isometry_e8PowLattice_two_orthogonalSum.some).trans
    natCard_isometry_orthogonalSum_typeE₈RootLattice

end TauCeti.IntegralLattice
