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
# The isometry groups of `E₈ ⊕ E₈` and of the coordinate powers of `E₈`

The E₈ lattice is orthogonally indecomposable: its eight simple roots are roots of an even positive
definite lattice, hence orthogonally irreducible, they span the lattice, and the E₈ Dynkin diagram
is connected. By Eichler's theorem every isometry of `E₈ ⊕ E₈` either preserves or exchanges the
two copies of `E₈`. Mathematically this makes `O(E₈ ⊕ E₈)` the wreath product `O(E₈) ≀ S₂`; here
we prove its order (`TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_self`),

```text
|O(E₈ ⊕ E₈)| = 2 · |W(E₈)|² = 2 · 696729600² = 970864271032320000,
```

using `|O(E₈)| = |W(E₈)| = 696729600` (`TauCeti.IntegralLattice.card_isometry_typeE₈RootLattice`).
More generally, an isometry of the coordinate power `E₈^ι` permutes its `|ι|` copies of `E₈`
(`TauCeti.IntegralLattice.natCard_isometry_coordinatePower`), so `|O(E₈^ι)| = |ι|! · 696729600^|ι|`;
for `|ι| = 3` this is the automorphism order of the rank-24 lattice `E₈³`.
The lattice `E₈²` on `ℚ¹⁶` (`TauCeti.IntegralLattice.e8PowLattice 2`), a lattice in the genus of
even unimodular positive definite lattices of rank sixteen, is isometric to the orthogonal sum
`E₈ ⊕ E₈` of two copies of `typeE₈RootLattice`, and so has the same isometry group order. Its
reciprocal is the contribution of the class of `E₈²` to the mass of that genus.

## Main results

* `TauCeti.IntegralLattice.isOrthIndecomposable_integralForm_typeE₈RootLattice`: the E₈ lattice
  is orthogonally indecomposable.
* `TauCeti.IntegralLattice.natCard_isometry_orthogonalSum_typeE₈RootLattice`:
  `|O(E₈ ⊕ E₈)| = 2 · 696729600²`.
* `TauCeti.IntegralLattice.natCard_isometry_coordinatePower_typeE₈RootLattice`:
  `|O(E₈^ι)| = |ι|! · 696729600^|ι|` for the coordinate power over a finite type `ι`.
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

/-- **The E₈ lattice is orthogonally indecomposable**: it is not the orthogonal sum of two nonzero
sublattices. -/
theorem isOrthIndecomposable_integralForm_typeE₈RootLattice :
    typeE₈RootLattice.integralForm.IsOrthIndecomposable ⊤ := by
  have hconn := DynkinType.connected_fromRel_cartanMatrix DynkinType.valid_E8
  simp only [DynkinType.rank_E8, DynkinType.cartanMatrix_E8,
    ← integralForm_typeE₈SimpleRootBasis] at hconn
  refine LinearMap.BilinForm.isOrthIndecomposable_top_of_connected
    typeE₈RootLattice.isSymm_integralForm.isRefl
    isPosDef_typeE₈RootLattice.posDef_toQuadraticMap_integralForm.anisotropic (fun i ↦ ?_)
    typeE₈SimpleRootBasis.span_eq hconn
  refine isPosDef_typeE₈RootLattice.isOrthIrreducible_of_mem_vectorsOfNorm_two
    isEven_typeE₈RootLattice ?_
  rw [mem_vectorsOfNorm, ← integralNorm_cast, integralNorm_typeE₈SimpleRootBasis]
  norm_num

/-! ## The isometry group of `E₈ ⊕ E₈` -/

/-- **The isometry group of `E₈ ⊕ E₈` has order `2 · 696729600² = 970864271032320000`**, the order
of the wreath product of `O(E₈)` with the group of order two exchanging the two copies. -/
theorem natCard_isometry_orthogonalSum_typeE₈RootLattice :
    Nat.card (Isometry (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)
      (typeE₈RootLattice.orthogonalSum typeE₈RootLattice)) = 2 * 696729600 ^ 2 := by
  rw [natCard_isometry_orthogonalSum_self isPosDef_typeE₈RootLattice
    isOrthIndecomposable_integralForm_typeE₈RootLattice, card_isometry_typeE₈RootLattice]

/-- **The isometry group of the coordinate power `E₈^ι` has order `|ι|! · 696729600^|ι|`**, the
order of the wreath product `O(E₈) ≀ Sym(ι)`: every isometry permutes the `|ι|` copies of `E₈` and
acts on each by an element of `O(E₈) = W(E₈)`. -/
theorem natCard_isometry_coordinatePower_typeE₈RootLattice (ι : Type*) [Fintype ι] :
    Nat.card (Isometry (typeE₈RootLattice.coordinatePower ι)
      (typeE₈RootLattice.coordinatePower ι)) =
      (Fintype.card ι).factorial * 696729600 ^ Fintype.card ι := by
  rw [natCard_isometry_coordinatePower isPosDef_typeE₈RootLattice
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
    rw [gramMatrix_reindex, gramMatrix_ofGramMatrix, gramMatrix_orthogonalSum,
      gramMatrix_typeE₈SimpleRootBasis, e8PowTwoGram,
      Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  exact ⟨(Isometry.ofEq e8PowLattice_two_eq).trans (Isometry.ofGramMatrixEq b b' hgram)⟩

/-- **The isometry group of `E₈²` on `ℚ¹⁶` has order `2 · 696729600² = 970864271032320000`.** -/
theorem natCard_isometry_e8PowLattice_two :
    Nat.card (Isometry (e8PowLattice 2) (e8PowLattice 2)) = 2 * 696729600 ^ 2 :=
  (Isometry.natCard_isometry_eq nonempty_isometry_e8PowLattice_two_orthogonalSum.some).trans
    natCard_isometry_orthogonalSum_typeE₈RootLattice

end TauCeti.IntegralLattice
