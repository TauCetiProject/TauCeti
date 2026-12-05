/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Weight

/-!
# Eigenvalues of Schur matrices

The Schur matrix of a Hermitian matrix is similar to a diagonal matrix of weight monomials.
For a positive semidefinite matrix its largest eigenvalue is the highest-weight monomial in the
ordered eigenvalues. One application is to take the positive semidefinite matrix to be the
source Gram matrix `Fᴴ * F` of a rectangular map. The Schur norm application is discussed in
`New.weylNormSq_schur_le` in `Lib/GLn/SchurModule/SchurNorm.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {A : Matrix (Fin N) (Fin N) 𝕜}

/-- The eigenvalues of the Schur matrix of a Hermitian matrix are its tableau weight monomials,
read on the eigenvalues in decreasing order. The Schur matrix need not itself be Hermitian in
its standard tableau coordinates. -/
theorem spectrum_schurMatrix_eq_range (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)]
    (hA : A.IsHermitian) :
    spectrum 𝕜 (schurMatrix μ A) = Set.range (fun T : BoundedSSYT N μ ↦
      ∏ i : Fin N, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) : 𝕜) ^ T.weight i) := by
  let D := diagonal fun i : Fin N ↦ (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) : 𝕜)
  have hD : D.IsHermitian := by simp [D, Matrix.IsHermitian]
  -- The sorted list is indexed by `Fin (card (Fin N))`, while `D` uses `Fin N`.
  have hc : D.charpoly = A.charpoly := by
    rw [Matrix.charpoly_diagonal, hA.charpoly_eq_prod_eigenvalues₀]
    exact (finCongr (Fintype.card_fin N).symm).prod_comp
      (fun i ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ i : 𝕜))
  obtain ⟨U, hU, hUD⟩ := hD.exists_unitary_conj_of_eigenvalues₀_eq hA
    ((hD.eigenvalues₀_eq_eigenvalues₀_iff hA).2 hc)
  let u := Units.map (schurMatrixHom (R := 𝕜) (N := N) μ) (Unitary.toUnits ⟨U, hU⟩)
  have h : schurMatrix μ A = u.val * schurMatrix μ D * (u⁻¹).val := by
    rw [hUD]
    simp [u]
  rw [h, spectrum.units_conjugate, schurMatrix_diagonal, spectrum_diagonal]

/-- The largest real eigenvalue of the Schur matrix of a positive semidefinite matrix is
`∏ i, λᵢ ^ μ.rowLen i`, where `λᵢ` are the eigenvalues in decreasing order. The shape must fit
in the alphabet for the Schur space to have an eigenvalue. -/
theorem isGreatest_spectrum_schurMatrix (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)]
    (hμ : μ.colLen 0 ≤ N) (hA : A.PosSemidef) :
    IsGreatest (spectrum ℝ (schurMatrix μ A))
      (∏ i : Fin N, hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i) ^
        μ.rowLen i) := by
  let eig : Fin N → ℝ := fun i ↦ hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)
  have heig : Antitone eig := fun _ _ hij ↦
    hA.isHermitian.eigenvalues₀_antitone (by simpa using hij)
  have heig₀ (i : Fin N) : 0 ≤ eig i := hA.eigenvalues₀_nonneg _
  have hs : spectrum ℝ (schurMatrix μ A) = Set.range (fun T : BoundedSSYT N μ ↦
      ∏ i, eig i ^ T.weight i) := by
    ext z
    rw [← spectrum.algebraMap_mem_iff 𝕜, spectrum_schurMatrix_eq_range μ hA.isHermitian]
    simp only [Set.mem_range]
    refine exists_congr fun T ↦ ?_
    rw [← (FaithfulSMul.algebraMap_injective ℝ 𝕜).eq_iff]
    simp [eig, map_prod]
  rw [hs]
  -- The diagonal Kostka number guarantees a tableau of the row-length weight.
  have hw : Nat.card {T : BoundedSSYT N μ // T.weight = rowLenWeight N μ} = 1 := by
    rw [BoundedSSYT.card_weight_eq, mapDomain_rowLenWeight hμ, diagramKostkaNumber_rowLen]
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.mp (hw.trans_ne one_ne_zero)).1
  refine ⟨⟨T, Finset.prod_congr rfl fun i _ ↦ by simp [hT, eig]⟩, ?_⟩
  rintro _ ⟨U, rfl⟩
  exact U.prod_pow_weight_le_prod_pow_rowLen heig heig₀

end TauCeti.DualWeylModule
