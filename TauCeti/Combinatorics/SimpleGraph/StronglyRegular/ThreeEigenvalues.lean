/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# Connected regular graphs with three adjacency eigenvalues

A connected regular graph with three distinct adjacency eigenvalues is strongly regular.
The adjacency polynomial formed from the two eigenvalues other than the degree has columns
in the Laplacian kernel. Connectivity makes each column constant, and symmetry then makes
the whole matrix constant. This gives the strongly regular adjacency equation.

## References

* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Press (2018),
  Theorem 8.11, pp. 76–77.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A connected `k`-regular graph with exactly three distinct adjacency eigenvalues is strongly
regular of degree `k`. -/
theorem exists_isSRGWith_of_card_toFinset_adjSpectrum {k : ℕ} (hc : G.Connected)
    (hk : G.IsRegularOfDegree k) (hthree : G.adjSpectrum.toFinset.card = 3) :
    ∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ := by
  have := hc.nonempty
  have hmem : (k : ℝ) ∈ G.adjSpectrum.toFinset := by
    rw [← hk.largestEigenvalue_eq, Multiset.mem_toFinset]
    exact G.largestEigenvalue_mem_adjSpectrum
  obtain ⟨r, s, hrs, hers⟩ := Finset.card_eq_two.mp (by
    rw [Finset.card_erase_of_mem hmem, hthree] : (G.adjSpectrum.toFinset.erase (k : ℝ)).card = 2)
  have hknot : (k : ℝ) ∉ ({r, s} : Finset ℝ) := hers ▸ Finset.notMem_erase _ _
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
  let A := G.adjMatrix ℝ
  set B := aeval A ((X - C r) * (X - C s)) with hBdef
  -- The product over the three distinct eigenvalues annihilates the adjacency matrix.
  have hz := (G.isHermitian_adjMatrix ℝ).aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero
  rw [← adjSpectrum_eq_roots_charpoly, ← Finset.insert_erase hmem, hers,
    Finset.prod_insert (by simp [hknot.1, hknot.2]), Finset.prod_pair hrs] at hz
  have hann : (A - (k : ℝ) • 1) * B = 0 := by
    simpa only [A, hBdef, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      using hz
  have hLap : G.lapMatrix ℝ * B = 0 := by
    rw [hk.lapMatrix_eq ℝ, ← map_natCast (algebraMap ℝ (Matrix V V ℝ)) k,
      Algebra.algebraMap_eq_smul_one, ← neg_sub, neg_mul, hann, neg_zero]
  have hcol (j x y : V) : B x j = B y j := by
    have hj : G.lapMatrix ℝ *ᵥ B.col j = 0 := by
      simp only [← col_mul_eq_mulVec_col, hLap, col_zero, Pi.zero_apply]
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hj) x y (hc x y)
  have hsym : B.IsSymm := by
    rw [IsSymm, hBdef, ← aeval_transpose]
    simp only [A, transpose_adjMatrix]
  obtain ⟨v⟩ := hc.nonempty
  -- All columns are constant, and symmetry makes their values agree.
  have hB : B = B v v • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext x y
    simpa using (hcol y x v).trans ((hsym.apply y v).trans (hcol v y v))
  have hsq : A ^ 2 = (r + s) • A + (-(r * s)) • (1 : Matrix V V ℝ) + B := by
    rw [hBdef, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C, sq]
    simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    module
  rw [hB] at hsq
  obtain ⟨d, ℓ, μ, h⟩ := (exists_isSRGWith_iff_exists_adjMatrix_sq_eq (R := ℝ)).2 ⟨_, _, _, hsq⟩
  have hdk : d = k := (h.regular v).symm.trans (hk v)
  exact ⟨ℓ, μ, hdk ▸ h⟩

end SimpleGraph
