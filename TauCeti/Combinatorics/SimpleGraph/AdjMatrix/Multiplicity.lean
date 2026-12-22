/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Adjacency eigenvalue multiplicities

The multiplicity of a real adjacency eigenvalue is the dimension of its eigenspace and counts
its occurrences in the sorted adjacency spectrum. In a regular graph, the multiplicity of the
degree is the number of connected components, by the identification of its eigenspace with the
kernel of the Laplacian.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The dimension of the eigenspace of `θ` for the real adjacency matrix of `G`. -/
noncomputable def adjEigenMultiplicity (θ : ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin θ)

/-- Adjacency eigenvalue multiplicity is the dimension of the ordinary eigenspace. -/
theorem adjEigenMultiplicity_def (θ : ℝ) :
    G.adjEigenMultiplicity θ =
      Module.finrank ℝ (Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin θ) := (rfl)

/-- The multiplicity of `θ` counts its entries in the sorted adjacency spectrum. -/
theorem adjEigenMultiplicity_eq_card [DecidableEq V] (θ : ℝ) :
    G.adjEigenMultiplicity θ = Nat.card {i // G.adjEigenvalues i = θ} := by
  obtain ⟨u, hu⟩ :=
    (G.isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  let b := u.toBasis.map (WithLp.linearEquiv 2 ℝ (V → ℝ))
  have hb (i : Fin (Fintype.card V)) :
      (G.adjMatrix ℝ).mulVecLin (b i) = G.adjEigenvalues i • b i := by
    simpa only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      WithLp.coe_linearEquiv, mulVecLin_apply, adjEigenvalues_def, RCLike.ofReal_real_eq_id,
      id_eq] using hu i
  rw [adjEigenMultiplicity_def, b.finrank_eigenspace_eq_card hb]

/-- The multiplicity of `θ` is its number of occurrences in the adjacency spectrum. -/
theorem adjEigenMultiplicity_eq_count_adjSpectrum [DecidableEq V] (θ : ℝ) :
    G.adjEigenMultiplicity θ = G.adjSpectrum.count θ := by
  rw [count_adjSpectrum, toLin'_apply', adjEigenMultiplicity_def]

/-- Adjacency multiplicity counts the indices of the sorted eigenvalue list equal to `θ`. -/
theorem adjEigenMultiplicity_eq_card_filter [DecidableEq V] (θ : ℝ)
    [DecidablePred (fun i ↦ G.adjEigenvalues i = θ)] :
    G.adjEigenMultiplicity θ = #{i | G.adjEigenvalues i = θ} := by
  rw [G.adjEigenMultiplicity_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- An adjacency eigenvalue has positive multiplicity exactly when it belongs to the spectrum. -/
@[simp]
theorem adjEigenMultiplicity_pos_iff [DecidableEq V] (θ : ℝ) :
    0 < G.adjEigenMultiplicity θ ↔ θ ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  have hspectrum : spectrum ℝ (G.adjMatrix ℝ).mulVecLin = spectrum ℝ (G.adjMatrix ℝ) :=
    AlgEquiv.spectrum_eq toLinAlgEquiv' _
  rw [adjEigenMultiplicity_def, ← hspectrum,
    ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff, Nat.pos_iff_ne_zero]
  exact Submodule.finrank_eq_zero.not

variable {G}

/-- In a regular graph the adjacency eigenvalue at the degree has multiplicity equal to the
number of connected components. -/
theorem IsRegularOfDegree.adjEigenMultiplicity_eq_card_connectedComponent {k : ℕ}
    (h : G.IsRegularOfDegree k) :
    G.adjEigenMultiplicity k = Nat.card G.ConnectedComponent := by
  classical
  rw [adjEigenMultiplicity_def, h.eigenspace_adjMatrix_eq_ker_lapMatrix ℝ,
    Nat.card_eq_fintype_card]
  exact G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix.symm

end SimpleGraph
