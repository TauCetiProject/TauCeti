/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import TauCeti.LowDimTopology.Plumbing.BoundaryIntersectionCokernel
import TauCeti.LinearAlgebra.LinearMap.Range
import Mathlib.Data.ZMod.QuotientRing

/-!
# Boundary homology of rank-one intersection matrices

The matrices [0], [2], and [1] give the marked boundary predictions. The graph
comparison is applied to a supplied manifold and its marked intersection matrix.
-/

open AlgebraicTopology CategoryTheory Limits Matrix Module Set Topology TauCeti

noncomputable section

private def scalarMatrix (a : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ a

private def scalarCoords : (Fin 1 → ℤ) ≃ₗ[ℤ] ℤ := LinearEquiv.piUnique ℤ _

private theorem scalarSquare (a : ℤ) :
    (LinearMap.mulLeft ℤ a) ∘ₗ scalarCoords.toLinearMap =
      scalarCoords.toLinearMap ∘ₗ (scalarMatrix a).mulVecLin := by
  ext x
  simp [scalarCoords, scalarMatrix, Matrix.mulVec, dotProduct]

private def zeroKernel : (scalarMatrix 0).mulVecLin.ker ≃ₗ[ℤ] ℤ := by
  have h : (scalarMatrix 0).mulVecLin = 0 := by
    ext v
    simp [scalarMatrix, Matrix.mulVec, dotProduct]
  exact (LinearEquiv.ofEq _ _ (by rw [h, LinearMap.ker_zero])).trans
    (Submodule.topEquiv.trans scalarCoords)

private def scalarQuotient (a : ℤ) :
    ((Fin 1 → ℤ) ⧸ (scalarMatrix a).mulVecLin.range) ≃ₗ[ℤ]
      ℤ ⧸ (Ideal.span {a} : Ideal ℤ) := by
  refine (Submodule.Quotient.equiv _ _ scalarCoords
    ((scalarMatrix a).mulVecLin.map_range_eq_range_of_comp_eq scalarCoords.surjective
      (scalarSquare a))).trans (Submodule.quotEquivOfEq _ _ ?_)
  ext x
  simp [Ideal.mem_span_singleton, dvd_def, eq_comm]

private def zeroCokernel : ((Fin 1 → ℤ) ⧸ (scalarMatrix 0).mulVecLin.range) ≃ₗ[ℤ] ℤ :=
  (scalarQuotient 0).trans ((Submodule.quotEquivOfEq _ ((⊥ : Ideal ℤ) : Submodule ℤ ℤ)
    (by simp : (Ideal.span {(0 : ℤ)} : Ideal ℤ) = ⊥)).trans
      (AlgEquiv.quotientBot ℤ ℤ).toLinearEquiv)

example : Subsingleton (scalarMatrix 2).mulVecLin.ker := by
  have hdet : (scalarMatrix 2).det ≠ 0 := by simp [scalarMatrix]
  rw [LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero hdet)]
  infer_instance

private def twoCokernel : ((Fin 1 → ℤ) ⧸ (scalarMatrix 2).mulVecLin.range) ≃ₗ[ℤ] ZMod 2 :=
  (scalarQuotient 2).trans (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv

/-- The rank-one intersection matrix with weight two presents a group of order two. -/
public theorem TauCeti.PlumbingGraph.natCard_weightTwoCokernel :
    Nat.card ((Fin 1 → ℤ) ⧸ (Matrix.of (fun (_ _ : Fin 1) ↦ (2 : ℤ))).mulVecLin.range) = 2 := by
  change Nat.card ((Fin 1 → ℤ) ⧸ (scalarMatrix 2).mulVecLin.range) = 2
  rw [Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det]
  simp [scalarMatrix]

example : Subsingleton (scalarMatrix 1).mulVecLin.ker := by
  have hdet : (scalarMatrix 1).det ≠ 0 := by simp [scalarMatrix]
  rw [LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero hdet)]
  infer_instance

example : Subsingleton ((Fin 1 → ℤ) ⧸ (scalarMatrix 1).mulVecLin.range) := by
  have hcard : Nat.card ((Fin 1 → ℤ) ⧸ (scalarMatrix 1).mulVecLin.range) = 1 := by
    rw [Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det]
    simp [scalarMatrix]
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

section Boundary

variable {X M N E F : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] {ι : M → X} {f : N → X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (o : HomologicalOrientation M E 4) (hn : finrank ℝ E = 4) (hi : IsOpenEmbedding ι)
  (hif : range ι = (range f)ᶜ) (hf : IsCollared f) (hF : finrank ℝ F + 1 = 4)
  (b : Basis (Fin 1) ℤ (singularHomologyModule ℤ (ULift.{0} ℤ) X 2))
  (h₁ : IsZero (singularHomologyModule ℤ (ULift.{0} ℤ) X 1))

local notation "BP" => TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))
local notation "Q" => o.boundaryIntersectionMatrix hn hi hif hf b

example (hQ : Q = scalarMatrix 0) :
    Nonempty ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 2) ≃ₗ[ℤ] ℤ) ∧ Nonempty ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 1) ≃ₗ[ℤ] ℤ) := by
  have e₂ := o.boundaryHomologyTwoEquivMatrixKernel hn hi hif hf hF b h₁
  have e₁ := o.matrixCokernelEquivBoundaryHomologyOne hn hi hif hf hF b h₁
  rw [hQ] at e₂ e₁
  exact ⟨⟨e₂.trans zeroKernel⟩, ⟨e₁.symm.trans zeroCokernel⟩⟩

example (hQ : Q = scalarMatrix 2) :
    IsZero ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 2)) ∧ Nonempty ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 1) ≃ₗ[ℤ] ZMod 2) ∧ Finite ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 1)) ∧ Nat.card ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 1)) = 2 := by
  have e₁ := o.matrixCokernelEquivBoundaryHomologyOne hn hi hif hf hF b h₁
  rw [hQ] at e₁
  have hdet : (Q).det ≠ 0 := by simp [hQ, scalarMatrix]
  refine ⟨o.isZero_boundaryHomologyTwo hn hi hif hf hF b h₁ hdet,
    ⟨e₁.symm.trans twoCokernel⟩, o.finite_boundaryHomologyOne hn hi hif hf hF b h₁ hdet, ?_⟩
  rw [o.natCard_boundaryHomologyOne hn hi hif hf hF b h₁, hQ]
  simp [scalarMatrix]

example (hQ : Q = scalarMatrix 1) : IsZero ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 1)) ∧ IsZero ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 2)) := by
  apply o.isZero_boundaryHomology_of_isUnit_det hn hi hif hf hF b h₁
  simp [hQ, scalarMatrix]

example [ConnectedSpace N] (hQ : Q = scalarMatrix 1) :
    Nonempty ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 0) ≃ₗ[ℤ] ℤ) ∧ Nonempty ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP 3) ≃ₗ[ℤ] ℤ) ∧
      ∀ k : ℕ, k ≠ 0 → k ≠ 3 → IsZero ((TauCeti.HomologicalOrientation.pairSubspaceHomology BP k)) := by
  apply o.boundary_integralHomologySphere hn hi hif hf hF b h₁
  simp [hQ, scalarMatrix]

example (G : PlumbingGraph (Fin 1)) (hQ : Q = G.intersectionMatrix) :
    G.intersectionCokernel ≃ₗ[ℤ] (TauCeti.HomologicalOrientation.pairSubspaceHomology BP 1) :=
  G.intersectionCokernelEquivBoundaryHomologyOne o hn hi hif hf hF b h₁ hQ

end Boundary
