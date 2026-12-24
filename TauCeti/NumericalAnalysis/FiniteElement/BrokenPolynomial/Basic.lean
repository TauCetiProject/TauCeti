/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# Broken polynomials on a simplicial mesh

Each cell carries an independent polynomial of bounded total degree. Testing against
these families therefore detects equality of polynomial moments on each cell.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- The broken polynomials of total degree at most `k` on a mesh: one polynomial per cell, with
no continuity imposed across facets. -/
def brokenPoly (k : ℕ) : Submodule ℝ (Fin M.numCells → MvPolynomial (Fin d) ℝ) :=
  Submodule.pi univ fun _ ↦ restrictTotalDegree (Fin d) ℝ k

/-- A family of polynomials is a broken polynomial of degree at most `k` iff each of its
polynomials has total degree at most `k`. -/
@[simp]
theorem mem_brokenPoly {k : ℕ} {v : Fin M.numCells → MvPolynomial (Fin d) ℝ} :
    v ∈ M.brokenPoly k ↔ ∀ i, (v i).totalDegree ≤ k := by
  simp [brokenPoly, Submodule.mem_pi, mem_restrictTotalDegree]

/-- Broken polynomials of bounded degree form a finite-dimensional space. -/
instance (k : ℕ) : Module.Finite ℝ (M.brokenPoly k) := by
  rw [brokenPoly]
  exact Module.Finite.equiv (Submodule.piEquiv _).symm

/-- Equality of moments against all broken polynomials is equivalent to equality of the
moments on each cell, by testing with families supported on a single cell. -/
theorem sum_setIntegral_mul_brokenPoly_eq_iff {k : ℕ} {u v : Fin M.numCells → E → ℝ} :
    (∀ q ∈ M.brokenPoly k,
      ∑ i, ∫ x in (M.cell i).closedInterior, u i x * polynomialEvalₗ (Fin d) (q i) x =
      ∑ i, ∫ x in (M.cell i).closedInterior, v i x * polynomialEvalₗ (Fin d) (q i) x) ↔
    ∀ i (q : P), q.totalDegree ≤ k →
      ∫ x in (M.cell i).closedInterior, u i x * polynomialEvalₗ (Fin d) q x =
      ∫ x in (M.cell i).closedInterior, v i x * polynomialEvalₗ (Fin d) q x := by
  constructor
  · intro h i q hq
    have hq' : Pi.single i q ∈ M.brokenPoly k := by
      rw [brokenPoly]
      exact Submodule.le_comap_single_pi (fun _ ↦ restrictTotalDegree (Fin d) ℝ k)
        ((mem_restrictTotalDegree _ _ _).mpr hq)
    have heq := h _ hq'
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at heq
    · simpa using heq
    all_goals intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h q hq
    exact Finset.sum_congr rfl fun i _ ↦ h i (q i) (M.mem_brokenPoly.mp hq i)

end TauCeti.SimplicialMesh
