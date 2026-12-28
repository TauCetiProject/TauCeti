/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.LinearAlgebra.Pi

/-!
# The global Raviart–Thomas space

Local Raviart–Thomas fields with matching normal traces form a finite-dimensional
space on the mesh. Their cellwise divergences belong to the broken polynomial space
of the same degree.
-/

public section

noncomputable section

open MvPolynomial Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "P" => MvPolynomial (Fin d) ℝ

/-- Global Raviart–Thomas fields of degree `k`. The two normal components on a shared
facet are compared using the same normal, pointing out of the first cell. -/
def rtFamilies (k : ℕ) : Submodule ℝ (Fin M.numCells → Fin d → P) where
  carrier := {v | (∀ i, v i ∈ raviartThomas (Fin d) ℝ k) ∧
    ∀ i a j, M.neighbor i a = some j →
      EqOn (normalComp (v i) ((M.cell i).facetNormal a))
        (normalComp (v j) ((M.cell i).facetNormal a))
        ((M.cell i).faceOpposite a).closedInterior}
  zero_mem' := ⟨fun _ ↦ zero_mem _, fun _ _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro v w ⟨hv, hvn⟩ ⟨hw, hwn⟩
    refine ⟨fun i ↦ add_mem (hv i) (hw i), fun i a j hj x hx ↦ ?_⟩
    simp only [Pi.add_apply, normalComp_add, hvn i a j hj hx, hwn i a j hj hx]
  smul_mem' := by
    rintro c v ⟨hv, hvn⟩
    refine ⟨fun i ↦ Submodule.smul_mem _ c (hv i), fun i a j hj x hx ↦ ?_⟩
    simp only [Pi.smul_apply, normalComp_smul, hvn i a j hj hx]

variable {k : ℕ} {σ : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}

/-- Membership amounts to the cellwise shape condition and equality of normal traces. -/
@[simp] theorem mem_rtFamilies :
    σ ∈ M.rtFamilies k ↔ (∀ i, σ i ∈ raviartThomas (Fin d) ℝ k) ∧
      ∀ i a j, M.neighbor i a = some j →
        EqOn (normalComp (σ i) ((M.cell i).facetNormal a))
          (normalComp (σ j) ((M.cell i).facetNormal a))
          ((M.cell i).faceOpposite a).closedInterior := (Iff.rfl)

instance (k : ℕ) : Module.Finite ℝ (M.rtFamilies k) := by
  let V := Submodule.pi (univ : Set (Fin M.numCells)) fun _ ↦ raviartThomas (Fin d) ℝ k
  have : Module.Finite ℝ V := Module.Finite.equiv (Submodule.piEquiv _).symm
  have h : M.rtFamilies k ≤ V := fun _ hv ↦
    Submodule.mem_pi.mpr fun i _ ↦ (M.mem_rtFamilies.mp hv).1 i
  exact Submodule.finiteDimensional_of_le h

omit [NeZero d] in
/-- The divergence of a cellwise Raviart–Thomas field is a discrete pressure. -/
theorem polyDivergence_mem_brokenPoly
    (hσ : ∀ i, σ i ∈ raviartThomas (Fin d) ℝ k) :
    (fun i ↦ polyDivergence (σ i)) ∈ M.brokenPoly k := by
  refine M.mem_brokenPoly.mpr fun i ↦ (mem_restrictTotalDegree _ _ _).mp ?_
  exact map_polyDivergence_raviartThomas_le k ⟨σ i, hσ i, rfl⟩

end TauCeti.SimplicialMesh
