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
of the same degree. In particular, local bubbles have zero normal trace on
every facet, so any family of them is conforming.
-/

public section

noncomputable section

open MvPolynomial Set

namespace Affine.Simplex

open TauCeti

variable {ι : Type*} [Fintype ι] {d k : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

local notation "P" => MvPolynomial ι ℝ

/-- The subspace of Raviart–Thomas fields whose normal trace vanishes on every facet. -/
def raviartThomasBubble (k : ℕ) : Submodule ℝ (ι → P) where
  carrier := {v | v ∈ raviartThomas ι ℝ k ∧ ∀ i,
    EqOn (normalComp v (K.facetNormal i)) 0 (K.faceOpposite i).closedInterior}
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ normalComp_zero _ _⟩
  add_mem' := by
    rintro v w ⟨hv, hvn⟩ ⟨hw, hwn⟩
    exact ⟨add_mem hv hw, fun i x hx ↦ by simp [hvn i hx, hwn i hx]⟩
  smul_mem' := by
    rintro c v ⟨hv, hvn⟩
    exact ⟨Submodule.smul_mem _ c hv, fun i x hx ↦ by simp [hvn i hx]⟩

/-- Membership is the shape condition together with zero normal trace. -/
@[simp] theorem mem_raviartThomasBubble {v : ι → P} :
    v ∈ K.raviartThomasBubble k ↔ v ∈ raviartThomas ι ℝ k ∧ ∀ i,
      EqOn (normalComp v (K.facetNormal i)) 0 (K.faceOpposite i).closedInterior := Iff.rfl

/-- Forgetting the trace condition gives a local Raviart–Thomas field. -/
theorem raviartThomasBubble_le (k : ℕ) : K.raviartThomasBubble k ≤ raviartThomas ι ℝ k :=
  fun _ hv ↦ (K.mem_raviartThomasBubble.mp hv).1

instance (k : ℕ) : Module.Finite ℝ (K.raviartThomasBubble k) :=
  Submodule.finiteDimensional_of_le (K.raviartThomasBubble_le k)

end Affine.Simplex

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

/-- Independently chosen cell bubbles form a conforming flux. -/
theorem mem_rtFamilies_of_mem_raviartThomasBubble
    (hv : ∀ i, σ i ∈ (M.cell i).raviartThomasBubble k) :
    σ ∈ M.rtFamilies k := by
  have hn (i) := ((M.cell i).mem_raviartThomasBubble.mp (hv i)).2
  refine M.mem_rtFamilies.mpr ⟨fun i ↦ (M.cell i).raviartThomasBubble_le k (hv i), ?_⟩
  intro i a j hj x hx
  rw [M.neighbor_def, Option.map_eq_some_iff] at hj
  obtain ⟨⟨j, b⟩, hb, rfl⟩ := hj
  have hx' : x ∈ ((M.cell j).faceOpposite b).closedInterior := by
    rwa [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb]
  have hz := hn j b hx'
  rw [M.facetNormal_eq_neg_of_neighborFacet_eq_some hb, normalComp_neg_dir, Pi.zero_apply,
    neg_eq_zero] at hz
  rw [hn i a hx, hz, Pi.zero_apply]

omit [NeZero d] in
/-- The divergence of a cellwise Raviart–Thomas field is a discrete pressure. -/
theorem polyDivergence_mem_brokenPoly
    (hσ : ∀ i, σ i ∈ raviartThomas (Fin d) ℝ k) :
    (fun i ↦ polyDivergence (σ i)) ∈ M.brokenPoly k := by
  refine M.mem_brokenPoly.mpr fun i ↦ (mem_restrictTotalDegree _ _ _).mp ?_
  exact map_polyDivergence_raviartThomas_le k ⟨σ i, hσ i, rfl⟩

end TauCeti.SimplicialMesh
