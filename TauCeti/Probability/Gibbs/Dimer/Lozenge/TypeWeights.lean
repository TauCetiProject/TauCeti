/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.HexGraph
public import TauCeti.Probability.Gibbs.Dimer.Specification
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Lozenge type weights give the uniform dimer specification

On the full hexagonal graph, positive weights depending only on the lattice edge direction
are a vertex gauge transform of unit weights. Hence all of these weights give the same finite
completion laws, dimer specification, and dimer Gibbs measures.
-/

public section

open MeasureTheory

namespace TauCeti

/-- A lozenge type weight assigns `w k` to the dual of a lattice edge of direction
`k`. -/
noncomputable def lozengeTypeWeight (w : Fin 3 → ℝ) (e : hexGraph.edgeSet) : ℝ :=
  w (TriEdge.equivHexGraphEdgeSet.symm e).k

@[simp]
theorem lozengeTypeWeight_equivHexGraphEdgeSet (w : Fin 3 → ℝ) (e : TriEdge) :
    lozengeTypeWeight w (TriEdge.equivHexGraphEdgeSet e) = w e.k := by
  simp [lozengeTypeWeight]

theorem lozengeTypeWeight_pos {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) (e : hexGraph.edgeSet) :
    0 < lozengeTypeWeight w e :=
  hw _

/-- Positive type weights on the full hexagonal graph are gauge equivalent to unit weights.
At a face based at `(x,y)`, use `A^x B^y` times the third weight on white faces and its reciprocal
without the third weight on black faces. The shifts of the face bases produce the weight ratios
`B` for direction `0` and `A⁻¹` for direction `1`. -/
theorem exists_gaugeWeight_one_eq_lozengeTypeWeight {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    ∃ g : TriFace → ℝ, (∀ f, 0 < g f) ∧ hexGraph.gaugeWeight 1 g = lozengeTypeWeight w := by
  let A := w 2 / w 1
  let B := w 0 / w 2
  let g (f : TriFace) :=
    if f.isWhite then w 2 * (A ^ f.v.1 * B ^ f.v.2) else (A ^ f.v.1 * B ^ f.v.2)⁻¹
  have hA : 0 < A := div_pos (hw 2) (hw 1)
  have hB : 0 < B := div_pos (hw 0) (hw 2)
  refine ⟨g, ?_, ?_⟩
  · intro f
    have hx := zpow_pos hA f.v.1
    have hy := zpow_pos hB f.v.2
    dsimp only [g]
    split
    · exact mul_pos (hw 2) (mul_pos hx hy)
    · exact inv_pos.mpr (mul_pos hx hy)
  · funext e
    obtain ⟨⟨⟨x, y⟩, k⟩, rfl⟩ := TriEdge.equivHexGraphEdgeSet.surjective e
    rw [lozengeTypeWeight_equivHexGraphEdgeSet, SimpleGraph.gaugeWeight_apply,
      TriEdge.coe_equivHexGraphEdgeSet, TriEdge.dualEdge_def]
    change 1 * (g (TriEdge.whiteFace ⟨(x, y), k⟩) *
      g (TriEdge.blackFace ⟨(x, y), k⟩)) = w k
    have hAx := (zpow_pos hA x).ne'
    have hBy := (zpow_pos hB y).ne'
    fin_cases k
    all_goals
      simp [g, Prod.sub_def,
        zpow_sub_one₀ hA.ne', zpow_sub_one₀ hB.ne']
    · field_simp [hAx, hBy, hB.ne']
      dsimp [B]
      field_simp [(hw 2).ne']
    · field_simp [hAx, hBy, hA.ne']
      dsimp [A]
      field_simp [(hw 1).ne']
    · field_simp [hAx, hBy]

/-- On every finite edge window, positive lozenge type weights give the uniform completion law. -/
theorem dimerBoltzmann_lozengeTypeWeight {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k)
    (F : Finset hexGraph.edgeSet) (ω : hexGraph.edgeSet → Bool) :
    hexGraph.dimerBoltzmann (lozengeTypeWeight w) F ω = hexGraph.dimerBoltzmann 1 F ω := by
  obtain ⟨g, hg, h⟩ := exists_gaugeWeight_one_eq_lozengeTypeWeight hw
  rw [← h, SimpleGraph.dimerBoltzmann_gaugeWeight _ hg]

/-- A positive lozenge type weight gives the same dimer specification as unit weights. -/
theorem dimerSpecification_lozengeTypeWeight (Γ : Type*) [Group Γ] [MulAction Γ hexGraph.edgeSet]
    (hΓ : ∀ a : Γ, ∃ φ : hexGraph ≃g hexGraph, ∀ e, a • e = φ.mapEdgeSet e)
    {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    SimpleGraph.dimerSpecification Γ hΓ (lozengeTypeWeight_pos hw) =
      SimpleGraph.dimerSpecification Γ hΓ (fun _ ↦ zero_lt_one) := by
  ext F ω S _
  simp only [SimpleGraph.dimerSpecification_kernel, SimpleGraph.dimerKernel_apply,
    dimerBoltzmann_lozengeTypeWeight hw]
  rfl

/-- The dimer Gibbs measures of the hexagonal graph do not depend on the positive type weights. -/
theorem isDimerGibbs_lozengeTypeWeight_iff {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k)
    {μ : Measure (hexGraph.edgeSet → Bool)} :
    hexGraph.IsDimerGibbs (lozengeTypeWeight w) μ ↔ hexGraph.IsDimerGibbs 1 μ := by
  obtain ⟨g, hg, h⟩ := exists_gaugeWeight_one_eq_lozengeTypeWeight hw
  rw [← h, SimpleGraph.isDimerGibbs_gaugeWeight_iff hg]

end TauCeti
