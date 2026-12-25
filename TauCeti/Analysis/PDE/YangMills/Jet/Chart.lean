/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Block
public import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Choosing the time and spatial directions locally

At one point diagonalize the inverse metric by a change of cotangent basis. Keep that
change fixed nearby. Only nonvanishing of the pivots and the determinant is propagated,
so the metric need not admit a single diagonalizing basis on a neighbourhood.
-/

public section

namespace TauCeti.YangMillsJet

open Matrix Sum Filter Topology
open scoped Matrix

variable {σ 𝕜 : Type*} [Fintype σ] [DecidableEq σ] [Field 𝕜]

local notation "τ" => Sum.inl (α := Unit) (β := σ) ()

/-- After a constant change of cotangent basis, both pivots stay nonzero near the base
point, simultaneously for every choice of first spatial direction. -/
theorem exists_eventually_regular_leaders [Invertible (2 : 𝕜)] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T1Space 𝕜] {X : Type*} [TopologicalSpace X]
    {g : X → Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜} {x : X}
    (hg : ContinuousAt g x) (hs : (g x).IsSymm) (hn : IsUnit (g x)) :
    ∃ P : Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜, IsUnit P ∧
      ∀ᶠ y in 𝓝 x,
        let G := Pᵀ * g y * P
        G τ τ ≠ 0 ∧ ∀ p : σ, G.borderedMinors p p ≠ 0 ∧
          ∀ ρ : 𝕜, ρ ≠ 0 → (ρ • principalMatrix G (leaderAxis p)).det ≠ 0 := by
  obtain ⟨P, d, hp, he⟩ := hs.exists_isUnit_transpose_mul_mul_eq_diagonal
  refine ⟨P, hp, ?_⟩
  let G := fun y ↦ Pᵀ * g y * P
  have hG : ContinuousAt G x := (continuousAt_const.mul hg).mul continuousAt_const
  have hu : IsUnit (G x) := (((isUnit_transpose _).mpr hp).mul hn).mul hp
  have hd : ∀ i, d i ≠ 0 := fun i ↦
    ((isUnit_diagonal.mp (show IsUnit (diagonal d) by rw [← he]; exact hu)).apply i).ne_zero
  have hentry (i j) : ContinuousAt (fun y ↦ G y i j) x :=
    ((continuous_id.matrix_elem i j).continuousAt.comp hG)
  have ha : ∀ᶠ y in 𝓝 x, G y τ τ ≠ 0 :=
    (hentry τ τ).eventually_ne (by simpa [G, he] using hd τ)
  have hb : ∀ᶠ y in 𝓝 x, ∀ p : σ, (G y).borderedMinors p p ≠ 0 := by
    refine eventually_all.mpr fun p ↦ ?_
    simp only [← principalMatrix_spatial p _ p p, principalMatrix_apply, leaderAxis_inr]
    refine (((hentry τ τ).mul (hentry (inr p) (inr p))).sub
      ((hentry τ (inr p)).mul (hentry (inr p) τ))).eventually_ne ?_
    simpa [G, he, diagonal_apply] using mul_ne_zero (hd τ) (hd (inr p))
  have hc : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp hG).eventually_ne
      ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  filter_upwards [ha, hb, hc] with y hy hb' hc'
  refine ⟨hy, fun p ↦ ⟨hb' p, fun ρ hρ ↦ ?_⟩⟩
  change (ρ • principalMatrix (G y) (leaderAxis p)).det ≠ 0
  rw [det_smul, det_principalMatrix_leaderAxis]
  exact mul_ne_zero (pow_ne_zero _ hρ)
    (mul_ne_zero (hb' p) (mul_ne_zero (pow_ne_zero _ hy) hc'))

end TauCeti.YangMillsJet
