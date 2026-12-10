/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthogonal product coordinates in codimension one

A chosen unit normal makes the normal coordinate the signed height. The other
coordinate is the orthogonal projection onto the horizontal subspace.
-/

public noncomputable section

open Module
open scoped InnerProductSpace

namespace TauCeti

/-- In codimension one, a unit normal and a horizontal subspace give product coordinates
whose first coordinate is the signed height and whose second coordinate is the orthogonal
projection. -/
theorem exists_normalGraphCoordinates {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) (hS : finrank ℝ Sᗮ = 1)
    (ν : Sᗮ) (hν : ‖ν‖ = 1) :
    ∃ e : WithLp 2 (ℝ × S) ≃ₗᵢ[ℝ] V,
      ∀ z, (e.symm z).fst = ⟪(ν : V), z⟫_ℝ ∧ (e.symm z).snd = S.orthogonalProjectionOnto z := by
  let j₀ : ℝ →ₗᵢ[ℝ] Sᗮ :=
    { toLinearMap := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight ν
      norm_map' := by intro t; simp [norm_smul, hν] }
  have hj : Function.Surjective j₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hS])
      (f := j₀.toLinearMap)).1 j₀.injective
  let j := LinearIsometryEquiv.ofSurjective j₀ hj
  have hj₁ : j 1 = ν := by change (1 : ℝ) • ν = ν; exact one_smul _ _
  let e := (S.orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ S) j.symm)).trans
      (LinearIsometryEquiv.withLpProdComm 2 ℝ S ℝ)
  refine ⟨e.symm, fun z ↦ ⟨?_, ?_⟩⟩
  · change (e z).fst = _
    have he : (e z).fst = j.symm (Sᗮ.orthogonalProjectionOnto z) := by
      simp [e]
    rw [he, ← Sᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left ν z, ← hj₁]
    have hi := j.inner_map_map (1 : ℝ) (j.symm (Sᗮ.orthogonalProjectionOnto z))
    rw [j.apply_symm_apply] at hi
    simpa using hi.symm
  · change (e z).snd = _
    simp [e]

end TauCeti
