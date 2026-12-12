/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.LocalRing.ResidueField.Pi

/-!
# General linear group action and reduction to the residue field

Inverse images under coordinatewise residue reduction commute with the column action of
an invertible matrix (`Matrix.GeneralLinearGroup.comap_residuePi_map_mulVecLin`).
-/

public section

namespace Matrix.GeneralLinearGroup

open IsLocalRing

/-- The pullback of a residue submodule translated by the reduction of `g` is the translate
of its pullback by `g`, with both actions given by multiplication on column vectors. -/
theorem comap_residuePi_map_mulVecLin {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (g : GL ι R) (P : Submodule (ResidueField R) (ι → ResidueField R)) :
    (P.map (g.val.map (residue R)).mulVecLin).comap (residuePi R ι) =
      (P.comap (residuePi R ι)).map g.val.mulVecLin := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨y, hy, h⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hv)
    have hred : residuePi R ι (g⁻¹.val *ᵥ v) = y := by
      rw [residuePi_mulVec, ← h, Matrix.mulVecLin_apply]
      simp only [Matrix.coe_units_inv, Matrix.mulVec_mulVec, coe_map_inv_mul_map, Matrix.one_mulVec]
    refine Submodule.mem_map.mpr ⟨g⁻¹.val *ᵥ v, ?_, ?_⟩
    · rwa [Submodule.mem_comap, hred]
    · simp [Matrix.mulVec_mulVec]
  · rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, residuePi_mulVec]
    exact Submodule.mem_map_of_mem hv

end Matrix.GeneralLinearGroup
