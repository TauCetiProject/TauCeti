/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Complexification

/-!
# Detecting complex linearity on the holomorphic subspace

For a real-linear map it suffices to test the complexification on the `i`-eigenspace.
Indeed, the vectors `v - i Jv` there record both the real vector and its image under the
complex structure. This gives a fibrewise test for the differential of a holomorphic map.
-/

public section

namespace TauCeti

open Module.End

/-- A real-linear map intertwines two almost complex structures exactly when its
complexification carries vectors of type `(1,0)` to vectors of type `(1,0)`. -/
theorem isComplexLinearMap_iff_mapsTo_eigenspace_I
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (J : AlmostComplexStructure V) (K : AlmostComplexStructure W) (f : V →ₗ[ℝ] W) :
    IsComplexLinearMap J K f ↔ Set.MapsTo (f.baseChange ℂ)
      (eigenspace (J.toLinearMap.baseChange ℂ) Complex.I)
      (eigenspace (K.toLinearMap.baseChange ℂ) Complex.I) := by
  constructor
  · intro hf
    apply mapsTo_genEigenspace_of_comp _ _ Complex.I 1
    simpa only [LinearMap.baseChange_comp] using (congrArg (LinearMap.baseChange ℂ) hf).symm
  · intro h
    refine (isComplexLinearMap_iff_apply J K f).mpr fun v ↦ ?_
    have hv := h ((J.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff v (-J v)).mpr rfl)
    simp only [map_add, LinearMap.baseChange_tmul, map_neg] at hv
    exact neg_injective ((K.one_tmul_add_I_tmul_mem_eigenspace_baseChange_I_iff _ _).mp hv)

end TauCeti
