/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic

/-!
# The conductor of a finite morphism of spectra

For a ring map `f : A ⟶ B` with `Spec B ⟶ Spec A` finite, the conductor ideal sheaf of
`Spec.map f` is the ideal sheaf on `Spec A` of the conductor of `A → B`
(`AlgebraicGeometry.Scheme.Hom.conductor_Spec_map`). This is
`AlgebraicGeometry.Scheme.Hom.conductor_of_isAffine` read through the identifications
`Γ(Spec A, ⊤) ≅ A` and `Γ(Spec B, ⊤) ≅ B`. It turns conductor calculations for blowup charts
and other affine models into ring-level conductor calculations.

The statement is adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Conductor.lean
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The conductor ideal sheaf of a finite morphism of spectra `Spec.map f` is the ideal sheaf
of the conductor of the ring map `f`. -/
theorem conductor_Spec_map {A B : CommRingCat.{u}} (f : A ⟶ B) [IsFinite (Spec.map f)] :
    (Spec.map f).conductor = IdealSheafData.ofIdealTop
      (letI := f.hom.toAlgebra
       (TauCeti.Algebra.conductor A B).map (Scheme.ΓSpecIso A).inv.hom) := by
  let := f.hom.toAlgebra
  let := (Spec.map f).appTop.hom.toAlgebra
  rw [conductor_of_isAffine]
  congr 1
  let eA := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  let eB := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  -- the global sections of `Spec.map f` are `f`, transported along `eA` and `eB`
  have hn (a : A) : algebraMap Γ(Spec A, ⊤) Γ(Spec B, ⊤) (eA.symm a) =
      eB.symm (algebraMap A B a) :=
    (congrArg (fun g : A ⟶ Γ(Spec B, ⊤) ↦ g a) (Scheme.ΓSpecIso_inv_naturality f)).symm
  have hmap : (TauCeti.Algebra.conductor A B).map (Scheme.ΓSpecIso A).inv.hom =
      (TauCeti.Algebra.conductor A B).comap eA.toRingHom :=
    Ideal.map_symm eA
  rw [hmap]
  ext r
  simp only [Ideal.mem_comap, TauCeti.Algebra.mem_conductor_iff, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  constructor
  · intro h b
    obtain ⟨c, hc⟩ := h (eB.symm b)
    refine ⟨eA c, eB.symm.injective ?_⟩
    simpa only [map_mul, ← hn, RingEquiv.symm_apply_apply] using hc
  · intro h b
    obtain ⟨c, hc⟩ := h (eB b)
    refine ⟨eA.symm c, ?_⟩
    simpa only [map_mul, ← hn, RingEquiv.symm_apply_apply] using congrArg eB.symm hc

end AlgebraicGeometry.Scheme.Hom
