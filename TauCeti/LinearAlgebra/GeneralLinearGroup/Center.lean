/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The centre of the group of linear automorphisms

Let `V` be a free module over a commutative ring `R`. The central elements of the group
`V ≃ₗ[R] V` are the multiplications by units of `R`. For rank at least two we use
`LinearMap.commute_transvections_iff_of_basis`. In lower rank we use the matrix group
`Matrix.GeneralLinearGroup.center_eq_range_scalar` criterion.

## Main result

* `LinearEquiv.mem_center_iff_exists_units_smul`: an automorphism of `V` is central if and only if
  it is the multiplication by a unit.
-/

public section

namespace LinearEquiv

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]

/-- **The centre of the general linear group of a free module**: a linear automorphism is
central if and only if it is the multiplication by a unit of the ring. -/
theorem mem_center_iff_exists_units_smul {e : V ≃ₗ[R] V} :
    e ∈ Subgroup.center (V ≃ₗ[R] V) ↔ ∃ u : Rˣ, ∀ v, e v = u • v := by
  classical
  constructor
  · intro he
    let b := Module.Free.chooseBasis R V
    rcases subsingleton_or_nontrivial (Module.Free.ChooseBasisIndex R V) with h | h
    · let := Fintype.ofFinite (Module.Free.ChooseBasisIndex R V)
      have hφ : b.toGL e ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 fun g ↦ by
        rw [← b.toGL.apply_symm_apply g, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 he]
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hφ
      obtain ⟨u, hu⟩ := hφ
      rw [← b.toGL_smulOfUnit] at hu
      exact ⟨u, fun v ↦ by rw [← b.toGL.injective hu, smulOfUnit_apply, Units.smul_def]⟩
    have scalar (g : V ≃ₗ[R] V) (hg : g ∈ Subgroup.center (V ≃ₗ[R] V)) :
        ∃ a : R, ∀ v, g v = a • v := by
      obtain ⟨a, ha⟩ := LinearMap.commute_transvections_iff_of_basis b
        (f := g.toLinearMap) fun i j r hij ↦ by
          have hz : b.coord i (r • b j) = 0 := by simp [hij]
          have hc := Subgroup.mem_center_iff.1 hg (LinearEquiv.transvection hz)
          apply LinearMap.ext
          intro v
          simpa only [LinearEquiv.transvection.apply,
            LinearMap.transvection.apply, LinearEquiv.coe_toLinearMap, mul_apply_eq_comp] using
            (DFunLike.congr_fun hc v).symm
      exact ⟨a.val, fun v ↦ by
        simpa [Subring.smul_def] using LinearMap.congr_fun ha v⟩
    obtain ⟨a, ha⟩ := scalar e he
    obtain ⟨c, hc⟩ := scalar e⁻¹ (Subgroup.inv_mem _ he)
    have hca : c * a = 1 := by
      let i := Classical.arbitrary (Module.Free.ChooseBasisIndex R V)
      have hv : e⁻¹ (e (b i)) = b i := e.symm_apply_apply _
      rw [ha, hc, smul_smul] at hv
      simpa using congrArg (b.coord i) hv
    exact ⟨⟨a, c, (mul_comm a c).trans hca, hca⟩, fun v ↦ by rw [ha, Units.smul_def]⟩
  · rintro ⟨u, hu⟩
    exact Subgroup.mem_center_iff.2 fun g ↦ LinearEquiv.ext fun v ↦ by
      simp [hu, Units.smul_def]

end LinearEquiv
