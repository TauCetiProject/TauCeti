/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.LinearAlgebra.Dual.Line

/-!
# Coordinates adapted to a negative reflection

A negative reflection `J` of `ℂⁿ` (`Matrix.IsNegReflection`) is `1` on a line and `-1` on a
complementary hyperplane, so `y ↦ i J y` is a complex structure on the real space `ℂⁿ` that agrees
with multiplication by `i` on the line and with multiplication by `-i` on the hyperplane. This file
gives real-linear coordinates `ℂⁿ ≅ ℂ × ℂⁿ⁻¹`, a coordinate along the line and the complex
conjugates of coordinates on the hyperplane, in which `i J` becomes multiplication by `i`: in them,
multiplication by `c ∈ ℂ` is `c` on the first factor and `conj c` on the second.

## Main results

* `Matrix.IsNegReflection.exists_bijective_coordinates`: the coordinates above.

## References

* The coordinates are those of the field `exists_std_equiv` of `New.ThetaTori.ThetaTorus` in
  `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  where they are part of the data of a theta torus.
-/

public section

open Complex Matrix

namespace Matrix.IsNegReflection

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

/-- **Coordinates for a negative reflection.** For a negative reflection `J` of `ℂⁿ`, there are
real-linear coordinates `ℂⁿ ≅ ℂ × ℂⁿ⁻¹` in which `y ↦ i J y` is multiplication by `i` and
multiplication by `c ∈ ℂ` is `c` on the first factor and `conj c` on the second: the first
coordinate is along the line where `J = 1`, the second is the complex conjugate of coordinates on
the hyperplane where `J = -1`. -/
theorem exists_bijective_coordinates (hJ : J.IsNegReflection) :
    ∃ F : (n → ℂ) →ₗ[ℝ] ℂ × (Fin (Fintype.card n - 1) → ℂ), Function.Bijective F ∧
      (∀ y, F (I • J *ᵥ y) = I • F y) ∧
        ∀ (c : ℂ) y, F (c • y) = (c * (F y).1, star c • (F y).2) := by
  obtain ⟨u, w, hwu, rfl⟩ := isNegReflection_iff.mp hJ
  -- complex coordinates along `u` and on the hyperplane `w ⬝ᵥ y = 0`
  have hu : dotProductBilin ℂ ℂ w u ≠ 0 := by simp [hwu]
  have hcard : Module.finrank ℂ (n → ℂ) =
      Module.finrank ℂ (Fin (Fintype.card n - 1) → ℂ) + 1 := by
    have : Nonempty n := by
      by_contra! h
      simp [dotProduct] at hwu
    have := Fintype.card_pos (α := n)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    lia
  obtain ⟨e, heu, he⟩ :=
    Module.Dual.exists_linearEquiv_prod_of_apply_ne_zero (dotProductBilin ℂ ℂ w) hu hcard
  -- conjugate the coordinates on the hyperplane
  let F := e.restrictScalars ℝ ≪≫ₗ (LinearEquiv.refl ℝ ℂ).prodCongr
    (starL' ℝ : (Fin (Fintype.card n - 1) → ℂ) ≃L[ℝ] _).toLinearEquiv
  have hF (y : n → ℂ) : F y = ((e y).1, star (e y).2) := by simp [F]
  -- `J y = (w ⬝ᵥ y) u - y` has the coordinates of `y`, with the sign changed on the hyperplane
  have hJy (y : n → ℂ) : e ((vecMulVec u w - 1) *ᵥ y) = ((e y).1, -(e y).2) := by
    have hy : w ⬝ᵥ y = (e y).1 * 2 := by simpa [hwu] using he y
    have : (vecMulVec u w - 1) *ᵥ y = (w ⬝ᵥ y) • u - y := by
      simp [sub_mulVec, vecMulVec_mulVec]
    rw [this, map_sub, map_smul, heu, hy]
    ext
    · simp
      ring
    · simp
  refine ⟨F.toLinearMap, F.bijective, fun y ↦ ?_, fun c y ↦ ?_⟩
  · simp only [LinearEquiv.coe_toLinearMap, hF, map_smul, hJy]
    ext <;> simp
  · simp [hF]

end Matrix.IsNegReflection
