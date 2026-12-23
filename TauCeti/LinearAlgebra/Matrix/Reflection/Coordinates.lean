/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.Reflection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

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

omit [DecidableEq n] in
/-- Coordinates on the hyperplane `w ⬝ᵥ y = 0` complementary to a vector `u` with `w ⬝ᵥ u = 2`:
a linear map `q` to `ℂⁿ⁻¹` that kills `u` and is bijective on the hyperplane. -/
private theorem exists_hyperplane_coordinates {u w : n → ℂ} (hwu : w ⬝ᵥ u = 2) :
    ∃ q : (n → ℂ) →ₗ[ℂ] Fin (Fintype.card n - 1) → ℂ, q u = 0 ∧
      (∀ y, w ⬝ᵥ y = 0 → q y = 0 → y = 0) ∧ ∀ v, ∃ h, w ⬝ᵥ h = 0 ∧ q h = v := by
  let ℓ : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := (w ⬝ᵥ ·), map_add' := dotProduct_add w,
      map_smul' := fun c y ↦ dotProduct_smul c w y }
  have hℓ (y : n → ℂ) : ℓ y = w ⬝ᵥ y := rfl
  have hrange : LinearMap.range ℓ = ⊤ :=
    LinearMap.range_eq_top.2 fun a ↦ ⟨(a / 2) • u, by rw [hℓ, dotProduct_smul, hwu]; simp⟩
  have hfin : Module.finrank ℂ (LinearMap.ker ℓ) =
      Module.finrank ℂ (Fin (Fintype.card n - 1) → ℂ) := by
    have := LinearMap.finrank_range_add_finrank_ker ℓ
    have h1 : Module.finrank ℂ (LinearMap.range ℓ) = 1 := by
      rw [hrange, finrank_top, Module.finrank_self]
    have h2 : Module.finrank ℂ (n → ℂ) = Fintype.card n := Module.finrank_fintype_fun_eq_card ℂ
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  let ψ := LinearEquiv.ofFinrankEq _ _ hfin
  -- the projection `p y = y - (w ⬝ᵥ y / 2) u` onto the hyperplane along `u`
  let p : (n → ℂ) →ₗ[ℂ] LinearMap.ker ℓ := LinearMap.codRestrict _
    (LinearMap.id - LinearMap.smulRight ((1 / 2 : ℂ) • ℓ) u) fun y ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply, hℓ, hℓ, hwu, smul_eq_mul,
        smul_eq_mul]
      ring
  have hp (y : n → ℂ) : (p y : n → ℂ) = y - ((1 / 2 : ℂ) * (w ⬝ᵥ y)) • u := rfl
  refine ⟨ψ.toLinearMap ∘ₗ p, ?_, fun y hy h ↦ ?_, fun v ↦ ⟨ψ.symm v, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
    exact Subtype.ext <| by rw [hp, hwu, Submodule.coe_zero]; module
  · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff] at h
    simpa [hp, hy] using congrArg Subtype.val h
  · exact LinearMap.mem_ker.1 (ψ.symm v).property
  · have hh : w ⬝ᵥ ((ψ.symm v : LinearMap.ker ℓ) : n → ℂ) = 0 :=
      LinearMap.mem_ker.1 (ψ.symm v).property
    have hpv : p (ψ.symm v : n → ℂ) = ψ.symm v :=
      Subtype.ext <| by rw [hp, hh, mul_zero, zero_smul, sub_zero]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hpv, LinearEquiv.apply_symm_apply]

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
  obtain ⟨q, hqu, hqinj, hqsurj⟩ := exists_hyperplane_coordinates hwu
  -- complex conjugation, as a real-linear map
  let σ : (Fin (Fintype.card n - 1) → ℂ) →ₗ[ℝ] (Fin (Fintype.card n - 1) → ℂ) :=
    { toFun := star, map_add' := star_add, map_smul' := fun r v ↦ by
        ext i
        simp [Complex.conj_ofReal] }
  let ℓ : (n → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun y ↦ (1 / 2 : ℂ) * (w ⬝ᵥ y),
      map_add' := fun y y' ↦ by rw [dotProduct_add, mul_add],
      map_smul' := fun r y ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, dotProduct_smul, smul_eq_mul, Complex.real_smul]
        ring }
  let F : (n → ℂ) →ₗ[ℝ] ℂ × (Fin (Fintype.card n - 1) → ℂ) := ℓ.prod (σ ∘ₗ q.restrictScalars ℝ)
  have hF (y : n → ℂ) : F y = ((1 / 2 : ℂ) * (w ⬝ᵥ y), star (q y)) := rfl
  refine ⟨F, ⟨fun y y' h ↦ ?_, fun ⟨a, v⟩ ↦ ?_⟩, fun y ↦ ?_, fun c y ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_sub, hF, Prod.mk_eq_zero, star_eq_zero] at h
    exact sub_eq_zero.1 (hqinj _ ((mul_eq_zero.1 h.1).resolve_left (by norm_num)) h.2)
  · obtain ⟨h, hh, hqh⟩ := hqsurj (star v)
    refine ⟨a • u + h, ?_⟩
    rw [hF, map_add, map_smul, hqu, smul_zero, zero_add, hqh, star_star, dotProduct_add,
      dotProduct_smul, hwu, hh, smul_eq_mul]
    simp only [add_zero, Prod.mk.injEq, and_true]
    ring
  · rw [hF, hF, sub_mulVec, vecMulVec_mulVec, one_mulVec, op_smul_eq_smul, map_smul, map_sub,
      map_smul, hqu, smul_zero, zero_sub, star_smul, star_neg, smul_neg, ← neg_smul,
      dotProduct_smul, dotProduct_sub, dotProduct_smul, hwu, smul_eq_mul, smul_eq_mul, Prod.smul_mk,
      smul_eq_mul]
    congr 1
    · ring
    · simp
  · rw [hF, hF, map_smul, star_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    ring

end Matrix.IsNegReflection
