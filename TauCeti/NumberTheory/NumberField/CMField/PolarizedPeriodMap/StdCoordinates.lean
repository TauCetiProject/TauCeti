/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Matrix.Reflection.Coordinates

/-!
# Standard coordinates on a theta torus

A theta torus `Y = (β_Y, Q, B)` on `V` (`TauCeti.PolarizedPeriodMap.IsThetaTorus`) is a polarized
period map for `(g, ℓ)` with `ℓ` a negative reflection. Its period map `Q` carries the period
structure of `ℓ` (`i ℓ` in the coordinate `φ₀`, `i` in the others) to multiplication by `i`, so
the coordinates of `Matrix.IsNegReflection.exists_bijective_coordinates` in the coordinate `φ₀`
give complex coordinates `V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` (`StdCoordinates`) in which
`c ∈ E` acts by `φ₀(c)`, `conj φ₀(c)` and `φ(c)`.

## Main definitions

* `TauCeti.PolarizedPeriodMap.StdCoordinates Φ φ₀ n`: the space `(ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ`.

## Main results

* `TauCeti.PolarizedPeriodMap.IsThetaTorus.exists_std_equiv`: the complex coordinates above.

## References

* Adapted from the field `exists_std_equiv` of `New.ThetaTori.ThetaTorus` in
  `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  where the coordinates are part of the data of a theta torus; here they are constructed.
-/

public section

open Complex Matrix NumberField

namespace TauCeti.PolarizedPeriodMap

open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **standard coordinates** `(ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` of a theta torus. -/
abbrev StdCoordinates (Φ : CMType E) (φ₀ : Φ) (n : Type*) [Fintype n] : Type _ :=
  (ℂ × (Fin (Fintype.card n - 1) → ℂ)) × ({φ : Φ // φ ≠ φ₀} → n → ℂ)

/-- **Standard coordinates on a theta torus.** A theta torus has complex coordinates
`V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` in which `c ∈ E` acts by `φ₀(c)`, `conj φ₀(c)` and `φ(c)`. -/
theorem IsThetaTorus.exists_std_equiv {x : PolarizedPeriodMap D g ℓ V} (hx : x.IsThetaTorus) :
    ∃ e : V ≃ₗ[ℂ] StdCoordinates Φ φ₀ n, ∀ (c : E) (v : V),
      e (x.scalarAction c v) =
        (((φ₀ : E →+* ℂ) c * (e v).1.1, star ((φ₀ : E →+* ℂ) c) • (e v).1.2),
          fun φ : {φ : Φ // φ ≠ φ₀} ↦ ((φ : Φ) : E →+* ℂ) c • (e v).2 φ) := by
  classical
  obtain ⟨F, hFb, hFI, hFc⟩ := hx.isNegReflection.exists_bijective_coordinates
  let G : (Φ → n → ℂ) →ₗ[ℝ] StdCoordinates Φ φ₀ n :=
    (F ∘ₗ LinearMap.proj (R := ℝ) φ₀).prod
      (LinearMap.pi fun φ : {φ : Φ // φ ≠ φ₀} ↦ LinearMap.proj (R := ℝ) (φ : Φ))
  have hG (y : Φ → n → ℂ) : G y = (F (y φ₀), fun φ : {φ : Φ // φ ≠ φ₀} ↦ y φ) := rfl
  have hGI (y : Φ → n → ℂ) : G (Φ.periodStructure φ₀ ℓ y) = I • G y := by
    rw [hG, hG, CMType.periodStructure_apply_self, hFI, Prod.smul_mk]
    congr 1
    funext φ
    rw [CMType.periodStructure_apply_of_ne _ _ φ.property, Pi.smul_apply]
  let f : V →ₗ[ℝ] StdCoordinates Φ φ₀ n := G ∘ₗ x.periodMap.symm.toLinearMap
  have hf (y : Φ → n → ℂ) : f (x.periodMap y) = G y := by
    simp [f]
  have hfI (v : V) : f (I • v) = I • f v := by
    obtain ⟨y, rfl⟩ := x.periodMap.surjective v
    rw [← x.isPeriodMap.map_periodStructure, hf, hf, hGI]
  have hGb : Function.Bijective G := by
    refine ⟨fun y y' h ↦ ?_, fun ⟨a, v⟩ ↦ ?_⟩
    · rw [hG, hG, Prod.mk.injEq] at h
      funext φ
      by_cases hφ : φ = φ₀
      · exact hφ ▸ hFb.1 h.1
      · exact congrFun h.2 ⟨φ, hφ⟩
    · obtain ⟨y₀, hy₀⟩ := hFb.2 a
      refine ⟨fun φ ↦ if h : φ = φ₀ then y₀ else v ⟨φ, h⟩, ?_⟩
      simp only [hG, ↓reduceDIte, hy₀, Prod.mk.injEq, true_and]
      funext φ
      simp [φ.property]
  have hbij : Function.Bijective (f.complexOfMapISmul hfI) := by
    rw [LinearMap.coe_complexOfMapISmul]
    exact hGb.comp x.periodMap.symm.bijective
  refine ⟨LinearEquiv.ofBijective _ hbij, fun c v ↦ ?_⟩
  obtain ⟨y, rfl⟩ := x.periodMap.surjective v
  simp only [LinearEquiv.ofBijective_apply, LinearMap.coe_complexOfMapISmul,
    scalarAction_periodMap, hf, hG, CMType.matrixAction_scalar_apply, hFc]

end TauCeti.PolarizedPeriodMap
