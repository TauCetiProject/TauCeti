/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Reflection
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Matrix.Reflection.Coordinates

/-!
# Standard coordinates for a period map of a negative reflection

Let `Q : (Φ → n → ℂ) ≃ V` be a period map (`TauCeti.CMType.IsPeriodMap`) for a negative reflection
`J` (`Matrix.IsNegReflection`). It carries the period structure of `J` (`i J` in the coordinate
`φ₀`, `i` in the others) to multiplication by `i`, so the coordinates of
`Matrix.IsNegReflection.exists_bijective_coordinates` in the coordinate `φ₀` give complex
coordinates `V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` (`TauCeti.CMType.StdCoordinates`) in which `c ∈ E`
acts by `φ₀(c)`, `conj φ₀(c)` and `φ(c)`.

## Main definitions

* `TauCeti.CMType.StdCoordinates Φ φ₀ n`: the space `(ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ`.

## Main results

* `TauCeti.CMType.IsPeriodMap.exists_std_equiv`: the complex coordinates above.
* `TauCeti.CMType.IsPeriodMap.exists_eigenline`: the first coordinate axis as a common eigenline
  `ℂ · Y` for `E` with eigenvalue `φ₀`, into which `c - conj φ₀(c)` maps `V` whenever
  `φ(c) = conj φ₀(c)` for all `φ ≠ φ₀`.

## References

* Adapted from the field `exists_std_equiv` of `New.ThetaTori.ThetaTorus` in
  `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  where the coordinates are part of the data of a theta torus; here they are constructed from the
  period map.
-/

public section

open Complex Matrix

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n]

/-- The **standard coordinates** `(ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` for a period map of a negative
reflection. -/
abbrev StdCoordinates (Φ : CMType E) (φ₀ : Φ) (n : Type*) [Fintype n] : Type _ :=
  (ℂ × (Fin (Fintype.card n - 1) → ℂ)) × ({φ : Φ // φ ≠ φ₀} → n → ℂ)

/-- **Standard coordinates for a period map.** If `Q` is a period map onto `V` for a negative
reflection, then `V` has complex coordinates `V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` in which `c ∈ E`
acts by `φ₀(c)`, `conj φ₀(c)` and `φ(c)`. -/
theorem IsPeriodMap.exists_std_equiv [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] {J : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V}
    (hQ : Φ.IsPeriodMap φ₀ J Q) (hJ : J.IsNegReflection) :
    ∃ e : V ≃ₗ[ℂ] Φ.StdCoordinates φ₀ n, ∀ (c : E) (v : V),
      e (hQ.scalarAction c v) =
        (((φ₀ : E →+* ℂ) c * (e v).1.1, star ((φ₀ : E →+* ℂ) c) • (e v).1.2),
          fun φ : {φ : Φ // φ ≠ φ₀} ↦ ((φ : Φ) : E →+* ℂ) c • (e v).2 φ) := by
  classical
  obtain ⟨F, hFb, hFI, hFc⟩ := hJ.exists_bijective_coordinates
  let G : (Φ → n → ℂ) →ₗ[ℝ] Φ.StdCoordinates φ₀ n :=
    (F ∘ₗ LinearMap.proj (R := ℝ) φ₀).prod
      (LinearMap.pi fun φ : {φ : Φ // φ ≠ φ₀} ↦ LinearMap.proj (R := ℝ) (φ : Φ))
  have hG (y : Φ → n → ℂ) : G y = (F (y φ₀), fun φ : {φ : Φ // φ ≠ φ₀} ↦ y φ) := rfl
  have hG' : ⇑G = Prod.map F id ∘ Equiv.funSplitAt φ₀ (n → ℂ) :=
    funext fun y ↦ by simp [hG]
  have hGb : Function.Bijective G := by
    rw [hG']
    exact (hFb.prodMap Function.bijective_id).comp (Equiv.funSplitAt φ₀ (n → ℂ)).bijective
  have hGI (y : Φ → n → ℂ) : G (Φ.periodStructure φ₀ J y) = I • G y := by
    rw [hG, hG, periodStructure_apply_self, hFI, Prod.smul_mk]
    congr 1
    funext φ
    rw [periodStructure_apply_of_ne _ _ φ.property, Pi.smul_apply]
  let f : V →ₗ[ℝ] Φ.StdCoordinates φ₀ n := G ∘ₗ Q.symm.toLinearMap
  have hf (y : Φ → n → ℂ) : f (Q y) = G y := by
    simp [f]
  have hfI (v : V) : f (I • v) = I • f v := by
    obtain ⟨y, rfl⟩ := Q.surjective v
    rw [← hQ.map_periodStructure, hf, hf, hGI]
  have hbij : Function.Bijective (f.complexOfMapISmul hfI) := by
    rw [LinearMap.coe_complexOfMapISmul]
    exact hGb.comp Q.symm.bijective
  refine ⟨LinearEquiv.ofBijective _ hbij, fun c v ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Q.surjective v
  simp only [LinearEquiv.ofBijective_apply, LinearMap.coe_complexOfMapISmul,
    IsPeriodMap.scalarAction_apply, hf, hG, matrixAction_scalar_apply, hFc]

/-- **An eigenline of a period map for a negative reflection.** If `Q` is a period map onto `V`
for a negative reflection `J`, then there is a nonzero `Y ∈ V` on which every `c ∈ E` acts by
`φ₀ (c)`, and such that for every `c ∈ E` with `φ (c) = conj φ₀ (c)` for all `φ ≠ φ₀`, the
operator `w ↦ c · w − conj φ₀ (c) · w` maps `V` into the line `ℂ · Y`. -/
theorem IsPeriodMap.exists_eigenline [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] {J : Matrix n n ℂ} {Q : (Φ → n → ℂ) ≃ₗ[ℝ] V}
    (hQ : Φ.IsPeriodMap φ₀ J Q) (hJ : J.IsNegReflection) :
    ∃ Y : V, Y ≠ 0 ∧ (∀ c : E, hQ.scalarAction c Y = (φ₀ : E →+* ℂ) c • Y) ∧
      ∀ c : E, (∀ φ : Φ, φ ≠ φ₀ → (φ : E →+* ℂ) c = star ((φ₀ : E →+* ℂ) c)) →
        ∀ w : V, hQ.scalarAction c w - star ((φ₀ : E →+* ℂ) c) • w ∈ Submodule.span ℂ {Y} := by
  obtain ⟨e, he⟩ := hQ.exists_std_equiv hJ
  set Y : V := e.symm (((1 : ℂ), 0), 0) with hY
  have heY : e Y = (((1 : ℂ), 0), 0) := by rw [hY, e.apply_symm_apply]
  refine ⟨Y, ?_, ?_, ?_⟩
  · rw [hY, Ne, ← map_zero e.symm, e.symm.injective.eq_iff, Prod.mk_eq_zero, Prod.mk_eq_zero]
    simp
  · intro c
    refine e.injective ?_
    rw [he, map_smul, heY]
    simp [Prod.ext_iff, funext_iff]
  · intro c hc w
    rw [Submodule.mem_span_singleton]
    refine ⟨((φ₀ : E →+* ℂ) c - star ((φ₀ : E →+* ℂ) c)) * (e w).1.1, e.injective ?_⟩
    rw [map_smul, map_sub, he, map_smul, heY]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun φ ↦ ?_)
    · simp [sub_mul]
    · simp
    · simp [hc φ φ.property]

end TauCeti.CMType
