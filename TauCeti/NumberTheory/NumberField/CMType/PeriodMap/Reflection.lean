/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap

/-!
# The reflection of a period map from the action of `conj β`

Let `Q : (Φ → n → ℂ) ≃ₗ[ℝ] V` be a real-linear isomorphism onto a complex vector space, `b ∈ ℂ`
with `Im b ≠ 0`, and `c : Φ → ℂ` equal to `conj b` in the coordinate `φ₀` and to `b` in the others.
For PEL data `β`, `c` is the image of `conj β` under `Φ` and `b = φ₀(β)`, since
`φ(β) = φ₀(conj β)` for `φ ≠ φ₀`. Suppose that multiplication by `c` and by `b` differ, through
`Q`, by a map of rank one: `Q (c • w) - b • Q w = (η ⬝ᵥ w_{φ₀}) • Q y₀` with `y₀` in the coordinate
`φ₀`, where `Q` is complex linear on that coordinate line. Then `Q` is a period map
(`TauCeti.CMType.IsPeriodMap`) for the matrix `ℓ = y₀ (i η / Im b)ᵀ - 1`: solving the equation
for `Q⁻¹ (i • Q w)` gives `i ℓ w_{φ₀}` in the coordinate `φ₀` and `i w_φ` in the others. This gives
the reflection of a complex torus with `𝓞_E`-action of signature `(n - 1, 1)` at `φ₀`.

## Main results

* `TauCeti.CMType.isPeriodMap_vecMulVec_sub_one_of_sub_smul_eq`: `Q` is a period map for
  `y₀ (i η / Im b)ᵀ - 1`.

## Provenance

Adapted from `New.Variety.isPeriodMap_vecMulVec_sub_one_of_sub_smul_eq` in
`src/Lib/Shimura/Uniformisation/ModelExists.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Complex Matrix

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n] [DecidableEq n]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

open scoped Classical in
/-- **The reflection of a period map.** Let `Q : Φ → n → ℂ ≃ V` be real linear, `b ∈ ℂ` with
`Im b ≠ 0`, and `c : Φ → ℂ` with `c φ₀ = conj b` and `c φ = b` for `φ ≠ φ₀` (for a PEL datum,
`c` is the image of `conj β` and `b = φ₀(β)`). Suppose that `t y₀` in the coordinate `φ₀` maps to
`t • Q y₀` for complex `t`, and that `c • w - b • w` maps to the multiple `(η ⬝ᵥ w_{φ₀}) • Q y₀`
for every `w`. Then `Q` is a period map for `ℓ = y₀ (i η / Im b)ᵀ - 1`. -/
theorem isPeriodMap_vecMulVec_sub_one_of_sub_smul_eq (Q : (Φ → n → ℂ) ≃ₗ[ℝ] V) {b : ℂ}
    (hb : b.im ≠ 0) {c : Φ → ℂ} (hc₀ : c φ₀ = (starRingEnd ℂ) b) (hc : ∀ φ, φ ≠ φ₀ → c φ = b)
    (y₀ η : n → ℂ) (hY : ∀ t : ℂ, Q (Pi.single φ₀ (t • y₀)) = t • Q (Pi.single φ₀ y₀))
    (h : ∀ w, Q (c • w) - b • Q w = (η ⬝ᵥ w φ₀) • Q (Pi.single φ₀ y₀)) :
    IsPeriodMap Φ φ₀ (vecMulVec y₀ ((I / b.im) • η) - 1) Q := by
  refine ⟨fun w ↦ ?_⟩
  have hb' (v : V) : b • v = b.re • v + b.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im b]
    rw [add_smul, mul_smul, ← algebraMap_smul ℂ b.re v, ← algebraMap_smul ℂ b.im (I • v)]
    rfl
  have key : c • w - b.re • w - b.im • Q.symm (I • Q w) = Pi.single φ₀ ((η ⬝ᵥ w φ₀) • y₀) :=
    Q.injective (by
      rw [map_sub, map_sub, LinearEquiv.map_smul, LinearEquiv.map_smul,
        LinearEquiv.apply_symm_apply, hY, ← h w, hb']
      abel)
  have hbd : b = (b.re : ℂ) + (b.im : ℂ) * I := (Complex.re_add_im b).symm
  have hb0 : (starRingEnd ℂ) b = (b.re : ℂ) - (b.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have him : (b.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb
  have hk : (b.im : ℂ) * (I / b.im) = I := by field_simp
  rw [← Q.apply_symm_apply (I • Q w)]
  congr 1
  funext φ j
  have E1 := congrFun (congrFun key φ) j
  simp only [Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, Complex.real_smul] at E1
  refine mul_left_cancel₀ him ?_
  by_cases hφ : φ = φ₀
  · subst hφ
    rw [hc₀] at E1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at E1
    simp only [periodStructure_apply_self, Pi.smul_apply, smul_eq_mul, sub_mulVec, one_mulVec,
      vecMulVec_mulVec, Pi.sub_apply, smul_dotProduct, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination (I * y₀ j * (η ⬝ᵥ w φ)) * hk + E1 - w φ j * hb0 +
      (η ⬝ᵥ w φ * y₀ j) * I_sq
  · rw [hc φ hφ] at E1
    simp only [Pi.single_eq_of_ne hφ, Pi.zero_apply] at E1
    simp only [periodStructure_apply_of_ne _ _ hφ, Pi.smul_apply, smul_eq_mul]
    linear_combination E1 - w φ j * hbd

end TauCeti.CMType
