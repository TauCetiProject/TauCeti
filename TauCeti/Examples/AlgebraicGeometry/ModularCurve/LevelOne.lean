/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Level.One
import Mathlib.NumberTheory.Real.Irrational

/-!
# Examples of arithmetic modular forms of level one

Let `K` be a field.

* `c₄`, the arithmetic form of the Eisenstein series `E₄`, is a modular form and not a cusp form.
* If `6` is invertible in `K`, the spaces of weight `12` have dimension `2`, those of odd weight are
  zero, and a modular form over an extension of `K` comes from `K` if and only if its canonical Tate
  expansion does.
* Let `K'` be an algebra over a commutative ring `K`. For `a ∈ K'` the weak form `a • Δ` comes from
  `K` if and only if `a` does. For example `√2 • Δ` over `ℝ` does not come from `ℚ`, although it is
  a cusp form over `ℝ`, and `(1/11) • Δ` does.
-/

public section

open WeierstrassCurve TauCeti.WeierstrassCurve TauCeti.MuMarkedWeierstrassCurve
open scoped LaurentSeries

universe u

namespace TauCeti

section Field

variable {K : Type u} [Field K]

/-- The form `c₄` of weight `4` is a modular form of level one and not a cusp form. -/
example : IsArithmeticForm (K := K) (N := 1) 4 (fun _ X ↦ X.curve.c₄) ∧
    ¬ IsArithmeticCuspForm (K := K) (N := 1) 4 (fun _ X ↦ X.curve.c₄) := by
  have h := MvPolynomial.isWeightedHomogeneous_X K (![4, 6] : Fin 2 → ℤ) 0
  rw [← cInvariantForm_X_zero]
  exact ⟨isArithmeticForm_cInvariantForm h,
    (isArithmeticCuspForm_cInvariantForm_iff h).not.mpr (by simp)⟩

/-- There are no nonzero arithmetic modular forms of level one and odd weight, if `6` is
invertible. -/
example (h6 : (6 : K) ≠ 0) (k : ℤ) : arithmeticForms K 1 (2 * k + 1) = ⊥ :=
  (arithmeticForms_one_eq_bot_iff h6).mpr (.inl ⟨k, rfl⟩)

/-- The space of arithmetic modular forms of level one and weight `12` has dimension `2`,
if `6` is invertible. -/
example (h6 : (6 : K) ≠ 0) : Module.finrank K (arithmeticForms K 1 12) = 2 := by
  rw [finrank_arithmeticForms_one h6, Nat.card_eq_two_iff]
  refine ⟨⟨(3, 0), by norm_num⟩, ⟨(0, 2), by norm_num⟩, by simp, Set.eq_univ_of_forall ?_⟩
  rintro ⟨⟨a, b⟩, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq, Prod.mk.injEq]
  dsimp only at h
  omega

/-- If `6` is invertible, an arithmetic modular form of level one over an extension `K'` of `K` comes
from `K` if and only if its canonical Tate expansion has coefficients in `K`. -/
example (h6 : (6 : K) ≠ 0) {K' : Type u} [Field K'] [Algebra K K'] {k : ℤ}
    (g : arithmeticForms K' 1 k) :
    g ∈ Set.range (arithmeticForms.extendScalars (K := K) K' k) ↔
      ∀ n, (canonicalTateExpansion K' 1 k
        ⟨g.val, arithmeticForms_le_weakArithmeticForms g.property⟩).coeff n ∈
          Set.range (algebraMap K K') :=
  arithmeticForms.mem_range_extendScalars_iff_coeff (canonicalTateExpansion_levelOne_injective h6) g

end Field

/-- For `a` in a `K`-algebra `K'`, the weak form `a • Δ` of level one over `K'` comes from `K` if and
only if `a` does. -/
theorem weakArithmeticForms.smul_Δ_mem_range_extendScalars_iff {K K' : Type u} [CommRing K]
    [CommRing K'] [Algebra K K'] (a : K') :
    a • (⟨_, mem_weakArithmeticForms.mpr isWeakArithmeticForm_Δ⟩ : weakArithmeticForms K' 1 12) ∈
      Set.range (weakArithmeticForms.extendScalars (K := K) K' 12) ↔
        a ∈ Set.range (algebraMap K K') := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 := congrArg (fun g ↦ ((ofCurve (tateCurveLaurent K')).eval K' 12 g).coeff (1 : ℕ)) hf
    rw [weakArithmeticForms.eval_extendScalars_ofCurve_tateCurveLaurent, HahnSeries.coeff_mapRingHom] at h1
    refine ⟨_, h1.trans ?_⟩
    rw [eval_apply, SetLike.val_smul, smul_apply_laurentSeries, HahnSeries.coeff_smul]
    simp only [ofCurve_curve, tateCurveLaurent_Δ, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, coeff_one_tateCurve_Δ, map_one, smul_eq_mul, mul_one]
  · rintro ⟨b, rfl⟩
    refine ⟨b • ⟨_, mem_weakArithmeticForms.mpr isWeakArithmeticForm_Δ⟩, ?_⟩
    rw [map_smulₛₗ]
    congr 1
    ext A X
    rw [weakArithmeticForms.coe_extendScalars, weakArithmeticForms.extendScalarsRule_apply]

/-- The form `√2 • Δ` over `ℝ` does not come from `ℚ`. -/
example : √2 • (⟨_, mem_weakArithmeticForms.mpr isWeakArithmeticForm_Δ⟩ :
    weakArithmeticForms ℝ 1 12) ∉
      Set.range (weakArithmeticForms.extendScalars (K := ℚ) ℝ 12) := by
  rw [weakArithmeticForms.smul_Δ_mem_range_extendScalars_iff]
  simpa [Irrational] using irrational_sqrt_two

/-- The form `(1/11) • Δ` over `ℝ` comes from `ℚ`. -/
example : (1 / 11 : ℝ) • (⟨_, mem_weakArithmeticForms.mpr isWeakArithmeticForm_Δ⟩ :
    weakArithmeticForms ℝ 1 12) ∈
      Set.range (weakArithmeticForms.extendScalars (K := ℚ) ℝ 12) :=
  (weakArithmeticForms.smul_Δ_mem_range_extendScalars_iff _).mpr ⟨1 / 11, by simp⟩

end TauCeti
