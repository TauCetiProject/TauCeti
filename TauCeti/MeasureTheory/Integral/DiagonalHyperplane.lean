/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lebesgue measure on `ℝⁿ⁺¹` along the diagonal and the sum-zero hyperplane

Every `v : Fin (n + 1) → ℝ` is uniquely `c • 1 + p`, with `c ∈ ℝ` and `p` in the hyperplane
`∑ᵢ pᵢ = 0`. Parametrize the hyperplane by its first `n` coordinates `y`, so that
`p = Fin.snoc y (-∑ⱼ yⱼ)`. In the coordinates `(y, c)` Lebesgue measure on `ℝⁿ⁺¹` is `n + 1`
times Lebesgue measure on `ℝⁿ × ℝ`:

```text
∫ v, f v = (n + 1) • ∫ y, ∫ c, f (c • 1 + Fin.snoc y (-∑ⱼ yⱼ)).
```

The factor `n + 1` is the Jacobian of `(y, c) ↦ c • 1 + Fin.snoc y (-∑ⱼ yⱼ)`. In multiplicative
coordinates `vᵢ = log tᵢ` this splits `(0, ∞)ⁿ⁺¹` into the torus `∏ᵢ rᵢ = 1`, with its measure
`∏_{i < n} drᵢ / rᵢ`, and the scaling `t = e^c r`. Fibre integration of Eisenstein–Kronecker
series over the unit torus of a number field uses this splitting.

## Main results

* `TauCeti.measurePreserving_const_add_snoc_neg_sum`: the map
  `(y, c) ↦ c • 1 + Fin.snoc y (-∑ⱼ yⱼ)` sends Lebesgue measure on `ℝⁿ × ℝ` to `(n + 1)⁻¹` times
  Lebesgue measure on `ℝⁿ⁺¹`.
* `TauCeti.integrable_comp_const_add_snoc_neg_sum`: an integrable function on `ℝⁿ⁺¹` stays
  integrable in the coordinates `(y, c)`.
* `TauCeti.integral_eq_smul_integral_integral_const_add_snoc_neg_sum`: the integral formula above.

## Implementation notes

The map is a composite of skew products: a translation of the last coordinate, a swap, and on `ℝⁿ`
the map `y ↦ y + (∑ⱼ yⱼ) • 1`, of determinant `n + 1` by the matrix determinant lemma, followed by
a translation.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

variable {n : ℕ}

/-- The map `y ↦ y + (∑ⱼ yⱼ) • 1` on `ℝⁿ` has determinant `n + 1`, so it pushes Lebesgue measure
forward to `(n + 1)⁻¹` times Lebesgue measure. -/
theorem map_add_sum_volume :
    Measure.map (fun y : Fin n → ℝ ↦ y + fun _ ↦ ∑ j, y j) volume =
      ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • volume := by
  let M : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) +
    Matrix.replicateCol Unit (fun _ : Fin n ↦ (1 : ℝ)) *
      Matrix.replicateRow Unit (fun _ : Fin n ↦ (1 : ℝ))
  have hdet : LinearMap.det M.mulVecLin = (n : ℝ) + 1 := by
    rw [Matrix.det_mulVecLin, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, add_comm]
  have hfun : (M.mulVecLin : (Fin n → ℝ) → Fin n → ℝ) = fun y ↦ y + fun _ ↦ ∑ j, y j := by
    ext y i
    simp [M, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← hfun, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; positivity), hdet,
    abs_of_pos (by positivity)]

/-- The map `(y, c) ↦ c • 1 + Fin.snoc y (-∑ⱼ yⱼ)` from `ℝⁿ × ℝ` to `ℝⁿ⁺¹` sends Lebesgue
measure to `(n + 1)⁻¹` times Lebesgue measure: its Jacobian is `n + 1`. -/
theorem measurePreserving_const_add_snoc_neg_sum :
    MeasurePreserving
      (fun p : (Fin n → ℝ) × ℝ ↦ fun i ↦ p.2 + Fin.snoc (α := fun _ ↦ ℝ) p.1 (-∑ j, p.1 j) i)
      (volume.prod volume) (ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • volume) := by
  set k := ENNReal.ofReal ((n : ℝ) + 1)⁻¹
  -- `(y, c) ↦ (y, c - ∑ⱼ yⱼ)`
  have h₁ : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ ↦ (p.1, p.2 - ∑ j, p.1 j))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (ae_of_all _ fun y : Fin n → ℝ ↦ (measurePreserving_sub_right volume (∑ j, y j)).map_eq)
  -- `(t, y) ↦ (t, y + (∑ⱼ yⱼ) • 1 + t • 1)`
  have h₃ : MeasurePreserving
      (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, (p.2 + fun _ ↦ ∑ j, p.2 j) + fun _ ↦ p.1))
      (volume.prod volume) (volume.prod (k • volume)) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun (t : ℝ) (y : Fin n → ℝ) ↦ (y + fun _ ↦ ∑ j, y j) + fun _ ↦ t)
      (Continuous.measurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
    have hL : Measurable fun y : Fin n → ℝ ↦ y + fun _ ↦ ∑ j, y j := by fun_prop
    have h := Measure.map_map (μ := volume) (measurable_add_const fun _ : Fin n ↦ t) hL
    rw [map_add_sum_volume, Measure.map_smul _ (measurable_add_const _).aemeasurable,
      (measurePreserving_add_right volume _).map_eq] at h
    simpa only [Function.comp_def] using h.symm
  -- `(t, u) ↦ Fin.snoc u t`
  have h₄ : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1)
      (volume.prod (k • volume)) (k • volume) := by
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have hfun : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm =
        fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 := by
      ext p
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [hfun] at h
    refine ⟨h.measurable, ?_⟩
    rw [Measure.prod_smul_right, ← Measure.volume_eq_prod,
      Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]
  convert h₄.comp (h₃.comp (Measure.measurePreserving_swap.comp h₁)) using 1
  ext p i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [sub_eq_add_neg]
  · simp only [Function.comp_apply, Prod.swap_prod_mk, Fin.snoc_castSucc, Pi.add_apply]
    ring

/-- An integrable function on `ℝⁿ⁺¹` remains integrable in the coordinates
`(y, c) ↦ c • 1 + Fin.snoc y (-∑ⱼ yⱼ)` on `ℝⁿ × ℝ`. -/
theorem integrable_comp_const_add_snoc_neg_sum {E : Type*} [NormedAddCommGroup E]
    {f : (Fin (n + 1) → ℝ) → E} (hf : Integrable f) :
    Integrable (fun p : (Fin n → ℝ) × ℝ ↦
      f fun i ↦ p.2 + Fin.snoc (α := fun _ ↦ ℝ) p.1 (-∑ j, p.1 j) i) (volume.prod volume) := by
  have h := measurePreserving_const_add_snoc_neg_sum (n := n)
  exact (h.integrable_comp (hf.aestronglyMeasurable.smul_measure _)).2
    (hf.smul_measure ENNReal.ofReal_ne_top)

/-- **Diagonal–hyperplane splitting of Lebesgue measure.** For integrable `f` on `ℝⁿ⁺¹`,
`∫ v, f v = (n + 1) • ∫ y, ∫ c, f (c • 1 + Fin.snoc y (-∑ⱼ yⱼ))`. -/
theorem integral_eq_smul_integral_integral_const_add_snoc_neg_sum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin (n + 1) → ℝ) → E} (hf : Integrable f) :
    ∫ v, f v = ((n : ℝ) + 1) • ∫ y : Fin n → ℝ, ∫ c : ℝ,
      f fun i ↦ c + Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i := by
  have h := measurePreserving_const_add_snoc_neg_sum (n := n)
  rw [← integral_prod _ (integrable_comp_const_add_snoc_neg_sum hf),
    ← integral_map h.measurable.aemeasurable (by
      rw [h.map_eq]; exact hf.aestronglyMeasurable.smul_measure _),
    h.map_eq, integral_smul_measure, smul_smul, ENNReal.toReal_ofReal (by positivity),
    mul_inv_cancel₀ (by positivity), one_smul]

end TauCeti
