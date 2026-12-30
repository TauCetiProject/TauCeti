/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Integrals over the unit triangle

The map `(u, t) ↦ (u, (1 - u) t)` carries the open unit square `(0, 1)²` bijectively onto the
interior of the triangle `{(u, v) | 0 ≤ u, 0 ≤ v, u + v ≤ 1}`, with Jacobian `1 - u`. This turns
an integral over the triangle into an integral over a product, to which Fubini's theorem applies;
it is the substitution `v = (1 - u) t` that reduces Dirichlet's integral over the triangle to two
Beta integrals.

## Main results

* `MeasureTheory.integrableOn_unitTriangle_iff`: `f` is integrable on the triangle exactly when
  `(u, t) ↦ (1 - u) • f (u, (1 - u) t)` is integrable on `(0, 1)²`.
* `MeasureTheory.setIntegral_unitTriangle`: the integrals of these two functions agree.
-/

public section

open Set

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}

/-- The image of the open unit square under `(u, t) ↦ (u, (1 - u) t)` is the open triangle. -/
private theorem image_unitSquare :
    (fun p : ℝ × ℝ => (p.1, (1 - p.1) * p.2)) '' (Ioo 0 1 ×ˢ Ioo 0 1) =
      {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_prod, mem_Ioo, Prod.mk.injEq, Prod.exists, mem_ofPred_eq]
  constructor
  · rintro ⟨u, t, ⟨⟨hu, hu1⟩, ht, ht1⟩, rfl, rfl⟩
    have := sub_pos.2 hu1
    exact ⟨hu, by positivity, by nlinarith⟩
  · rintro ⟨hu, hv, huv⟩
    have h1 : 0 < 1 - u := by linarith
    exact ⟨u, v / (1 - u), ⟨⟨hu, by linarith⟩, by positivity, (div_lt_one h1).2 (by linarith)⟩,
      rfl, mul_div_cancel₀ v h1.ne'⟩

/-- The open and the closed triangle differ by a null set. -/
private theorem unitTriangle_ae_eq :
    ({p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} : Set (ℝ × ℝ)) =ᵐ[volume]
      {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  have h1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
  have h3 : ∀ᵐ p : ℝ × ℝ, p.1 + p.2 ≠ 1 :=
    (Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving).ae
        (Measure.ae_ne volume 1)
  filter_upwards [h1, h2, h3] with p h1 h2 h3
  exact and_congr h1.symm.le_iff_lt (and_congr h2.symm.le_iff_lt h3.le_iff_lt)

/-- The derivative of `(u, t) ↦ (u, (1 - u) t)` has determinant `1 - u`. -/
private theorem differentiableAt_and_det (w : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1, (1 - p.1) * p.2)) w ∧
      (fderiv ℝ (fun p : ℝ × ℝ => (p.1, (1 - p.1) * p.2)) w).det = 1 - w.1 := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => (p.1, (1 - p.1) * p.2))
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        !![1, 0; -w.2, 1 - w.1]).toContinuousLinearMap w := by
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    convert! hasFDerivAt_fst.prodMk
      ((hasFDerivAt_fst.const_sub (1 : ℝ)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := w))) using 2
    · simp
    · ext <;> simp
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

private theorem injOn_unitSquare :
    InjOn (fun p : ℝ × ℝ => (p.1, (1 - p.1) * p.2)) (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨u, t⟩ ⟨hu, -⟩ ⟨u', t'⟩ - h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact Prod.ext rfl (mul_left_cancel₀ (sub_pos.2 hu.2).ne' h)

private theorem eq_abs_det_smul {w : ℝ × ℝ} (hw : w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (1 - w.1) • f (w.1, (1 - w.1) * w.2) =
      |(fderiv ℝ (fun p : ℝ × ℝ => (p.1, (1 - p.1) * p.2)) w).det| •
        f (w.1, (1 - w.1) * w.2) := by
  rw [(differentiableAt_and_det w).2, abs_of_pos (sub_pos.2 hw.1.2)]

/-- **Integrability on the unit triangle.** A function `f` is integrable on the triangle
`{(u, v) | 0 ≤ u, 0 ≤ v, u + v ≤ 1}` exactly when `(u, t) ↦ (1 - u) • f (u, (1 - u) t)` is
integrable on the open unit square. -/
theorem integrableOn_unitTriangle_iff :
    IntegrableOn f {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ↔
      IntegrableOn (fun p : ℝ × ℝ => (1 - p.1) • f (p.1, (1 - p.1) * p.2))
        (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rw [integrableOn_congr_set_ae unitTriangle_ae_eq, ← image_unitSquare]
  exact TauCeti.integrableOn_image_iff_of_eq_abs_det_smul (measurableSet_Ioo.prod measurableSet_Ioo)
    injOn_unitSquare (fun w _ => (differentiableAt_and_det w).1) fun _ hw => eq_abs_det_smul hw

/-- **The integral over the unit triangle**, by the substitution `v = (1 - u) t`: the integral of
`f` over `{(u, v) | 0 ≤ u, 0 ≤ v, u + v ≤ 1}` is that of `(u, t) ↦ (1 - u) • f (u, (1 - u) t)` over
the open unit square. -/
theorem setIntegral_unitTriangle :
    ∫ p in {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}, f p =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, (1 - p.1) • f (p.1, (1 - p.1) * p.2) := by
  rw [setIntegral_congr_set unitTriangle_ae_eq, ← image_unitSquare]
  exact TauCeti.integral_image_eq_integral_of_eq_abs_det_smul
    (measurableSet_Ioo.prod measurableSet_Ioo) injOn_unitSquare
    (fun w _ => (differentiableAt_and_det w).1) fun _ hw => eq_abs_det_smul hw

end MeasureTheory
