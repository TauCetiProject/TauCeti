/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Domain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Order-zero integrands and their integral map

A density here is its coefficient in the fixed spatial measure. It is smooth in
the spatial and field variables. Only its **value** at the reference must vanish
off a compact set. Compact support of the vertical derivative is a separate
condition relevant to Hamiltonian motion.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s : S → E}

/-- Smooth order-zero densities vanishing off a compact set along the reference. -/
def densities (b : S → E) : Submodule ℝ (S → E → ℝ) where
  carrier := {h | ContDiff ℝ ∞ (uncurry h) ∧ HasCompactSupport (fun x ↦ h x (b x))}
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := by
    intro r f hf
    refine ⟨hf.1.const_smul r, ?_⟩
    exact hf.2.smul_left (f := fun _ ↦ r)

theorem mem_densities_iff {h : S → E → ℝ} :
    h ∈ densities b ↔ ContDiff ℝ ∞ (uncurry h) ∧ HasCompactSupport (fun x ↦ h x (b x)) :=
  (Iff.rfl)

theorem densities_eq_of_eventuallyEq {c : S → E} (h : b =ᶠ[coclosedCompact S] c) :
    densities b = densities c := by
  ext f
  rw [mem_densities_iff, mem_densities_iff, hasCompactSupport_eval_iff (A := f) h]

theorem contDiff_eval (h : densities b) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun x ↦ h.val x (s x) :=
  h.property.1.comp (contDiff_id.prodMk hs)

theorem contDiff_fiber (h : densities b) (x : S) : ContDiff ℝ ∞ (h.val x) :=
  h.property.1.comp (contDiff_const.prodMk contDiff_id)

/-- The order-zero Euler covector at every spatial point and every field value. -/
def verticalDeriv (b : S → E) : densities b →ₗ[ℝ] S → E → StrongDual ℝ E where
  toFun h x y := fderiv ℝ (h.val x) y
  map_add' f g := by
    funext x y
    exact fderiv_add ((contDiff_fiber f x).differentiable (by simp) y)
      ((contDiff_fiber g x).differentiable (by simp) y)
  map_smul' r f := by
    funext x y
    exact fderiv_const_smul ((contDiff_fiber f x).differentiable (by simp) y) r

@[simp] theorem verticalDeriv_apply (h : densities b) (x : S) (y : E) :
    verticalDeriv b h x y = fderiv ℝ (h.val x) y :=
  (rfl)

/-- Subtract the reference inside the integrand, allowing the two terms to have
infinite integrals separately. -/
def subtractReference (hb : ContDiff ℝ ∞ b) {f : S → E → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) : densities b :=
  ⟨fun x y ↦ f x y - f x (b x), hf.sub ((hf.comp (contDiff_id.prodMk hb)).comp
    contDiff_fst), by simp only [sub_self]; exact HasCompactSupport.zero⟩

@[simp] theorem subtractReference_apply (hb : ContDiff ℝ ∞ b) {f : S → E → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (x : S) (y : E) :
    (subtractReference hb hf).val x y = f x y - f x (b x) :=
  (rfl)

theorem verticalDeriv_subtractReference (hb : ContDiff ℝ ∞ b) {f : S → E → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (x : S) (y : E) :
    verticalDeriv b (subtractReference hb hf) x y = fderiv ℝ (f x) y := by
  rw [verticalDeriv_apply]
  rw [show (subtractReference hb hf).val x = fun z ↦ f x z - f x (b x) from
    funext (subtractReference_apply hb hf x), fderiv_sub_const]

variable [MeasurableSpace S] [OpensMeasurableSpace S]
  (μ : Measure S) [IsFiniteMeasureOnCompacts μ]

/-- A continuous field suffices for integrability whenever it agrees with the
reference off a compact set. -/
theorem integrable_eval (h : densities b) (hs : Continuous s)
    (hc : s =ᶠ[coclosedCompact S] b) : Integrable (fun x ↦ h.val x (s x)) μ :=
  (h.property.1.continuous.comp (continuous_id.prodMk hs)).integrable_of_hasCompactSupport
    ((hasCompactSupport_eval_iff (A := h.val) hc).2 h.property.2)

/-- The linear map sending a density `h` to the functional
`s ↦ ∫ x, h x (s x) ∂μ` on `sections b`. -/
def integralMap (b : S → E) : densities b →ₗ[ℝ] sections b → ℝ where
  toFun h t := ∫ x, h.val x (t.val x) ∂μ
  map_add' f g := by
    funext t
    have hi (h : densities b) :=
      integrable_eval μ h (mem_sections.mp t.property).1.continuous
      (mem_sections.mp t.property).2
    exact integral_add (hi f) (hi g)
  map_smul' r f := by
    funext t
    exact integral_smul r (fun x ↦ f.val x (t.val x))

@[simp] theorem integralMap_apply (h : densities b) (s : sections b) :
    integralMap μ b h s = ∫ x, h.val x (s.val x) ∂μ :=
  (rfl)

end TauCeti.OrderZero
