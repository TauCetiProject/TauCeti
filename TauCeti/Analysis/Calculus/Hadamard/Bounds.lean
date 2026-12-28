/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Bounds for the derivatives of the Hadamard factor

The Hadamard factor `hadamardFactor f x y` of a smooth map `f` is the average of the derivative of
`f` along the segment from `x` to `y`. Its `n`-th derivative in the endpoint `y` is therefore
bounded by any bound for the `(n + 1)`-st derivative of `f` along that segment
(`ContDiff.norm_iteratedFDeriv_hadamardFactor_le`). At `y = x` the segment is a point, so dividing
by the displacement from `x` lowers the order of vanishing at `x` by exactly one
(`ContDiff.iteratedFDeriv_hadamardFactor_self_eq_zero`).

## Main declarations

* `ContDiff.norm_iteratedFDeriv_hadamardFactor_le`: the pointwise bound along the segment.
* `ContDiff.iteratedFDeriv_hadamardFactor_self_eq_zero`: if the derivative of order `n + 1` of `f`
  vanishes at `x`, so does the derivative of order `n` of the Hadamard factor based at `x`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Theorem 1.1.9.
-/

public section

open MeasureTheory Set
open scoped ContDiff unitInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of a dilate `z ↦ g (x + t • (z - x))` about `x` with ratio `t ∈ [0, 1]` are
bounded by those of `g` at the image point. -/
private theorem norm_iteratedFDeriv_comp_dilation_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : E → G} (hg : ContDiff ℝ ∞ g) (x y : E) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ n (fun z ↦ g (x + t • (z - x))) y‖ ≤
      ‖iteratedFDeriv ℝ n g (x + t • (y - x))‖ := by
  -- The dilate is a translate of `g` composed with the linear map `t • id`.
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  let h : E → G := fun w ↦ g (w + (x - t • x))
  have hh : ContDiff ℝ ∞ h := hg.comp (contDiff_id.add contDiff_const)
  have hL (z : E) : L z + (x - t • x) = x + t • (z - x) := by
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  have hfun : (fun z ↦ g (x + t • (z - x))) = h ∘ L := by
    funext z
    simp only [h, Function.comp_apply, hL]
  have hLnorm : ‖L‖ ≤ 1 := by
    refine (norm_smul_le t (ContinuousLinearMap.id ℝ E)).trans ?_
    have ht1 : ‖t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    exact (mul_le_mul ht1 ContinuousLinearMap.norm_id_le (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  rw [hfun]
  refine (L.norm_iteratedFDeriv_comp_right_le (hh.of_le (mod_cast le_top) : ContDiff ℝ n h) y
    le_rfl).trans ?_
  rw [show iteratedFDeriv ℝ n h (L y) = iteratedFDeriv ℝ n g (L y + (x - t • x)) from
    iteratedFDeriv_comp_add_right n (x - t • x) (L y), hL]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLnorm)

/-- **Derivative bounds for the Hadamard factor.** If the derivative of order `n + 1` of a smooth
map `f` is bounded by `C` along the segment from `x` to `y`, then the derivative of order `n` of
the Hadamard factor `hadamardFactor f x` is bounded by `C` at `y`. -/
theorem ContDiff.norm_iteratedFDeriv_hadamardFactor_le {f : E → F} (hf : ContDiff ℝ ∞ f) (x y : E)
    (n : ℕ) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (x + t • (y - x))‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (hadamardFactor f x) y‖ ≤ C := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) le_rfl
  -- The integrand, as a family indexed by the unit interval, and as a map on `E × ℝ`.
  let u : I → E → E →L[ℝ] F := fun t z ↦ fderiv ℝ f (x + (t : ℝ) • (z - x))
  let G : E × ℝ → E →L[ℝ] F := fun p ↦ fderiv ℝ f (x + p.2 • (p.1 - x))
  have hG : ContDiff ℝ ∞ G := hd.comp
    (contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const)))
  have hu (t : I) : ContDiff ℝ ∞ (u t) :=
    hG.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun z : E ↦ (z, (t : ℝ)))
  have hjets (k : ℕ) : ContinuousOn (fun p : I × E ↦ iteratedFDeriv ℝ k (u p.1) p.2)
      (univ ×ˢ univ) := by
    have h := hG.contDiffOn.continuousOn_iteratedFDeriv_partial isOpen_univ
      (k := k) (mod_cast le_top)
    exact h.comp (f := fun p : I × E ↦ (p.2, (p.1 : ℝ)))
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)).continuousOn
      fun _ _ ↦ mem_univ _
  have hrepr : hadamardFactor f x = fun z ↦ ∫ t : I, u t z := by
    funext z
    rw [TauCeti.hadamardFactor_eq_intervalIntegral_lineMap,
      TauCeti.intervalIntegral_eq_integral_unitInterval]
    simp only [AffineMap.lineMap_apply_module', add_comm _ x, u]
  rw [hrepr, TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := (volume : Measure I))
    isOpen_univ (fun t ↦ (hu t).contDiffOn) hjets n (mem_univ y)]
  have hbound (t : I) : ‖iteratedFDeriv ℝ n (u t) y‖ ≤ C := by
    refine (norm_iteratedFDeriv_comp_dilation_le hd x y n t.property).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact hC t t.property
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hbound)).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- **Hadamard division lowers the order of vanishing by one.** If the derivative of order `n + 1`
of a smooth map `f` vanishes at `x`, then the derivative of order `n` of the Hadamard factor
`hadamardFactor f x` vanishes at `x`. -/
theorem ContDiff.iteratedFDeriv_hadamardFactor_self_eq_zero {f : E → F} (hf : ContDiff ℝ ∞ f)
    {x : E} {n : ℕ} (h : iteratedFDeriv ℝ (n + 1) f x = 0) :
    iteratedFDeriv ℝ n (hadamardFactor f x) x = 0 := by
  refine norm_le_zero_iff.mp (hf.norm_iteratedFDeriv_hadamardFactor_le x x n fun t _ ↦ ?_)
  rw [sub_self, smul_zero, add_zero, h, norm_zero]
