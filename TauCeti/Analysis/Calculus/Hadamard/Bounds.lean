/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homothety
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
  -- Each `u t` is the derivative of `f` precomposed with the homothety of ratio `t` about `x`.
  have hhom (t : I) (z : E) : AffineMap.homothety x (t : ℝ) z = x + (t : ℝ) • (z - x) := by
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm x]
  have huf (t : I) : u t = fderiv ℝ f ∘ AffineMap.homothety x (t : ℝ) := by
    funext z
    simp only [u, Function.comp_apply, hhom]
  have hbound (t : I) : ‖iteratedFDeriv ℝ n (u t) y‖ ≤ C := by
    have h : iteratedFDeriv ℝ n (fderiv ℝ f ∘ AffineMap.homothety x (t : ℝ)) y =
        (t : ℝ) ^ n • iteratedFDeriv ℝ n (fderiv ℝ f) (AffineMap.homothety x (t : ℝ) y) :=
      congrFun (TauCeti.iteratedFDeriv_comp_homothety (contDiff_infty.1 hd n) x (t : ℝ)) y
    have ht : ‖(t : ℝ) ^ n‖ ≤ 1 := by
      rw [norm_pow, Real.norm_of_nonneg t.property.1]
      exact pow_le_one₀ t.property.1 t.property.2
    rw [huf t, h, norm_smul, norm_iteratedFDeriv_fderiv, hhom]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hC t t.property)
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
