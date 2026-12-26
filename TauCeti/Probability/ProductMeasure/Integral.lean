/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ProductMeasure.Prod

/-!
# Integrating a product of functions of two coordinates

On the product `μ.prod (Measure.infinitePi P)`, consider two functions, each of the first factor and
of one coordinate of the second factor. If the two coordinates are different, they are independent
given the first factor, so in the integral of the product of the functions each coordinate can be
integrated out separately.

## Main results

* `TauCeti.Probability.integral_mul_eval_prod_infinitePi_of_ne`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- **Different coordinates are independent given the first factor.** Let `f` on `S × X i` be in
`L^p` and `g` on `S × X j` in `L^q`, with `i ≠ j` and `1/p + 1/q = 1`, for example both square
integrable. Then the integral of `f (s, x i) * g (s, x j)` for `μ.prod (Measure.infinitePi P)` is
the integral over `s` of the product of the integrals of `f (s, ·)` and `g (s, ·)`. -/
theorem integral_mul_eval_prod_infinitePi_of_ne {S ι 𝕜 : Type*} {X : ι → Type*} [RCLike 𝕜]
    [MeasurableSpace S] [∀ i, MeasurableSpace (X i)] {μ : Measure S} [SFinite μ]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {i j : ι} (hij : i ≠ j)
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {f : S × X i → 𝕜} {g : S × X j → 𝕜}
    (hf : MemLp f p (μ.prod (P i))) (hg : MemLp g q (μ.prod (P j))) :
    ∫ r, f (r.1, r.2 i) * g (r.1, r.2 j) ∂μ.prod (Measure.infinitePi P) =
      ∫ s, (∫ x, f (s, x) ∂P i) * ∫ x, g (s, x) ∂P j ∂μ := by
  have hint : Integrable (fun r : S × (∀ i, X i) ↦ f (r.1, r.2 i) * g (r.1, r.2 j))
      (μ.prod (Measure.infinitePi P)) :=
    (hf.comp_measurePreserving (measurePreserving_prodMk_eval_infinitePi P i)).integrable_mul
      (hg.comp_measurePreserving (measurePreserving_prodMk_eval_infinitePi P j))
  rw [integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hg.aestronglyMeasurable.prodMk_left]
    with s hfs hgs
  have hi := measurePreserving_eval_infinitePi P i
  have hj := measurePreserving_eval_infinitePi P j
  have hind : IndepFun (fun x : ∀ i, X i ↦ f (s, x i)) (fun x ↦ g (s, x j))
      (Measure.infinitePi P) :=
    ((iIndepFun_infinitePi (P := P) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).indepFun hij).comp₀ (φ := fun x ↦ f (s, x)) (ψ := fun x ↦ g (s, x))
      hi.aemeasurable hj.aemeasurable (by rw [hi.map_eq]; exact hfs.aemeasurable)
      (by rw [hj.map_eq]; exact hgs.aemeasurable)
  have hfi : ∫ x, f (s, x i) ∂Measure.infinitePi P = ∫ x, f (s, x) ∂P i :=
    hi.hasLaw.integral_comp (f := fun x ↦ f (s, x)) hfs
  have hgj : ∫ x, g (s, x j) ∂Measure.infinitePi P = ∫ x, g (s, x) ∂P j :=
    hj.hasLaw.integral_comp (f := fun x ↦ g (s, x)) hgs
  rw [hind.integral_fun_mul_eq_mul_integral (hfs.comp_measurePreserving hi)
    (hgs.comp_measurePreserving hj), hfi, hgj]

end TauCeti.Probability
