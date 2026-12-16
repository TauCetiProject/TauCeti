/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Product integrability of kernels at `Lᵖ` radii

A measurable scalar kernel evaluated at the norms of two `Lᵖ` functions is jointly integrable
if its positive-scale fibres are integrable and their absolute integrals are bounded by
`C * (x ^ p + y ^ p)`. This criterion permits Fubini arguments for radial kernels without
assuming second moments of the functions.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {f : Ω → E} {g : Ω → F} {p : ℝ}

/-- A measurable kernel with integrable positive-scale fibres and an absolute-integral bound
by `C * (x ^ p + y ^ p)` is jointly integrable when its radii are norms of `Lᵖ` functions.
The base measure can be arbitrary. -/
theorem integrable_prod_norm_comp_of_integral_abs_le {K : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hp : 0 < p) (hK : Measurable (fun z : ℝ × ℝ × ℝ ↦ K z.1 z.2.1 z.2.2))
    (hint : ∀ x y, 0 ≤ x → 0 ≤ y → IntegrableOn (K x y) (Ioi 0))
    (hC : ∀ x y, 0 ≤ x → 0 ≤ y → ∫ t in Ioi 0, |K x y t| ≤ C * (x ^ p + y ^ p))
    (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal p) μ) :
    Integrable (fun z : Ω × ℝ ↦ K ‖f z.1‖ ‖g z.1‖ z.2)
      (μ.prod (volume.restrict (Ioi 0))) := by
  have hfm := hf.aestronglyMeasurable.norm.aemeasurable.comp_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have hgm := hg.aestronglyMeasurable.norm.aemeasurable.comp_fst
    (ν := volume.restrict (Ioi (0 : ℝ)))
  have htm : AEMeasurable (fun z : Ω × ℝ ↦ z.2)
      (μ.prod (volume.restrict (Ioi 0))) := measurable_snd.aemeasurable
  have hm : AEStronglyMeasurable (fun z : Ω × ℝ ↦ K ‖f z.1‖ ‖g z.1‖ z.2)
      (μ.prod (volume.restrict (Ioi 0))) :=
    (hK.comp_aemeasurable (hfm.prodMk (hgm.prodMk htm))).aestronglyMeasurable
  have hfi := (memLp_ofReal_iff_integrable_norm_rpow hp hf.aestronglyMeasurable).1 hf
  have hgi := (memLp_ofReal_iff_integrable_norm_rpow hp hg.aestronglyMeasurable).1 hg
  apply (integrable_prod_iff hm).2
  refine ⟨Filter.Eventually.of_forall fun ω ↦ hint ‖f ω‖ ‖g ω‖ (norm_nonneg _) (norm_nonneg _), ?_⟩
  apply ((hfi.add hgi).const_mul C).mono' hm.norm.integral_prod_right'
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simpa only [Real.norm_eq_abs, Pi.add_apply] using hC ‖f ω‖ ‖g ω‖ (norm_nonneg _) (norm_nonneg _)

end TauCeti
