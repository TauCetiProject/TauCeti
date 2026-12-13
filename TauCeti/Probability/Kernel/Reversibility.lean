/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Posterior

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Reversibility and posterior kernels

On a nonempty standard Borel space, a Markov kernel is reversible for a finite measure `π`
exactly when it preserves `π` and its posterior under `π` agrees with it almost everywhere.
The almost-everywhere qualification allows arbitrary posterior values at states of zero mass.

This posterior characterization builds on the two-time law symmetry criterion
`ProbabilityTheory.Kernel.isReversible_iff_map_swap_compProd_eq` in
`TauCeti.Probability.Kernel.Invariance`. It uses
`ProbabilityTheory.Kernel.Invariant.compProd_posterior_eq_map_swap` and Mathlib's
`ae_eq_posterior_of_compProd_eq` to connect setwise detailed balance to time reversal without
a countability assumption on the state space.

The same symmetry of the two-time law gives detailed balance in integral form: for a kernel
reversible for a finite measure `π`, pairing `f` with the `κ`-average of `g` under `π` is
symmetric in `f` and `g`, both for nonnegative measurable functions
(`ProbabilityTheory.Kernel.IsReversible.lintegral_mul_lintegral_comm`) and, for a Markov kernel,
for functions in `L²(π)` (`ProbabilityTheory.Kernel.IsReversible.integral_mul_integral_comm`).
Consequently a reversible kernel acts on laws with a density with respect to `π` by averaging the
density (`ProbabilityTheory.Kernel.IsReversible.bind_withDensity`). Conversely, a kernel given by
a jointly measurable density with respect to `π` that is symmetric in its two arguments is
reversible (`ProbabilityTheory.Kernel.isReversible_of_eq_withDensity`), and the identity kernel is
reversible for every measure (`ProbabilityTheory.Kernel.isReversible_id`).
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} {π : Measure E}
  [IsFiniteMeasure π]

/-- A Markov kernel is reversible for a finite measure exactly when the measure is invariant
and the posterior kernel agrees with the original kernel almost everywhere for that measure. -/
theorem isReversible_iff_invariant_and_ae_eq_posterior [StandardBorelSpace E] [Nonempty E]
    [IsMarkovKernel κ] :
    κ.IsReversible π ↔ κ.Invariant π ∧ κ†π =ᵐ[π] κ := by
  constructor
  · intro h
    have hi := h.invariant
    refine ⟨hi, ?_⟩
    have hp : κ =ᵐ[κ ∘ₘ π] κ†π := ae_eq_posterior_of_compProd_eq (by
      rw [hi.def, (isReversible_iff_map_swap_compProd_eq.mp h)])
    rw [hi.def] at hp
    exact hp.symm
  · rintro ⟨hi, hp⟩
    apply isReversible_iff_map_swap_compProd_eq.mpr
    calc
      (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ†π :=
        hi.compProd_posterior_eq_map_swap.symm
      _ = π ⊗ₘ κ := Measure.compProd_congr hp

/-- **Detailed balance in integral form.** For a finite kernel reversible for a finite measure `π`,
pairing `f` with the `κ`-average of `g` under `π` is symmetric in the nonnegative measurable
functions `f` and `g`. -/
theorem IsReversible.lintegral_mul_lintegral_comm [IsFiniteKernel κ] (h : κ.IsReversible π)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * ∫⁻ y, g y ∂κ x ∂π = ∫⁻ x, g x * ∫⁻ y, f y ∂κ x ∂π := by
  -- Both sides are integrals against the two-time law `π ⊗ₘ κ`, which is invariant under swapping
  -- the coordinates.
  have hswap : MeasurePreserving Prod.swap (π ⊗ₘ κ) (π ⊗ₘ κ) :=
    ⟨measurable_swap, isReversible_iff_map_swap_compProd_eq.1 h⟩
  have key {u v : E → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
      ∫⁻ x, u x * ∫⁻ y, v y ∂κ x ∂π = ∫⁻ p, u p.1 * v p.2 ∂(π ⊗ₘ κ) := by
    rw [Measure.lintegral_compProd (by fun_prop)]
    simp_rw [lintegral_const_mul _ hv]
  rw [key hf hg, key hg hf, ← hswap.lintegral_comp (by fun_prop)]
  simp_rw [Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- A finite kernel reversible for a finite measure `π` sends the law with density `d` with respect
to `π` to the law whose density is the `κ`-average `x ↦ ∫⁻ y, d y ∂κ x` of `d`. -/
theorem IsReversible.bind_withDensity [IsFiniteKernel κ] (h : κ.IsReversible π) {d : E → ℝ≥0∞}
    (hd : Measurable d) :
    (π.withDensity d).bind κ = π.withDensity fun x ↦ ∫⁻ y, d y ∂κ x := by
  ext s hs
  have hind : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hs
  have hκs (x : E) : κ x s = ∫⁻ y, s.indicator 1 y ∂κ x := by
    rw [lintegral_indicator_one hs]
  rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs,
    lintegral_withDensity_eq_lintegral_mul _ hd (κ.measurable_coe hs)]
  calc ∫⁻ x, (d * fun x ↦ κ x s) x ∂π = ∫⁻ x, d x * ∫⁻ y, s.indicator 1 y ∂κ x ∂π :=
        lintegral_congr fun x ↦ by rw [Pi.mul_apply, hκs]
    _ = ∫⁻ x, s.indicator 1 x * ∫⁻ y, d y ∂κ x ∂π := h.lintegral_mul_lintegral_comm hd hind
    _ = ∫⁻ x in s, ∫⁻ y, d y ∂κ x ∂π := by
        rw [← lintegral_indicator hs]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- A Markov kernel reversible for a finite measure `π` sends the law with an integrable density
`h ≥ 0` with respect to `π` to the law whose density is the `κ`-average `x ↦ ∫ y, h y ∂κ x`. -/
theorem IsReversible.bind_withDensity_ofReal [IsMarkovKernel κ] (hκ : κ.IsReversible π)
    {h : E → ℝ} (h0 : 0 ≤ h) (hint : Integrable h π) :
    (π.withDensity fun x ↦ ENNReal.ofReal (h x)).bind κ =
      π.withDensity fun x ↦ ENNReal.ofReal (∫ y, h y ∂κ x) := by
  -- Pass to a measurable version `h'` of `h`, apply `IsReversible.bind_withDensity`, and compare
  -- the two averages at `π`-almost every point.
  have hm : Measurable (hint.aemeasurable.mk h) := hint.aemeasurable.measurable_mk
  have hh' : h =ᵐ[π] hint.aemeasurable.mk h := hint.aemeasurable.ae_eq_mk
  set h' := hint.aemeasurable.mk h
  have hd : Measurable fun y ↦ ENNReal.ofReal (h' y) := ENNReal.measurable_ofReal.comp hm
  have hinv : π.bind κ = π := hκ.invariant.def
  have hof : (fun x ↦ ENNReal.ofReal (h x)) =ᵐ[π] fun x ↦ ENNReal.ofReal (h' x) :=
    hh'.mono fun _ hx ↦ congrArg ENNReal.ofReal hx
  rw [MeasureTheory.withDensity_congr_ae hof, hκ.bind_withDensity hd]
  refine MeasureTheory.withDensity_congr_ae ?_
  -- By invariance, `h = h'` holds `κ x`-almost everywhere for `π`-almost every `x`.
  have hae : ∀ᵐ x ∂π, h =ᵐ[κ x] h' := Measure.ae_ae_of_ae_comp (by rwa [hinv])
  -- Again by invariance, the averages of `h'` are finite at `π`-almost every point.
  have hfin : ∀ᵐ x ∂π, ∫⁻ y, ENNReal.ofReal (h' y) ∂κ x < ∞ := by
    refine ae_lt_top hd.lintegral_kernel ?_
    rw [← Measure.lintegral_bind κ.aemeasurable (by rw [hinv]; exact hd.aemeasurable), hinv,
      ← lintegral_congr_ae hof]
    exact hint.lintegral_lt_top.ne
  filter_upwards [hae, hfin] with x hx hxfin
  have hxof : (fun y ↦ ENNReal.ofReal (h y)) =ᵐ[κ x] fun y ↦ ENNReal.ofReal (h' y) :=
    hx.mono fun _ hy ↦ congrArg ENNReal.ofReal hy
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
      (hm.aestronglyMeasurable.congr hx.symm),
    lintegral_congr_ae hxof, ENNReal.ofReal_toReal hxfin.ne]

omit [IsFiniteMeasure π] in
/-- The identity kernel is reversible for every measure. -/
theorem isReversible_id (π : Measure E) : (Kernel.id : Kernel E E).IsReversible π := by
  intro A B hA hB
  simp only [Kernel.id_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hA,
    lintegral_indicator_one hB, lintegral_indicator_one hA, Measure.restrict_apply hA,
    Measure.restrict_apply hB, Set.inter_comm]

omit [IsFiniteMeasure π] in
/-- A kernel given by a jointly measurable density `k x` with respect to an s-finite measure `π`
is reversible for `π` when the density is symmetric, `k x y = k y x`. -/
theorem isReversible_of_eq_withDensity [SFinite π] {k : E → E → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) (hκ : ∀ x, κ x = π.withDensity (k x))
    (hsymm : ∀ x y, k x y = k y x) : κ.IsReversible π := by
  intro A B hA hB
  simp_rw [hκ, withDensity_apply _ hB, withDensity_apply _ hA]
  rw [lintegral_lintegral_swap (hk.aemeasurable.mono_ac
    (Measure.prod_mono (Measure.restrict_le_self) (Measure.restrict_le_self)).absolutelyContinuous)]
  simp_rw [hsymm]

/-- **Symmetry on `L²`.** For a Markov kernel reversible for a finite measure `π`, the averaging
operator `f ↦ (x ↦ ∫ y, f y ∂κ x)` is symmetric on `L²(π)`. -/
theorem IsReversible.integral_mul_integral_comm [IsMarkovKernel κ] (h : κ.IsReversible π)
    {f g : E → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    ∫ x, f x * ∫ y, g y ∂κ x ∂π = ∫ x, g x * ∫ y, f y ∂κ x ∂π := by
  -- Both sides are integrals against the two-time law `π ⊗ₘ κ`, whose marginals are both `π`, so
  -- that the integrands are products of two `L²` functions.
  have hswap : MeasurePreserving Prod.swap (π ⊗ₘ κ) (π ⊗ₘ κ) :=
    ⟨measurable_swap, isReversible_iff_map_swap_compProd_eq.1 h⟩
  have key {u v : E → ℝ} (hu : MemLp u 2 π) (hv : MemLp v 2 π) :
      ∫ x, u x * ∫ y, v y ∂κ x ∂π = ∫ p, u p.1 * v p.2 ∂(π ⊗ₘ κ) := by
    have hu' : MemLp (fun p : E × E ↦ u p.1) 2 (π ⊗ₘ κ) :=
      MemLp.comp_of_map (by rwa [← Measure.fst, Measure.fst_compProd]) measurable_fst.aemeasurable
    have hv' : MemLp (fun p : E × E ↦ v p.2) 2 (π ⊗ₘ κ) :=
      MemLp.comp_of_map (by rwa [← Measure.snd, Measure.snd_compProd, h.invariant.def])
        measurable_snd.aemeasurable
    rw [Measure.integral_compProd (f := fun p : E × E ↦ u p.1 * v p.2) (hu'.integrable_mul hv')]
    simp_rw [integral_const_mul]
  rw [key hf hg, key hg hf, ← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  simp_rw [Prod.fst_swap, Prod.snd_swap, mul_comm]

end ProbabilityTheory.Kernel
