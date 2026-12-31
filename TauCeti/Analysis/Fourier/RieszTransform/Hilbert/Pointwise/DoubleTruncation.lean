/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The principal value as a limit over two cutoffs

The pointwise Hilbert transform `TauCeti.HasHilbertTransformAt f L x` truncates only near the
singularity: its approximants are the integrals of `f (x - t) / (π t)` over `ε < |t|`. The Fourier
analysis of the Hilbert kernel, and functions that do not decay, use the doubly truncated integrals
over `ε < |t| < R` instead, with `ε → 0⁺` and `R → ∞` independently. When the single truncations
converge absolutely the two limits are the same
(`TauCeti.hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel`); in particular this holds for
`f ∈ Lᵖ`, `1 ≤ p < ∞`, by `TauCeti.integrableOn_inv_sub_smul_of_memLp`.

Absolute convergence cannot be dropped. For `f = 1 + sin` the single truncations are Bochner
integrals of non-integrable functions, hence `0`, while the doubly truncated integrals at `x`
converge to `-cos x`.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Definition 5.1.1.
-/

public section

open scoped ENNReal
open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {L : E} {x : ℝ}

/-- **One cutoff or two.** If the truncated integrals of `f` at `x` converge absolutely for all
small `ε > 0`, then the principal value of the Hilbert transform exists at `x` and equals `L` if
and only if the doubly truncated integrals `∫_{ε < |t| < R} f (x - t) / (π t) dt` tend to `L` as
`ε → 0⁺` and `R → ∞` independently. -/
theorem hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2},
        (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  simp only [integrableOn_inv_sub_smul_iff_integrableOn_hilbertKernel] at hf
  obtain ⟨ε₀, hε₀⟩ := hf.exists
  have htail₀ : Tendsto (fun R : ℝ ↦ ∫ t in {t : ℝ | R ≤ |t|}, (Real.pi * t)⁻¹ • f (x - t)) atTop
      (𝓝 0) := by
    refine (tendsto_setIntegral_setOf_le hε₀ (ν := fun t ↦ |t|) (by fun_prop)).congr' ?_
    filter_upwards [eventually_gt_atTop ε₀] with R hR
    have hmeas : MeasurableSet {t : ℝ | R ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
    have hsub : {t : ℝ | R ≤ |t|} ⊆ {t : ℝ | ε₀ < |t|} := fun t (ht : R ≤ |t|) ↦ hR.trans_le ht
    rw [Measure.restrict_restrict hmeas, inter_eq_left.2 hsub]
  have htail := htail₀.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop))
  -- The single truncation is the double one plus the integral over `{t | R ≤ |t|}`.
  have hadd : ∀ᶠ r : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, hilbertTruncated f r.1 x =
      (∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2}, (Real.pi * t)⁻¹ • f (x - t)) +
        ∫ t in {t : ℝ | r.2 ≤ |t|}, (Real.pi * t)⁻¹ • f (x - t) := by
    filter_upwards [prod_mem_prod (hf.and (Ioo_mem_nhdsGT zero_lt_one))
      (eventually_ge_atTop (1 : ℝ))] with r hr
    obtain ⟨⟨hint, hr₁⟩, hr₂ : 1 ≤ r.2⟩ := hr
    have hset : {t : ℝ | r.1 < |t|} = {t : ℝ | r.1 < |t| ∧ |t| < r.2} ∪ {t : ℝ | r.2 ≤ |t|} := by
      ext t
      have := hr₁.2.trans_le hr₂
      simp only [mem_ofPred_eq, mem_union]
      grind
    have hdisj : Disjoint {t : ℝ | r.1 < |t| ∧ |t| < r.2} {t : ℝ | r.2 ≤ |t|} :=
      disjoint_left.2 fun t (ht : r.1 < |t| ∧ |t| < r.2) ht' ↦ ht.2.not_ge ht'
    rw [hset] at hint
    rw [hilbertTruncated_eq_integral_hilbertKernel, hset, setIntegral_union hdisj
      (measurableSet_le measurable_const (by fun_prop)) (hint.mono_set subset_union_left)
      (hint.mono_set subset_union_right)]
  rw [hasHilbertTransformAt_iff_tendsto]
  constructor
  · intro h
    have := (h.comp (tendsto_fst (g := (atTop : Filter ℝ)))).sub htail
    rw [sub_zero] at this
    refine this.congr' (hadd.mono fun r hr ↦ ?_)
    simp only [Function.comp_apply, hr, add_sub_cancel_right]
  · intro h
    have := h.add htail
    rw [add_zero] at this
    rw [← map_fst_prod (𝓝[>] (0 : ℝ)) (atTop : Filter ℝ), tendsto_map'_iff]
    exact this.congr' (hadd.mono fun r hr ↦ hr.symm)

/-- For `f ∈ Lᵖ`, `1 ≤ p < ∞`, a limit of the integrals over `ε < |t| < R` is the principal
value. -/
theorem hasHilbertTransformAt_of_tendsto {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p)
    (h : Tendsto (fun u : ℝ × ℝ ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
      (Real.pi * t)⁻¹ • f (x - t)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L)) :
    HasHilbertTransformAt f L x :=
  (hasHilbertTransformAt_iff_tendsto_integral_hilbertKernel
    (eventually_nhdsWithin_of_forall fun _ hε ↦
      integrableOn_inv_sub_smul_of_memLp hp hp_top hf x hε)).2 h

end TauCeti
