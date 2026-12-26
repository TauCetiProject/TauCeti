/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic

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

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {L : E} {ε x : ℝ}

/-- The integrals of a function over `{t | R ≤ |t|}` tend to `0` as `R → ∞`, once one of them
converges absolutely. -/
private theorem tendsto_setIntegral_le_abs_atTop {g : ℝ → E}
    (hg : IntegrableOn g {t : ℝ | ε < |t|}) :
    Tendsto (fun R : ℝ ↦ ∫ t in {t : ℝ | R ≤ |t|}, g t) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := g)
    (s := fun R : ℝ ↦ {t : ℝ | R ≤ |t|}) (fun R ↦ measurableSet_le measurable_const (by fun_prop))
    (fun R S hRS t (ht : S ≤ |t|) ↦ hRS.trans ht)
    ⟨ε + 1, hg.mono_set fun t (ht : ε + 1 ≤ |t|) ↦ (lt_add_one ε).trans_le ht⟩
  have hempty : ⋂ R : ℝ, {t : ℝ | R ≤ |t|} = ∅ :=
    eq_empty_of_forall_notMem fun t ht ↦ (lt_add_one |t|).not_ge (mem_iInter.1 ht (|t| + 1))
  rwa [hempty, setIntegral_empty] at h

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
  have htail := (tendsto_setIntegral_le_abs_atTop hε₀).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := atTop))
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

end TauCeti
