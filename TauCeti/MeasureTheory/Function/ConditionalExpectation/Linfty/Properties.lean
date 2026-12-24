/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Tower law, real-linear maps and the module property of the conditional expectation on `L∞`

This file proves three properties of the conditional expectation
`TauCeti.condExpLinftyCLM 𝕜 F hm μ` on `L∞(μ; F)`, for a sub-σ-algebra `m ≤ m0` on which `μ` is
σ-finite:

* the **tower law** for nested sub-σ-algebras `m' ≤ m` on which `μ` is σ-finite:
  `E[E[g | m] | m'] = E[g | m']` (`TauCeti.condExpLinftyCLM_condExpLinftyCLM_of_le`);
* it **commutes with continuous real-linear maps** `L : F → G`:
  `E[L ∘ g | m] = L ∘ E[g | m]` (`TauCeti.condExpLinftyCLM_compLp`); for scalar-valued classes,
  in particular, `E[conj g | m] = conj E[g | m]` (`TauCeti.condExpLinftyCLM_conj_ae_eq`);
* the **module property** against the `L²` projection: for `φ ∈ L∞(μ)` and an `m`-measurable
  `k ∈ L²(μ)`, `condExpL2 (φ k) = E[φ | m] k` (`TauCeti.condExpL2_mul_ae_eq`).

The tower law and the commutation with real-linear maps follow from the characterisation of
`E[· | m]` by `m`-measurability and its integrals over `m`-measurable sets of finite measure
(`TauCeti.ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq`). The module property follows from the
preservation of integrals against `m`-measurable scalar functions
(`TauCeti.integral_smul_condExpLinftyCLM_of_aestronglyMeasurable`) and the characterisation of
`condExpL2` by set integrals.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {α : Type*} (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedSpace 𝕜 F]
  {m' m m0 : MeasurableSpace α} {hm : m ≤ m0} {μ : Measure α} [SigmaFinite (μ.trim hm)]

/-- **Tower law.** For sub-σ-algebras `m' ≤ m ≤ m0` on which `μ` is σ-finite,
`E[E[g | m] | m'] = E[g | m']`. -/
theorem condExpLinftyCLM_condExpLinftyCLM_of_le (hm' : m' ≤ m)
    [SigmaFinite (μ.trim (hm'.trans hm))] (g : Lp F ∞ μ) :
    condExpLinftyCLM 𝕜 F (hm'.trans hm) μ (condExpLinftyCLM 𝕜 F hm μ g) =
      condExpLinftyCLM 𝕜 F (hm'.trans hm) μ g := by
  refine Lp.ext (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 (hm := hm'.trans hm) g
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ le_top hs.ne) (fun s hs hμs ↦ ?_)
    (aestronglyMeasurable_condExpLinftyCLM 𝕜 _))
  rw [setIntegral_condExpLinftyCLM 𝕜 _ hs hμs.ne,
    setIntegral_condExpLinftyCLM 𝕜 _ (hm' s hs) hμs.ne]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedSpace 𝕜 G]

/-- **The conditional expectation commutes with continuous real-linear maps**:
`E[L ∘ g | m] = L ∘ E[g | m]`. -/
theorem condExpLinftyCLM_compLp (L : F →L[ℝ] G) (g : Lp F ∞ μ) :
    condExpLinftyCLM 𝕜 G hm μ (L.compLp g) = L.compLp (condExpLinftyCLM 𝕜 F hm μ g) := by
  refine Lp.ext (EventuallyEq.trans ?_ (EventuallyEq.symm (L.coeFn_compLp _)))
  refine (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 (L.compLp g)
    (h := fun x ↦ L (condExpLinftyCLM 𝕜 F hm μ g x)) (fun s _ hs ↦ ?_) (fun s hs hμs ↦ ?_) ?_).symm
  · exact L.integrable_comp (integrableOn_Lp_of_measure_ne_top _ le_top hs.ne)
  · rw [L.integral_comp_comm (integrableOn_Lp_of_measure_ne_top _ le_top hμs.ne),
      setIntegral_condExpLinftyCLM 𝕜 _ hs hμs.ne,
      ← L.integral_comp_comm (integrableOn_Lp_of_measure_ne_top _ le_top hμs.ne)]
    exact setIntegral_congr_ae (hm s hs) ((L.coeFn_compLp g).mono fun x hx _ ↦ hx.symm)
  · exact L.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_condExpLinftyCLM 𝕜 g)

/-- **Conjugation.** For a scalar-valued class, `E[conj g | m] = conj E[g | m]`. -/
theorem condExpLinftyCLM_conj_ae_eq (g : Lp 𝕜 ∞ μ) :
    condExpLinftyCLM 𝕜 𝕜 hm μ ((RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).compLp g) =ᵐ[μ]
      fun x ↦ conj (condExpLinftyCLM 𝕜 𝕜 hm μ g x) := by
  rw [condExpLinftyCLM_compLp]
  filter_upwards [(RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).coeFn_compLp (condExpLinftyCLM 𝕜 𝕜 hm μ g)]
    with x hx
  simp [hx]

/-- **Module property.** For `φ ∈ L∞(μ)` and an `m`-measurable `k ∈ L²(μ)`, the `L²` projection
onto the `m`-measurable classes sends `φ k` to `E[φ | m] k`. -/
theorem condExpL2_mul_ae_eq (φ : Lp 𝕜 ∞ μ) {k : α → 𝕜} (hk : MemLp k 2 μ)
    (hkm : AEStronglyMeasurable[m] k μ) :
    (condExpL2 𝕜 𝕜 hm (((Lp.memLp φ).mul hk).toLp (⇑φ * k)) : α → 𝕜) =ᵐ[μ]
      fun x ↦ condExpLinftyCLM 𝕜 𝕜 hm μ φ x * k x := by
  have hEk : MemLp (⇑(condExpLinftyCLM 𝕜 𝕜 hm μ φ) * k) 2 μ := (Lp.memLp _).mul hk
  refine (Lp.ae_eq_of_forall_setIntegral_eq' 𝕜 hm _ (hEk.toLp _)
    ENNReal.ofNat_ne_top (fun s _ hs ↦ integrableOn_condExpL2_of_measure_ne_top hm hs.ne _)
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hs.ne)
    (fun s hs hμs ↦ ?_) (aestronglyMeasurable_condExpL2 hm _) ?_).trans hEk.coeFn_toLp
  · rw [integral_condExpL2_eq hm _ hs hμs.ne,
      setIntegral_congr_ae (hm s hs) (((Lp.memLp φ).mul hk).coeFn_toLp.mono fun x hx _ ↦ hx),
      setIntegral_congr_ae (hm s hs) (hEk.coeFn_toLp.mono fun x hx _ ↦ hx),
      ← integral_indicator (hm s hs), ← integral_indicator (hm s hs)]
    have hkind : AEStronglyMeasurable[m] (s.indicator k) μ := hkm.indicator' hs
    have h := integral_smul_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 (hm := hm) φ hkind
      ((integrable_indicator_iff (hm s hs)).2
        (haveI := isFiniteMeasure_restrict.2 hμs.ne; (hk.restrict s).integrable one_le_two))
    -- `(1_s k) • f = 1_s (f k)` pointwise
    have hind (f : α → 𝕜) : (fun x ↦ s.indicator k x • f x) = s.indicator (f * k) := by
      funext x
      rw [smul_eq_mul, mul_comm]
      exact (Set.indicator_mul_right s f k).symm
    rw [hind, hind] at h
    exact h.symm
  · exact ((aestronglyMeasurable_condExpLinftyCLM 𝕜 φ).mul hkm).congr hEk.coeFn_toLp.symm

end TauCeti
