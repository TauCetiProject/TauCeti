/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Hardy.Space
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# The martingale Hardy spaces `Hᵖ` and the spaces `Lᵖ` for `1 < p ≤ ∞`

Let `ℱ` be a filtration with σ-finite levels and a countable index set, and write
`ℱ₊ = ⨆ i, ℱ i`. The martingale Hardy space `Hᵖ` (`TauCeti.MartingaleHardySpace`) consists of
the `Lᵖ` classes with an `ℱ₊`-measurable representative whose martingale maximal function
`f★ = ⨆ i, ‖fᵢ‖` is in `Lᵖ`, with the seminorm `‖f★‖_p`. On a nonempty directed index set this
seminorm is a norm and `‖f‖_p ≤ ‖f★‖_p`
(`MeasureTheory.AEStronglyMeasurable.eNorm_le_eMartingaleHardyNorm`), so `Hᵖ` embeds
contractively into `Lᵖ`. This file bounds `‖f★‖_p` by `‖f‖_p` in the other direction for
`1 < p < ∞` on a linearly ordered index set, and deduces that `Hᵖ` is `Lᵖ` for `1 < p ≤ ∞`.

* Doob's inequality gives `‖f★‖_p ≤ p' ‖f‖_p` with `p' = p / (p - 1)` for `1 < p < ∞`
  (`MeasureTheory.Lp.eMartingaleHardyNorm_le_mul_eNorm`). With the bound `‖f★‖_∞ ≤ ‖f‖_∞`
  (`MeasureTheory.Lp.eMartingaleHardyNorm_top_le`), every `Lᵖ` class has finite maximal norm for
  `1 < p ≤ ∞`. Hence `Hᵖ` is the space of `ℱ₊`-measurable classes of `Lᵖ`
  (`TauCeti.mem_martingaleHardySpace_iff_of_one_lt`).
* On a nonempty linearly ordered index set these classes are the range of the inclusion of `Hᵖ`
  into `Lᵖ` (`TauCeti.MartingaleHardySpace.mem_range_toLpCLM_iff_of_one_lt`), the norms satisfy
  `‖f‖_p ≤ ‖f‖_{Hᵖ} ≤ p' ‖f‖_p` for `1 < p < ∞`
  (`TauCeti.MartingaleHardySpace.norm_le_mul_norm_toLpCLM_apply`), and for a filtration
  generating the σ-algebra the inclusion is an isomorphism of Banach spaces for `1 < p ≤ ∞`
  (`TauCeti.MartingaleHardySpace.continuousLinearEquivLpOfISupEq`).

Doob's inequality needs the linear order: on a directed set the maximal function is also taken
over incomparable times. At `p = ∞` a nonempty directed index set suffices, and the
identification is isometric (`TauCeti.MartingaleHardySpace.equivLpTopOfISupEq`, in
`TauCeti.Probability.Martingale.Hardy.Space`). At `p = 1` the inclusion of `H¹` into `L¹` need
not be surjective, even for a filtration generating the σ-algebra: for the dyadic filtration of the
unit interval and any nonzero real Banach space it is not
(`TauCeti.unitInterval.not_surjective_toLpCLM_one_dyadicFiltration`, in
`TauCeti.Probability.Martingale.Hardy.DyadicL1`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.2.a and §3.5.a, pp. 174–177 and 221–226.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] [Countable ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Doob's inequality for the martingale Hardy norm.** On a filtration with σ-finite levels,
indexed by a countable linear order, the martingale Hardy norm of an `Lᵖ` class, `1 < p < ∞`, is
at most `p / (p - 1)` times its `Lᵖ` norm. -/
theorem _root_.MeasureTheory.Lp.eMartingaleHardyNorm_le_mul_eNorm (u : Lp E p μ) (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    eMartingaleHardyNorm ℱ u ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) * ‖u‖ₑ := by
  -- Compute the Hardy norm on a martingale version of the relative conditional expectations.
  obtain ⟨g, hg, hgu, -⟩ := (Lp.memLp u).exists_martingaleOnCover_ae_eq Fact.out fun i ↦
    isRelativeCondExp_relativeCondExpLpCLM (𝕜 := ℝ) (ℱ.le i) u
  have hp1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have h := hg.eLpNorm_iSup_eNorm_le hp1
  rw [ENNReal.ofReal_toReal hp_top] at h
  rw [eMartingaleHardyNorm_eq_eLpNorm_of_isRelativeCondExp hgu, Lp.eNorm_def]
  refine h.trans ?_
  gcongr
  exact iSup_le fun i ↦ (hgu i).eLpNorm_le Fact.out

/-- For `1 < p ≤ ∞`, on a filtration with σ-finite levels indexed by a countable linear order,
every `Lᵖ` class has finite martingale Hardy norm. -/
private theorem eMartingaleHardyNorm_lt_top_of_one_lt (hp : 1 < p) (u : Lp E p μ) :
    eMartingaleHardyNorm ℱ u < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact (Lp.eMartingaleHardyNorm_top_le u).trans_lt eNorm_lt_top
  · exact (Lp.eMartingaleHardyNorm_le_mul_eNorm u hp hp_top).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- **`Hᵖ` is the space of terminal-measurable `Lᵖ` classes for `1 < p`.** On a filtration with
σ-finite levels, indexed by a countable linear order, a class belongs to `Hᵖ`, `1 < p ≤ ∞`, if and
only if it belongs to `Lᵖ` and is almost everywhere strongly measurable for the terminal σ-algebra
`⨆ i, ℱ i`. -/
theorem mem_martingaleHardySpace_iff_of_one_lt (hp : 1 < p) {f : Ω →ₘ[μ] E} :
    f ∈ MartingaleHardySpace 𝕜 E p ℱ μ ↔ f ∈ Lp E p μ ∧ AEStronglyMeasurable[⨆ i, ℱ i] f μ :=
  ⟨fun hf ↦ ⟨(mem_martingaleHardySpace_iff.1 hf).1, (mem_martingaleHardySpace_iff.1 hf).2.1⟩,
    fun ⟨hf, hfm⟩ ↦ mem_martingaleHardySpace_iff.2
      ⟨hf, hfm, eMartingaleHardyNorm_lt_top_of_one_lt hp ⟨f, hf⟩⟩⟩

namespace MartingaleHardySpace

variable [Nonempty ι]

/-- **The range of the inclusion of `Hᵖ` into `Lᵖ` for `1 < p`.** On a filtration with σ-finite
levels, indexed by a nonempty countable linear order, an `Lᵖ` class, `1 < p ≤ ∞`, is the image of
an `Hᵖ` input if and only if it is almost everywhere strongly measurable for the terminal
σ-algebra `⨆ i, ℱ i`. -/
theorem mem_range_toLpCLM_iff_of_one_lt (hp : 1 < p) {u : Lp E p μ} :
    u ∈ Set.range (toLpCLM 𝕜 E p ℱ μ) ↔ AEStronglyMeasurable[⨆ i, ℱ i] u μ :=
  mem_range_toLpCLM_iff.trans (and_iff_left (eMartingaleHardyNorm_lt_top_of_one_lt hp u))

/-- **Doob's inequality in `Hᵖ`.** On a filtration with σ-finite levels, indexed by a nonempty
countable linear order, the `Hᵖ` norm of an input, `1 < p < ∞`, is at most `p / (p - 1)` times
its `Lᵖ` norm. Together with `TauCeti.MartingaleHardySpace.norm_toLpCLM_apply_le`, the two norms
are equivalent. -/
theorem norm_le_mul_norm_toLpCLM_apply (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : MartingaleHardySpace 𝕜 E p ℱ μ) :
    ‖f‖ ≤ p.toReal / (p.toReal - 1) * ‖toLpCLM 𝕜 E p ℱ μ f‖ := by
  have hp1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hc : 0 ≤ p.toReal / (p.toReal - 1) :=
    div_nonneg (zero_le_one.trans hp1.le) (sub_nonneg.2 hp1.le)
  have h := Lp.eMartingaleHardyNorm_le_mul_eNorm (ℱ := ℱ) (toLpCLM 𝕜 E p ℱ μ f) hp hp_top
  rw [eMartingaleHardyNorm_toLpCLM, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (norm_nonneg _))).1 h

/-- For a filtration generating the σ-algebra and `1 < p ≤ ∞`, the inclusion of `Hᵖ` into `Lᵖ` is
bijective. -/
private theorem toLpCLM_bijective_of_one_lt (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m) :
    Function.Bijective (toLpCLM 𝕜 E p ℱ μ) :=
  ⟨toLpCLM_injective, fun u ↦ (mem_range_toLpCLM_iff_of_one_lt hp).2 <| by
    rw [hℱ]
    exact Lp.aestronglyMeasurable u⟩

/-- **`Hᵖ` is `Lᵖ` for `1 < p ≤ ∞`.** For a filtration with σ-finite levels, indexed by a nonempty
countable linear order, that generates the σ-algebra, the inclusion of `Hᵖ` into `Lᵖ`,
`1 < p ≤ ∞`, is an isomorphism of normed spaces. The `Lᵖ` norm is at most the `Hᵖ` norm, which
is at most `p / (p - 1)` times the `Lᵖ` norm for `p < ∞`
(`TauCeti.MartingaleHardySpace.norm_toLpCLM_apply_le` and
`TauCeti.MartingaleHardySpace.norm_le_mul_norm_toLpCLM_apply`) and equal to it for `p = ∞`, where
the identification is isometric even on a directed index set
(`TauCeti.MartingaleHardySpace.equivLpTopOfISupEq`). -/
def continuousLinearEquivLpOfISupEq (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m) :
    MartingaleHardySpace 𝕜 E p ℱ μ ≃L[𝕜] Lp E p μ :=
  (LinearEquiv.ofBijective (toLpCLM 𝕜 E p ℱ μ).toLinearMap
    (toLpCLM_bijective_of_one_lt hp hℱ)).toContinuousLinearEquivOfBounds
    1 (if p = ∞ then 1 else p.toReal / (p.toReal - 1))
    (fun f ↦ by simpa using norm_toLpCLM_apply_le f) fun u ↦ by
      obtain ⟨f, rfl⟩ := (toLpCLM_bijective_of_one_lt (𝕜 := 𝕜) hp hℱ).2 u
      have h := LinearEquiv.ofBijective_symm_apply_apply (toLpCLM 𝕜 E p ℱ μ).toLinearMap
        (h := toLpCLM_bijective_of_one_lt hp hℱ) f
      simp only [ContinuousLinearMap.coe_coe] at h
      rw [h]
      split_ifs with hp_top
      · subst hp_top
        rw [one_mul, norm_toLpCLM_top_apply_eq]
      · exact norm_le_mul_norm_toLpCLM_apply hp hp_top f

/-- The identification of `Hᵖ` with `Lᵖ`, `1 < p ≤ ∞`, is the inclusion of `Hᵖ` into `Lᵖ`. -/
theorem continuousLinearEquivLpOfISupEq_apply (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m)
    (f : MartingaleHardySpace 𝕜 E p ℱ μ) :
    continuousLinearEquivLpOfISupEq hp hℱ f = toLpCLM 𝕜 E p ℱ μ f := by
  simp [continuousLinearEquivLpOfISupEq, LinearEquiv.toContinuousLinearEquivOfBounds]

/-- As a continuous linear map, the identification of `Hᵖ` with `Lᵖ`, `1 < p ≤ ∞`, is the
inclusion of `Hᵖ` into `Lᵖ`. -/
@[simp]
theorem coe_continuousLinearEquivLpOfISupEq (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m) :
    (continuousLinearEquivLpOfISupEq (𝕜 := 𝕜) (E := E) (μ := μ) hp hℱ :
      MartingaleHardySpace 𝕜 E p ℱ μ →L[𝕜] Lp E p μ) = toLpCLM 𝕜 E p ℱ μ :=
  ContinuousLinearMap.ext (continuousLinearEquivLpOfISupEq_apply hp hℱ)

/-- The inclusion of `Hᵖ` into `Lᵖ`, `1 < p ≤ ∞`, inverts the identification of `Lᵖ` with `Hᵖ`. -/
@[simp]
theorem toLpCLM_continuousLinearEquivLpOfISupEq_symm_apply (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m)
    (u : Lp E p μ) :
    toLpCLM 𝕜 E p ℱ μ ((continuousLinearEquivLpOfISupEq hp hℱ).symm u) = u := by
  rw [← continuousLinearEquivLpOfISupEq_apply hp hℱ, ContinuousLinearEquiv.apply_symm_apply]

/-- The identification of `Hᵖ` with `Lᵖ`, `1 < p ≤ ∞`, preserves the underlying function class. -/
@[simp]
theorem coe_continuousLinearEquivLpOfISupEq_apply (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m)
    (f : MartingaleHardySpace 𝕜 E p ℱ μ) :
    (continuousLinearEquivLpOfISupEq hp hℱ f : Ω →ₘ[μ] E) = f := by
  rw [continuousLinearEquivLpOfISupEq_apply, coe_toLpCLM_apply]

/-- The inverse identification of `Lᵖ` with `Hᵖ`, `1 < p ≤ ∞`, preserves the underlying function
class. -/
@[simp]
theorem coe_continuousLinearEquivLpOfISupEq_symm_apply (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m)
    (u : Lp E p μ) :
    ((continuousLinearEquivLpOfISupEq (𝕜 := 𝕜) hp hℱ).symm u : Ω →ₘ[μ] E) = u := by
  rw [← coe_continuousLinearEquivLpOfISupEq_apply hp hℱ, ContinuousLinearEquiv.apply_symm_apply]

end MartingaleHardySpace

end TauCeti
