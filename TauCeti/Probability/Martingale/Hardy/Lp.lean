/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Hardy.Space
public import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic
import TauCeti.Probability.Martingale.MaximalInequality.DyadicL1
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# The martingale Hardy spaces `Hᵖ` and the spaces `Lᵖ`

Let `ℱ` be a filtration with σ-finite levels and a countable index set, and write
`ℱ₊ = ⨆ i, ℱ i`. The martingale Hardy space `Hᵖ` (`TauCeti.MartingaleHardySpace`) consists of
the `Lᵖ` classes with an `ℱ₊`-measurable representative whose martingale maximal function
`f★ = ⨆ i, ‖fᵢ‖` is in `Lᵖ`, with norm `‖f★‖_p`. On a nonempty directed index set
`‖f‖_p ≤ ‖f★‖_p` (`MeasureTheory.AEStronglyMeasurable.eNorm_le_eMartingaleHardyNorm`), so `Hᵖ`
embeds contractively into `Lᵖ`. This file compares the two spaces in the three regimes of the
exponent, using bounds of `‖f★‖_p` by `‖f‖_p` in the other direction. The comparisons of the norms
on `Hᵖ` and the identifications of the spaces below assume a nonempty directed index set; the
upper bounds and the membership criteria do not.

* `p = ∞`. Every `fᵢ` is bounded by the essential supremum of `f`, so `‖f★‖_∞ ≤ ‖f‖_∞`
  (`MeasureTheory.Lp.eMartingaleHardyNorm_top_le`). Hence `H^∞` is the space of `ℱ₊`-measurable
  classes of `L^∞` (`TauCeti.mem_martingaleHardySpace_top_iff`). On a nonempty directed index set
  the two norms agree on it (`TauCeti.MartingaleHardySpace.norm_toLpCLM_apply_top`), and for a
  filtration generating the σ-algebra `H^∞` is isometrically `L^∞`
  (`TauCeti.MartingaleHardySpace.equivLpTopOfISupEq`).
* `1 < p < ∞`, on a linearly ordered index set. Doob's inequality gives
  `‖f★‖_p ≤ p' ‖f‖_p` with `p' = p / (p - 1)`
  (`TauCeti.eMartingaleHardyNorm_le_mul_eNorm`). Hence `Hᵖ` is again the space of
  `ℱ₊`-measurable classes of `Lᵖ` (`TauCeti.mem_martingaleHardySpace_iff_of_one_lt`). On a
  nonempty linearly ordered index set `‖f‖_p ≤ ‖f‖_{Hᵖ} ≤ p' ‖f‖_p`
  (`TauCeti.MartingaleHardySpace.norm_le_mul_norm_toLpCLM_apply`), and for a filtration
  generating the σ-algebra the inclusion is an isomorphism of Banach spaces
  (`TauCeti.MartingaleHardySpace.continuousLinearEquivLpOfISupEq`, which also covers `p = ∞`).
  Doob's inequality needs the linear order: on a directed set the maximal function is also taken
  over incomparable times.
* `p = 1`. The inclusion of `H¹` into `L¹` need not be surjective, even for a filtration
  generating the σ-algebra: for the dyadic filtration of the unit interval it is not
  (`TauCeti.unitInterval.not_surjective_toLpCLM_one_dyadicFiltration`), because some integrable
  function has a non-integrable dyadic maximal function
  (`TauCeti.unitInterval.exists_integrable_lintegral_iSup_enorm_condExp_eq_top`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.2.a and §3.5.a, pp. 174–177 and 221–226.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti

variable {Ω E ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section Norm

/-- **Doob's inequality for the martingale Hardy norm.** On a filtration with σ-finite levels,
indexed by a countable linear order, the martingale Hardy norm of an `Lᵖ` class, `1 < p < ∞`, is
at most `p / (p - 1)` times its `Lᵖ` norm. -/
theorem eMartingaleHardyNorm_le_mul_eNorm [LinearOrder ι] [Countable ι] {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : Lp E p μ) :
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

end Norm

section Membership

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [Countable ι]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If every `Lᵖ` class has finite martingale Hardy norm, then `Hᵖ` consists of the `Lᵖ` classes
that are almost everywhere strongly measurable for the terminal σ-algebra. -/
private theorem mem_martingaleHardySpace_iff_of_forall_lt_top [Preorder ι] {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] (h : ∀ u : Lp E p μ, eMartingaleHardyNorm ℱ u < ∞)
    {f : Ω →ₘ[μ] E} : f ∈ MartingaleHardySpace 𝕜 E p ℱ μ ↔
      f ∈ Lp E p μ ∧ AEStronglyMeasurable[⨆ i, ℱ i] f μ :=
  ⟨fun hf ↦ ⟨(mem_martingaleHardySpace_iff.1 hf).1, (mem_martingaleHardySpace_iff.1 hf).2.1⟩,
    fun ⟨hf, hfm⟩ ↦ mem_martingaleHardySpace_iff.2 ⟨hf, hfm, h ⟨f, hf⟩⟩⟩

/-- **`H^∞` is the space of terminal-measurable `L^∞` classes.** On a countable filtration with
σ-finite levels, a class belongs to `H^∞` if and only if it belongs to `L^∞` and is almost
everywhere strongly measurable for the terminal σ-algebra `⨆ i, ℱ i`. -/
theorem mem_martingaleHardySpace_top_iff [Preorder ι] {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] {f : Ω →ₘ[μ] E} :
    f ∈ MartingaleHardySpace 𝕜 E ∞ ℱ μ ↔ f ∈ Lp E ∞ μ ∧ AEStronglyMeasurable[⨆ i, ℱ i] f μ :=
  mem_martingaleHardySpace_iff_of_forall_lt_top fun u ↦
    (Lp.eMartingaleHardyNorm_top_le u).trans_lt eNorm_lt_top

/-- **`Hᵖ` is the space of terminal-measurable `Lᵖ` classes for `1 < p`.** On a filtration with
σ-finite levels, indexed by a countable linear order, a class belongs to `Hᵖ`, `1 < p ≤ ∞`, if and
only if it belongs to `Lᵖ` and is almost everywhere strongly measurable for the terminal σ-algebra
`⨆ i, ℱ i`. -/
theorem mem_martingaleHardySpace_iff_of_one_lt [LinearOrder ι] {ℱ : Filtration ι m}
    [SigmaFiniteFiltration μ ℱ] (hp : 1 < p) {f : Ω →ₘ[μ] E} :
    f ∈ MartingaleHardySpace 𝕜 E p ℱ μ ↔ f ∈ Lp E p μ ∧ AEStronglyMeasurable[⨆ i, ℱ i] f μ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact mem_martingaleHardySpace_top_iff
  exact mem_martingaleHardySpace_iff_of_forall_lt_top fun u ↦
    (eMartingaleHardyNorm_le_mul_eNorm hp hp_top u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

end Membership

namespace MartingaleHardySpace

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [Countable ι] [Nonempty ι]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a filtration generating the σ-algebra, if every `Lᵖ` class has finite martingale Hardy
norm, then the inclusion of `Hᵖ` into `Lᵖ` is surjective. -/
private theorem toLpCLM_surjective_of_forall_lt_top [Preorder ι] [IsDirected ι (· ≤ ·)]
    {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ] (hℱ : ⨆ i, ℱ i = m)
    (h : ∀ u : Lp E p μ, eMartingaleHardyNorm ℱ u < ∞) :
    Function.Surjective (toLpCLM 𝕜 E p ℱ μ) := fun u ↦ by
  have hu : AEStronglyMeasurable[⨆ i, ℱ i] u μ := by
    rw [hℱ]
    exact Lp.aestronglyMeasurable u
  exact ⟨⟨u, mem_martingaleHardySpace_iff.2 ⟨u.property, hu, h u⟩⟩, Subtype.ext (by simp)⟩

section Top

variable [Preorder ι] [IsDirected ι (· ≤ ·)] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]

/-- **The inclusion of `H^∞` into `L^∞` is isometric.** On a nonempty countable directed
filtration with σ-finite levels, the `L^∞` norm of an `H^∞` input is its `H^∞` norm. -/
@[simp]
theorem norm_toLpCLM_apply_top (f : MartingaleHardySpace 𝕜 E ∞ ℱ μ) :
    ‖toLpCLM 𝕜 E ∞ ℱ μ f‖ = ‖f‖ := by
  have hf : AEStronglyMeasurable[⨆ i, ℱ i] (toLpCLM 𝕜 E ∞ ℱ μ f) μ := by
    rw [coe_toLpCLM_apply]
    exact aestronglyMeasurable_terminal f
  rw [← toReal_eNorm, ← hf.eMartingaleHardyNorm_top_eq, eMartingaleHardyNorm_toLpCLM,
    toReal_eNorm]

/-- **`H^∞` is isometrically `L^∞`.** For a nonempty countable directed filtration with σ-finite
levels that generates the σ-algebra, the inclusion of `H^∞` into `L^∞` is a linear isometry
equivalence. -/
def equivLpTopOfISupEq (hℱ : ⨆ i, ℱ i = m) : MartingaleHardySpace 𝕜 E ∞ ℱ μ ≃ₗᵢ[𝕜] Lp E ∞ μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toLpCLM 𝕜 E ∞ ℱ μ).toLinearMap, norm_map' := norm_toLpCLM_apply_top }
    (toLpCLM_surjective_of_forall_lt_top hℱ fun u ↦
      (Lp.eMartingaleHardyNorm_top_le u).trans_lt eNorm_lt_top)

/-- The isometric identification of `H^∞` with `L^∞` is the inclusion of `H^∞` into `L^∞`. -/
theorem equivLpTopOfISupEq_apply (hℱ : ⨆ i, ℱ i = m) (f : MartingaleHardySpace 𝕜 E ∞ ℱ μ) :
    equivLpTopOfISupEq hℱ f = toLpCLM 𝕜 E ∞ ℱ μ f := by
  rw [equivLpTopOfISupEq, LinearIsometryEquiv.coe_ofSurjective, LinearIsometry.coe_mk,
    ContinuousLinearMap.coe_coe]

/-- The inclusion of `H^∞` into `L^∞` inverts the identification of `L^∞` with `H^∞`. -/
@[simp]
theorem toLpCLM_equivLpTopOfISupEq_symm_apply (hℱ : ⨆ i, ℱ i = m) (u : Lp E ∞ μ) :
    toLpCLM 𝕜 E ∞ ℱ μ ((equivLpTopOfISupEq hℱ).symm u) = u := by
  rw [← equivLpTopOfISupEq_apply hℱ, LinearIsometryEquiv.apply_symm_apply]

/-- The isometric identification of `H^∞` with `L^∞` preserves the underlying function class. -/
@[simp]
theorem coe_equivLpTopOfISupEq_apply (hℱ : ⨆ i, ℱ i = m) (f : MartingaleHardySpace 𝕜 E ∞ ℱ μ) :
    (equivLpTopOfISupEq hℱ f : Ω →ₘ[μ] E) = f := by
  rw [equivLpTopOfISupEq_apply, coe_toLpCLM_apply]

/-- The inverse identification of `L^∞` with `H^∞` preserves the underlying function class. -/
@[simp]
theorem coe_equivLpTopOfISupEq_symm_apply (hℱ : ⨆ i, ℱ i = m) (u : Lp E ∞ μ) :
    ((equivLpTopOfISupEq (𝕜 := 𝕜) hℱ).symm u : Ω →ₘ[μ] E) = u := by
  rw [← coe_equivLpTopOfISupEq_apply hℱ, LinearIsometryEquiv.apply_symm_apply]

end Top

section OneLt

variable [LinearOrder ι] {ℱ : Filtration ι m} [SigmaFiniteFiltration μ ℱ]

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
  have h := eMartingaleHardyNorm_le_mul_eNorm (ℱ := ℱ) hp hp_top (toLpCLM 𝕜 E p ℱ μ f)
  rw [eMartingaleHardyNorm_toLpCLM, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (norm_nonneg _))).1 h

/-- For a filtration generating the σ-algebra and `1 < p ≤ ∞`, the inclusion of `Hᵖ` into `Lᵖ` is
bijective. -/
private theorem toLpCLM_bijective_of_one_lt (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m) :
    Function.Bijective (toLpCLM 𝕜 E p ℱ μ) := by
  refine ⟨toLpCLM_injective, toLpCLM_surjective_of_forall_lt_top hℱ fun u ↦ ?_⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact (Lp.eMartingaleHardyNorm_top_le u).trans_lt eNorm_lt_top
  · exact (eMartingaleHardyNorm_le_mul_eNorm hp hp_top u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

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
        rw [one_mul, norm_toLpCLM_apply_top]
      · exact norm_le_mul_norm_toLpCLM_apply hp hp_top f

/-- The identification of `Hᵖ` with `Lᵖ`, `1 < p ≤ ∞`, is the inclusion of `Hᵖ` into `Lᵖ`. -/
theorem continuousLinearEquivLpOfISupEq_apply (hp : 1 < p) (hℱ : ⨆ i, ℱ i = m)
    (f : MartingaleHardySpace 𝕜 E p ℱ μ) :
    continuousLinearEquivLpOfISupEq hp hℱ f = toLpCLM 𝕜 E p ℱ μ f := by
  rw [continuousLinearEquivLpOfISupEq, LinearEquiv.toContinuousLinearEquivOfBounds,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe]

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

end OneLt

end MartingaleHardySpace

namespace unitInterval

/-- **`H¹` is a proper subspace of `L¹`.** For the dyadic filtration of the unit interval, which
generates its σ-algebra (`TauCeti.unitInterval.iSup_dyadicFiltration`), and a nonzero real Banach
space `E`, the inclusion of the martingale Hardy space `H¹` into `L¹` is not surjective. This is
in contrast with `1 < p ≤ ∞`, where the inclusion of `Hᵖ` into `Lᵖ` is an isomorphism
(`TauCeti.MartingaleHardySpace.continuousLinearEquivLpOfISupEq`,
`TauCeti.MartingaleHardySpace.equivLpTopOfISupEq`). -/
theorem not_surjective_toLpCLM_one_dyadicFiltration (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ Function.Surjective
      (MartingaleHardySpace.toLpCLM 𝕜 E 1 dyadicFiltration (volume : Measure I)) := by
  intro h
  obtain ⟨f, hf, hfmax⟩ := exists_integrable_lintegral_iSup_enorm_condExp_eq_top (E := E)
  obtain ⟨g, hg⟩ := h (hf.toL1 f)
  have hlt := (MartingaleHardySpace.eMartingaleHardyNorm_toLpCLM g).trans_lt eNorm_lt_top
  rw [hg, eMartingaleHardyNorm_one_eq_lintegral] at hlt
  refine hlt.ne (Eq.trans (lintegral_congr_ae ?_) hfmax)
  filter_upwards [ae_all_iff.2 fun n ↦ condExp_congr_ae (m := dyadicFiltration n)
    (Integrable.coeFn_toL1 hf)] with x hx
  simp only [hx]

end unitInterval

end TauCeti
