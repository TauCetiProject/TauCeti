/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen.Mixture
public import TauCeti.Examples.Probability.Gibbs.Dimer.Lozenge.Slope
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Edge.Basic

/-!
# Checks for the extreme points of slope fibres

For `ν₃ = (δ_{M₁} + δ_{M₂} + δ_{M₃}) / 3` (`TauCeti.Examples.LozengeFrozen.frozenAverage`, which
lies in `𝒢_inv`, is not ergodic and gives the invariant event `{M₁}` mass `1/3`, Checks in
`TauCeti.Examples.LozengeFrozen`, and has slope `(1/3, 1/3)`,
`TauCeti.Examples.LozengeSlope.lozengeSlope_frozenAverage`):

* `ν₃` is an extreme point of the slope fibre over `(1/3, 1/3)`
  (`frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq`);
* but `ν₃` is not an extreme point of `𝒢_inv`
  (`frozenAverage_notMem_extremePoints_lozengeGibbsInvariant`).

On the edge `t = 0`, for the alternating sequence `ε x = [x even]` (`alternating`), the average of
the point masses at `M_ε` and `M_{σε}` (`alternatingRowAverage`) is invariant and Gibbs, of slope
`(1/2, 0)`, and ergodic (`alternatingRowAverage_mem_lozengeGibbsInvariant`,
`lozengeSlope_alternatingRowAverage`, `ergodicVAdd_alternatingRowAverage`): it is the image under
`rowTiling` of the average `ν` of the point masses on the two-point `σ`-orbit of `ε`
(`alternatingRowAverage_eq_map`), on which `σ` acts transitively, so `ν` is `σ`-ergodic
(`ergodic_shift_alternatingOrbitMeasure`), and `TauCeti.ergodicVAdd_iff_ergodic_map_rowCode`
applies.
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift
open scoped ENNReal

namespace TauCeti.Examples.LozengeFrozenMixture

open LozengeFrozen

/-- `ν₃` is carried by the frozen tilings. -/
theorem ae_exists_eq_decide_k_eq_frozenAverage :
    ∀ᵐ ω ∂frozenAverage, ∃ k : Fin 3, ω = fun e => decide (e.k = k) := by
  rw [frozenAverage_def, Measure.ae_ennreal_smul_measure_iff (by simp), ae_add_measure_iff,
    ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq, ae_dirac_eq]
  exact ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ⟨2, rfl⟩⟩

/-- `ν₃` is an extreme point of the slope fibre over `(1/3, 1/3)`. -/
theorem frozenAverage_mem_extremePoints_setOf_lozengeSlope_eq :
    frozenAverage ∈ extremePoints ℝ≥0∞
      {ν | ν ∈ lozengeGibbsInvariant ∧ lozengeSlope ν = (1 / 3, 1 / 3)} := by
  have := (mem_lozengeGibbsInvariant_iff.1
    frozenAverage_mem_lozengeGibbsInvariant).1.isProbabilityMeasure
  exact LozengeSlope.lozengeSlope_frozenAverage ▸
    mem_extremePoints_setOf_lozengeSlope_eq_of_ae_exists_eq_decide_k_eq
      ae_exists_eq_decide_k_eq_frozenAverage

/-- `ν₃` is not an extreme point of `𝒢_inv`, since it is not ergodic. -/
theorem frozenAverage_notMem_extremePoints_lozengeGibbsInvariant :
    frozenAverage ∉ extremePoints ℝ≥0∞ lozengeGibbsInvariant := fun h =>
  not_ergodicVAdd_frozenAverage ((mem_extremePoints_lozengeGibbsInvariant_iff_ergodicVAdd
    frozenAverage_mem_lozengeGibbsInvariant).1 h)

/-! ### The alternating row tiling -/

/-- The alternating sequence `ε x = [x even]`. -/
def alternating (x : ℤ) : Bool :=
  decide (Even x)

/-- `σ` has order two on the alternating sequence. -/
theorem shift_shift_alternating : shift (-1) (shift (-1) alternating) = alternating := by
  funext x
  simp [alternating, ← add_assoc, Int.even_add, parity_simps]

/-- A measurable map sends a weighted sum of two point masses to the same weighted sum of the
point masses at the images. -/
private theorem map_smul_dirac_add_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (c : ℝ≥0∞) (a b : α) :
    (c • (Measure.dirac a + Measure.dirac b)).map f =
      c • (Measure.dirac (f a) + Measure.dirac (f b)) := by
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_add _ _ hf, Measure.map_dirac' hf,
    Measure.map_dirac' hf]

/-- The average of the point masses on the two-point `σ`-orbit of the alternating sequence. -/
def alternatingOrbitMeasure : Measure (ℤ → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac alternating + Measure.dirac (shift (-1) alternating))

theorem alternatingOrbitMeasure_def :
    alternatingOrbitMeasure =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac alternating + Measure.dirac (shift (-1) alternating)) :=
  (rfl)

instance : IsProbabilityMeasure alternatingOrbitMeasure :=
  ⟨by simp [alternatingOrbitMeasure_def, ENNReal.inv_two_add_inv_two]⟩

/-- `σ` acts transitively on the orbit, so the average of its point masses is `σ`-ergodic. -/
theorem ergodic_shift_alternatingOrbitMeasure :
    Ergodic (shift (A := Bool) (-1)) alternatingOrbitMeasure := by
  have hmp : MeasurePreserving (shift (A := Bool) (-1)) alternatingOrbitMeasure
      alternatingOrbitMeasure := by
    refine ⟨measurable_shift _, ?_⟩
    rw [alternatingOrbitMeasure_def, map_smul_dirac_add_dirac (measurable_shift _),
      shift_shift_alternating, add_comm]
  refine ⟨hmp, PreErgodic.of_preimage_eq_of_measurable (measurable_shift _)
    hmp.quasiMeasurePreserving fun A _ hinv => ?_⟩
  have hiff : shift (-1) alternating ∈ A ↔ alternating ∈ A := by
    rw [← mem_preimage, hinv]
  rw [Filter.eventuallyEmptyOrUniv_iff, alternatingOrbitMeasure_def,
    Measure.ae_ennreal_smul_measure_iff (by simp), Measure.ae_ennreal_smul_measure_iff (by simp),
    ae_add_measure_iff, ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
  simp only [Filter.eventually_pure, hiff]
  tauto

/-- The alternating orbit measure has density `1/2`. -/
theorem alternatingOrbitMeasure_real_apply_eq_true :
    alternatingOrbitMeasure.real {ε | ε 0 = true} = 1 / 2 := by
  rw [alternatingOrbitMeasure_def, measureReal_ennreal_smul_apply, measureReal_add_apply]
  simp [alternating]

/-- The average `(δ_{M_ε} + δ_{M_{σε}}) / 2` of the point masses at the row tilings of the
alternating sequence and of its shift. -/
def alternatingRowAverage : Measure (TriEdge → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (rowTiling alternating) +
    Measure.dirac (rowTiling (shift (-1) alternating)))

theorem alternatingRowAverage_def :
    alternatingRowAverage = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (rowTiling alternating) +
      Measure.dirac (rowTiling (shift (-1) alternating))) :=
  (rfl)

/-- `(δ_{M_ε} + δ_{M_{σε}}) / 2` is the image of the alternating orbit measure under `rowTiling`. -/
theorem alternatingRowAverage_eq_map :
    alternatingRowAverage = alternatingOrbitMeasure.map rowTiling := by
  rw [alternatingRowAverage_def, alternatingOrbitMeasure_def,
    map_smul_dirac_add_dirac continuous_rowTiling.measurable]

/-- The invariant Gibbs measure of slope `(1/2, 0)` whose row code is the alternating orbit
measure. -/
private theorem exists_alternating :
    ∃ μ ∈ lozengeGibbsInvariant, lozengeSlope μ = (1 / 2, 0) ∧
      (∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) ∧ μ.map rowCode = alternatingOrbitMeasure ∧
        μ = alternatingRowAverage := by
  obtain ⟨μ, hμ, hν⟩ := (bijOn_map_rowCode (1 / 2)).surjOn (a := alternatingOrbitMeasure)
    ⟨inferInstance, ergodic_shift_alternatingOrbitMeasure.toMeasurePreserving,
      alternatingOrbitMeasure_real_apply_eq_true⟩
  have hΦ := ((lozengeSlope_eq_mk_zero_iff_of_mem_lozengeGibbsInvariant hμ.1 _).1 hμ.2).1
  refine ⟨μ, hμ.1, hμ.2, hΦ, hν, ?_⟩
  rw [alternatingRowAverage_eq_map, ← hν, map_rowTiling_map_rowCode hΦ]

/-- `(δ_{M_ε} + δ_{M_{σε}}) / 2` is an invariant lozenge Gibbs measure. -/
theorem alternatingRowAverage_mem_lozengeGibbsInvariant :
    alternatingRowAverage ∈ lozengeGibbsInvariant := by
  obtain ⟨μ, hμ, -, -, -, rfl⟩ := exists_alternating
  exact hμ

/-- `(δ_{M_ε} + δ_{M_{σε}}) / 2` has slope `(1/2, 0)`. -/
theorem lozengeSlope_alternatingRowAverage : lozengeSlope alternatingRowAverage = (1 / 2, 0) := by
  obtain ⟨μ, -, hs, -, -, rfl⟩ := exists_alternating
  exact hs

/-- `(δ_{M_ε} + δ_{M_{σε}}) / 2` is ergodic under the translations. -/
theorem ergodicVAdd_alternatingRowAverage :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) alternatingRowAverage := by
  obtain ⟨μ, hμ, -, hΦ, hν, rfl⟩ := exists_alternating
  have := (mem_lozengeGibbsInvariant_iff.1 hμ).2
  exact (ergodicVAdd_iff_ergodic_map_rowCode hΦ).2 (hν ▸ ergodic_shift_alternatingOrbitMeasure)

end TauCeti.Examples.LozengeFrozenMixture
