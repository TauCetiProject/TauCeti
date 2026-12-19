/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Densities against a common measure, and normalizing a density

Let `λ` be a measure and let `ν₁ i`, `ν₂ i` be finitely many pairs of measures on a σ-compact
topological space, all finite on compact sets. The sum `ρ = λ + ∑ i, (ν₁ i + ν₂ i)` is finite on
compact sets and dominates all of them, so each signed difference `ν₁ i - ν₂ i` has a real density
`dν₁ i/dρ - dν₂ i/dρ` with respect to `ρ`, integrable on compact sets
(`MeasureTheory.Measure.exists_common_density_sub`).

This is how a vector-valued functional, given componentwise as differences of measures, is
represented by a single vector-valued density against one measure `ρ` which also dominates a
prescribed variation measure `λ`. Its pointwise norm is then compared with the density of `λ`
with respect to `ρ`, as in a polar decomposition.

The file also contains the normalization step of a polar decomposition
(`MeasureTheory.Measure.exists_norm_le_one_toReal_rnDeriv_smul_eq`): a measurable field `g`
dominated by the density `dλ/dρ` of `λ` with respect to `ρ` agrees `ρ`-almost everywhere with
`(dλ/dρ).toReal • σ`, where `σ` is a measurable field of norm at most one everywhere.
This `σ` is the unit field of the polar decomposition.

A countable family of finite measures can be rescaled by positive constants so that the rescaled
measures have measurable `[0, 1]`-valued densities with respect to one finite measure
(`MeasureTheory.exists_unitInterval_density`).

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §1.8 (the Riesz representation theorem for vector-valued functionals).
-/

public section

namespace MeasureTheory.Measure

/-- **Common densities.** For a measure `λ` and finitely many pairs of measures `ν₁ i`, `ν₂ i`, all
finite on compact sets of a σ-compact space, there is a measure `ρ`, finite on compact sets and
dominating `λ`, with respect to which each signed difference `ν₁ i - ν₂ i` has a measurable density
`f i`, integrable on compact sets: `∫ ψ dν₁ i - ∫ ψ dν₂ i = ∫ f i ψ dρ` for every `ψ` integrable
for `ν₁ i` and `ν₂ i`. -/
theorem exists_common_density_sub {X ι : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [Finite ι] (lam : Measure X) [IsFiniteMeasureOnCompacts lam]
    (ν₁ ν₂ : ι → Measure X)
    [∀ i, IsFiniteMeasureOnCompacts (ν₁ i)] [∀ i, IsFiniteMeasureOnCompacts (ν₂ i)] :
    ∃ ρ : Measure X, IsFiniteMeasureOnCompacts ρ ∧ lam ≪ ρ ∧ ∃ f : ι → X → ℝ,
      (∀ i, Measurable (f i)) ∧ (∀ i K, IsCompact K → IntegrableOn (f i) K ρ) ∧
      ∀ i (ψ : X → ℝ), Integrable ψ (ν₁ i) → Integrable ψ (ν₂ i) →
        Integrable (fun x => f i x * ψ x) ρ ∧
          ∫ x, f i x * ψ x ∂ρ = ∫ x, ψ x ∂ν₁ i - ∫ x, ψ x ∂ν₂ i := by
  have := Fintype.ofFinite ι
  set ρ : Measure X := lam + ∑ i, (ν₁ i + ν₂ i) with hρ
  have hρc : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK => by
    simp only [hρ, FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply]
    exact ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ENNReal.sum_lt_top.2 fun i _ =>
      ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩⟩
  -- Each `ν₁ i` and `ν₂ i` is dominated by `ρ`.
  have hac {i} {ν : Measure X} (hν : ν = ν₁ i ∨ ν = ν₂ i) : ν ≪ ρ := fun s hs => by
    simp only [hρ, FunLike.coe_add, FunLike.coe_sum, Pi.add_apply, Finset.sum_apply,
      add_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at hs
    rcases hν with rfl | rfl
    exacts [(hs.2 i).1, (hs.2 i).2]
  have hint {i} {ν : Measure X} (hν : ν = ν₁ i ∨ ν = ν₂ i) {K : Set X} (hK : IsCompact K) :
      IntegrableOn (fun x => (ν.rnDeriv ρ x).toReal) K ρ := by
    have : IsFiniteMeasureOnCompacts ν := by rcases hν with rfl | rfl <;> infer_instance
    exact Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  refine ⟨ρ, hρc, Measure.AbsolutelyContinuous.rfl.add_right _,
    fun i x => ((ν₁ i).rnDeriv ρ x).toReal - ((ν₂ i).rnDeriv ρ x).toReal,
    fun i => (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun i K hK => (hint (Or.inl rfl) hK).sub (hint (Or.inr rfl) hK), fun i ψ h₁ h₂ => ?_⟩
  have h₁' := (integrable_toReal_rnDeriv_mul_iff (hac (i := i) (Or.inl rfl))).2 h₁
  have h₂' := (integrable_toReal_rnDeriv_mul_iff (hac (i := i) (Or.inr rfl))).2 h₂
  simp only [sub_mul]
  refine ⟨h₁'.sub h₂', ?_⟩
  rw [integral_sub h₁' h₂', integral_toReal_rnDeriv_mul (hac (Or.inl rfl)),
    integral_toReal_rnDeriv_mul (hac (Or.inr rfl))]

/-- **Normalizing a density.** If a measurable field `g` has pointwise norm at most the density
`dλ/dρ` of a measure `λ` with respect to `ρ` (up to a `ρ`-null set), then `g` agrees
`ρ`-almost everywhere with `(dλ/dρ).toReal • σ` for a measurable field `σ` of norm at most one
everywhere. -/
theorem exists_norm_le_one_toReal_rnDeriv_smul_eq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {lam ρ : Measure X} [SigmaFinite lam]
    {g : X → E} (hgm : Measurable g) (hbound : ∀ᵐ x ∂ρ, ‖g x‖ₑ ≤ lam.rnDeriv ρ x) :
    ∃ σ : X → E, Measurable σ ∧ (∀ x, ‖σ x‖ ≤ 1) ∧
      ∀ᵐ x ∂ρ, (lam.rnDeriv ρ x).toReal • σ x = g x := by
  have hσm : Measurable fun x => (lam.rnDeriv ρ x).toReal⁻¹ • g x :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.inv).smul hgm
  have hle : ∀ᵐ x ∂ρ, ‖(lam.rnDeriv ρ x).toReal⁻¹ • g x‖ ≤ 1 := by
    filter_upwards [hbound, Measure.rnDeriv_lt_top lam ρ] with x hx hk
    have hle : ‖g x‖ ≤ (lam.rnDeriv ρ x).toReal := by
      rwa [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hk.ne] at hx
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ENNReal.toReal_nonneg, inv_mul_eq_div]
    exact div_le_one_of_le₀ hle ENNReal.toReal_nonneg
  have heq : ∀ᵐ x ∂ρ, (lam.rnDeriv ρ x).toReal • (lam.rnDeriv ρ x).toReal⁻¹ • g x = g x := by
    filter_upwards [hbound, Measure.rnDeriv_lt_top lam ρ] with x hx hk
    rcases eq_or_ne (lam.rnDeriv ρ x).toReal 0 with h0 | h0
    · have : g x = 0 := by
        rw [ENNReal.toReal_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · simpa [h0] using hx
        · exact absurd h0 hk.ne
      simp [h0, this]
    · rw [smul_inv_smul₀ h0]
  classical
  refine ⟨fun x => if ‖(lam.rnDeriv ρ x).toReal⁻¹ • g x‖ ≤ 1 then
      (lam.rnDeriv ρ x).toReal⁻¹ • g x else 0,
    hσm.ite (measurableSet_le hσm.norm measurable_const) measurable_const,
    fun x => by dsimp only; split_ifs with h <;> simp [h], ?_⟩
  filter_upwards [hle, heq] with x hx hq
  simpa [hx] using hq

end MeasureTheory.Measure

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

open Set in
/-- A countable family of finite measures can be rescaled by positive constants so that the rescaled
measures have `[0, 1]`-valued measurable densities with respect to one finite measure. -/
theorem MeasureTheory.exists_unitInterval_density {Θ X : Type*} [Countable Θ] [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsFiniteMeasure (P θ)] :
    ∃ (μ : Measure X) (c : Θ → ℝ≥0) (u : X → Θ → unitInterval), IsFiniteMeasure μ ∧
      (∀ θ, 0 < c θ) ∧ Measurable u ∧
      ∀ θ, c θ • P θ = μ.withDensity fun x ↦ ENNReal.ofReal (u x θ) := by
  obtain ⟨c, hc, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun θ ↦ P θ univ) fun θ ↦ measure_ne_top (P θ) univ
  let μ := Measure.sum fun θ ↦ c θ • P θ
  have hμ : IsFiniteMeasure μ := by
    refine ⟨(lt_of_eq_of_lt ?_ hsum).trans ENNReal.one_lt_top⟩
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, smul_apply, ENNReal.smul_def,
      smul_eq_mul, mul_comm]
  have hle (θ : Θ) : c θ • P θ ≤ μ := Measure.le_sum (fun θ ↦ c θ • P θ) θ
  refine ⟨μ, c, fun x θ ↦ projIcc 0 1 zero_le_one ((c θ • P θ).rnDeriv μ x).toReal, hμ, hc,
    Measurable.of_eval fun θ ↦ continuous_projIcc.measurable.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal, fun θ ↦ ?_⟩
  conv_lhs =>
    rw [← Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle θ))]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le (hle θ)] with x hx
  rw [Pi.one_apply] at hx
  rw [projIcc_of_mem zero_le_one ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using hx)⟩, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]
