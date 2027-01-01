/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Relative entropy on a finite measurable space

For finite measures on a finite type, a reference measure that charges every singleton
dominates every measure. Its Kullback–Leibler divergence is the finite sum of the
`klFun` values of the ratios of singleton masses. This formula connects the
measure-theoretic entropy to finite matrix objectives, including the finite
Schrödinger problem and Sinkhorn scaling.

Mathlib's `InformationTheory.klDiv` includes the finite-measure mass correction; the
formula here uses its `klFun` representation, so it remains valid when the two total
masses differ. The Radon–Nikodym derivative at each atom is provided by
`MeasureTheory.Measure.rnDeriv_eq_measure_singleton_div`.

The log-ratio form also shows that `klDiv μ ν` tends to `0` as the point masses of `ν` tend to those
of `μ` (`TauCeti.tendsto_klDiv_zero_of_tendsto_measureReal_singleton`): the relative entropy of a
fixed law with respect to laws approximating it. The reverse relative entropy `klDiv ν μ` need not
tend to `0`: it is `⊤` as long as `ν` charges a point that `μ` does not. For a fixed reference
measure, `μ ↦ klDiv μ ν` is continuous along measures absolutely continuous with respect to `ν`
(`TauCeti.tendsto_klDiv_of_tendsto_measureReal_singleton`). On a finite discrete space this gives
`TauCeti.continuousOn_klDiv_of_finite` for the weak topology on probability measures.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {μ ν : Measure α}

/-- On a finite space with a full-support finite reference measure, relative entropy is the
finite sum of the `klFun` values of the ratios of singleton masses, weighted by the
reference masses. This includes the mass correction for unequal total masses. -/
theorem klDiv_eq_sum_klFun_singleton [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ x : α, ν {x} ≠ 0) :
    klDiv μ ν = ∑ x : α,
      ENNReal.ofReal (klFun ((μ {x} / ν {x}).toReal)) * ν {x} := by
  rw [klDiv_eq_lintegral_klFun_of_ac
    (absolutelyContinuous_of_forall_singleton_ne_zero hν),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.rnDeriv_eq_measure_singleton_div (hν x) (measure_ne_top ν _)]

/-- The log-ratio form of finite relative entropy, for `μ ≪ ν`. Points that `μ` does not charge
contribute nothing to the sum. The last two terms are Mathlib's finite-measure mass correction,
and cancel when the measures have the same mass. -/
theorem klDiv_eq_ofReal_sum_log_singleton [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : μ ≪ ν) :
    klDiv μ ν = ENNReal.ofReal
      ((∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ) := by
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  congr 3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : μ.real {x} = 0
  · simp [hx]
  · rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton _ _ x
      (fun h0 ↦ hx ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 (hac h0)))
      (measure_ne_top _ _)]

omit [Fintype α] in
/-- **Relative entropy vanishes along converging point masses.** On a finite space, if the
singleton masses of finite measures `ν b` converge to those of `μ`, then `klDiv μ (ν b)` tends to
`0`. No measure is assumed to charge every point. -/
theorem tendsto_klDiv_zero_of_tendsto_measureReal_singleton [Finite α] {β : Type*}
    {l : Filter β} [IsFiniteMeasure μ] {ν : β → Measure α} [∀ b, IsFiniteMeasure (ν b)]
    (h : ∀ x, Tendsto (fun b ↦ (ν b).real {x}) l (𝓝 (μ.real {x}))) :
    Tendsto (fun b ↦ klDiv μ (ν b)) l (𝓝 0) := by
  have := Fintype.ofFinite α
  have hac : ∀ᶠ b in l, μ ≪ ν b := by
    refine (eventually_all.2 fun x ↦ ?_).mono fun _ hb ↦
      absolutelyContinuous_of_forall_singleton_eq_zero hb
    by_cases hx : μ.real {x} = 0
    · exact Eventually.of_forall fun _ _ ↦ (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hx
    · exact ((h x).eventually_ne hx).mono fun _ hb h0 ↦
        (hb ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 h0)).elim
  have hform : ∀ᶠ b in l, klDiv μ (ν b) = ENNReal.ofReal
      ((∑ x : α, μ.real {x} * Real.log (μ.real {x} / (ν b).real {x})) +
        (ν b).real Set.univ - μ.real Set.univ) :=
    hac.mono fun _ hb ↦ klDiv_eq_ofReal_sum_log_singleton hb
  have hsum : Tendsto (fun b ↦ ∑ x : α, μ.real {x} * Real.log (μ.real {x} / (ν b).real {x})) l
      (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset α))]
    refine tendsto_finsetSum _ fun x _ ↦ ?_
    by_cases hx : μ.real {x} = 0
    · simpa [hx] using (tendsto_const_nhds (x := (0 : ℝ)))
    · have hlog := ((tendsto_const_nhds (x := μ.real {x})).div (h x) hx).log (by simp [hx])
      simpa [div_self hx] using hlog.const_mul (μ.real {x})
  have huniv : Tendsto (fun b ↦ (ν b).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
    simp_rw [← Finset.coe_univ, ← sum_measureReal_singleton]
    exact tendsto_finsetSum _ fun x _ ↦ h x
  have hlim := (hsum.add huniv).sub_const (μ.real Set.univ)
  rw [zero_add, sub_self] at hlim
  exact (Tendsto.congr' (hform.mono fun _ hb ↦ hb.symm)
    (ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hlim))

omit [Fintype α] in
/-- **Relative entropy is continuous along absolutely continuous measures.** On a finite space, if
finite measures `μ b` are eventually absolutely continuous with respect to `ν` and their singleton
masses converge to those of `μ₀`, then `klDiv (μ b) ν` tends to `klDiv μ₀ ν`. Without absolute
continuity the values `klDiv (μ b) ν = ∞` are possible for a finite limit. -/
theorem tendsto_klDiv_of_tendsto_measureReal_singleton [Finite α] {β : Type*} {l : Filter β}
    [IsFiniteMeasure ν] {μ₀ : Measure α} [IsFiniteMeasure μ₀] {μ : β → Measure α}
    [∀ b, IsFiniteMeasure (μ b)] (hac : ∀ᶠ b in l, μ b ≪ ν)
    (h : ∀ x, Tendsto (fun b ↦ (μ b).real {x}) l (𝓝 (μ₀.real {x}))) :
    Tendsto (fun b ↦ klDiv (μ b) ν) l (𝓝 (klDiv μ₀ ν)) := by
  have := Fintype.ofFinite α
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hac₀ : μ₀ ≪ ν := absolutelyContinuous_of_forall_singleton_eq_zero fun x hx ↦
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 <| tendsto_nhds_unique (h x) <|
      tendsto_const_nhds.congr' <| hac.mono fun b hb ↦ by simp [measureReal_def, hb hx]
  -- Each term is `ν {x}` times `φ (μ {x} / ν {x})`, for the continuous function `φ t = t log t`.
  have hterm (a b : ℝ) (hb : b = 0 → a = 0) :
      a * Real.log (a / b) = b * (a / b * Real.log (a / b)) := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [hb rfl]
    · field_simp
  have hform {ρ : Measure α} [IsFiniteMeasure ρ] (hρ : ρ ≪ ν) : klDiv ρ ν = ENNReal.ofReal
      ((∑ x : α, ν.real {x} * (ρ.real {x} / ν.real {x} * Real.log (ρ.real {x} / ν.real {x}))) +
        ν.real Set.univ - ∑ x : α, ρ.real {x}) := by
    rw [klDiv_eq_ofReal_sum_log_singleton hρ, sum_measureReal_singleton, Finset.coe_univ]
    simp_rw [← hterm _ _ fun h0 ↦ (measureReal_eq_zero_iff (measure_ne_top ρ _)).2
      (hρ ((measureReal_eq_zero_iff (measure_ne_top ν _)).1 h0))]
  rw [hform hac₀]
  refine Tendsto.congr' (hac.mono fun b hb ↦ (hform hb).symm) (ENNReal.tendsto_ofReal ?_)
  refine ((tendsto_finsetSum _ fun x _ ↦ ?_).add_const _).sub (tendsto_finsetSum _ fun x _ ↦ h x)
  exact ((Real.continuous_mul_log.tendsto _).comp ((h x).div_const _)).const_mul _

omit [Fintype α] in
/-- On a finite discrete space, relative entropy with respect to `μ` is continuous on the set of
probability measures that are absolutely continuous with respect to `μ`. -/
theorem continuousOn_klDiv_of_finite [Finite α] [TopologicalSpace α] [DiscreteTopology α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    ContinuousOn (fun ν : ProbabilityMeasure α ↦ klDiv (ν : Measure α) μ)
      {ν | (ν : Measure α) ≪ μ} := by
  intro ν _
  refine tendsto_klDiv_of_tendsto_measureReal_singleton self_mem_nhdsWithin fun a ↦ ?_
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_id.mono_left inf_le_left) (by simp)

end TauCeti

namespace MeasureTheory.Measure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- For finite measures on a finite product, KL divergence is matrix entropy plus Mathlib's
finite-measure mass correction when the first measure vanishes at every zero of the reference.
The measures are encoded by their singleton masses; no separate nonnegativity assumption on
`P` or `K` is needed. -/
theorem klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    (π R : Measure (ι × κ)) [IsFiniteMeasure π] [IsFiniteMeasure R]
    (P K : Matrix ι κ ℝ)
    (hπ : ∀ i j, π.real {(i, j)} = P i j)
    (hR : ∀ i j, R.real {(i, j)} = K i j)
    (hPK : ∀ i j, K i j = 0 → P i j = 0) :
    klDiv π R = ENNReal.ofReal
      (Matrix.relEntropy P K + R.real Set.univ - π.real Set.univ) := by
  have hac : π ≪ R := TauCeti.absolutelyContinuous_of_forall_singleton_eq_zero fun q hRq ↦ by
    have hKq : K q.1 q.2 = 0 := by
      rw [← hR q.1 q.2, Measure.real, hRq]
      simp
    have hPq := hPK q.1 q.2 hKq
    rw [← hπ q.1 q.2, Measure.real] at hPq
    exact ((ENNReal.toReal_eq_zero_iff _).mp hPq).resolve_right (measure_ne_top _ _)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr π R) (μ := π) (Integrable.of_finite)]
  have hsum :
      (∑ q : ι × κ, π.real {q} • llr π R q) =
        Matrix.relEntropy P K := by
    rw [Matrix.relEntropy_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hK : K i j = 0
    · simp [hπ i j, hPK i j hK]
    · have hRne : R {(i, j)} ≠ 0 := by
        intro hzero
        apply hK
        rw [← hR i j, Measure.real, hzero]
        simp
      simp only [smul_eq_mul]
      rw [llr_eq_log_real_div_real_singleton π R (i, j) hRne (measure_ne_top R _),
        hπ i j, hR i j]
      by_cases hP : P i j = 0
      · simp [hP]
      · rw [Real.log_div hP hK]
        ring
  rw [hsum]

end MeasureTheory.Measure
