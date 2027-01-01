/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.DenyLions
public import TauCeti.Examples.Analysis.PDE.Neumann.TwoIntervals
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-!
# A step function on two intervals: preconnectedness is load-bearing

On `Ω = (0, 1) ∪ (2, 3)` in `ℝ¹`, let `u` be the step function equal to `0` on `(0, 1)` and to `1`
on `(2, 3)`. It lies in `W^{1,2}(Ω)` with vanishing weak gradient, so its top seminorm `|u|_{1,2}`
is `0`, yet it is not almost everywhere constant on `Ω`. So the kernel of the top seminorm
(`TauCeti.Wkp.seminorm_top_eq_zero_iff`, with `m = 0`) is larger than the constants once `Ω` is
not preconnected.

The graph-norm distance from `u` to the constant `c` is `√(1/2 + 2 (c - 1/2)²)`, so the class of
`u` modulo constants has quotient norm `1/√2`, attained at `c = 1/2`, while the descended top
seminorm is `0`. Forgetting the gradient is a compact operator on `Ω`, since it is compact on each
interval, so the only hypothesis of the Deny–Lions lemma
`TauCeti.Wkp.exists_norm_le_quotientSeminorm_of_isCompactOperator` that fails here is
preconnectedness, and its conclusion fails too.

## Main declarations

* `TauCeti.Examples.TwoIntervalsStep.stepClass`: the class of the step function in `W^{1,2}(Ω)`.
* `TauCeti.Examples.TwoIntervalsStep.seminorm_one_stepClass`: its top seminorm is `0`.
* `TauCeti.Examples.TwoIntervalsStep.stepClass_notMem_polynomialClasses`: it is not almost
  everywhere constant.
* `TauCeti.Examples.TwoIntervalsStep.dist_sq_stepClass_of_ae_eq_const`: its squared distance to
  the constant `c`.
* `TauCeti.Examples.TwoIntervalsStep.norm_mkQL_stepClass` and
  `TauCeti.Examples.TwoIntervalsStep.quotientSeminorm_stepClass`: modulo constants, its quotient
  norm is `1/√2` and its top seminorm is `0`.
* `isCompactOperator_lowerOrderL_and_not_exists_norm_le_quotientSeminorm`, in the namespace
  `TauCeti.Examples.TwoIntervalsStep`: on `Ω` forgetting the gradient is compact, but the
  Deny–Lions bound fails, for every `1 ≤ p ≤ ∞`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.Examples.TwoIntervalsStep

open Wkp NeumannTwoIntervals

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "H" => Wkp volume twoIntervals 2 1
local notation "μ" => volume.restrict (twoIntervals : Set (EuclideanSpace ℝ (Fin 1)))

/-- The class in `W^{1,2}((0, 1) ∪ (2, 3))` of the step function equal to `0` on `(0, 1)` and to
`1` on `(2, 3)`. -/
def stepClass : H :=
  W1p.ofIsLocallyConstant
    (isLocallyConstant_domRestrict_indicator_add_indicator (PDE.intervalDomain 0 1).isOpen
      (PDE.intervalDomain 2 3).isOpen disjoint_intervalDomain coe_twoIntervals 0 1)
    (((memLp_const 0).indicator
        (PDE.intervalDomain 0 1).isOpen.measurableSet.nullMeasurableSet).add
      ((memLp_const 1).indicator
        (PDE.intervalDomain 2 3).isOpen.measurableSet.nullMeasurableSet))

/-- The value of the step class is the indicator of `(2, 3)`, almost everywhere on `Ω`. -/
theorem value_stepClass_ae :
    (value 1 stepClass : E → ℝ) =ᵐ[μ]
      (PDE.intervalDomain 2 3 : Set E).indicator fun _ => 1 := by
  rw [value_one]
  refine (W1p.value_ofIsLocallyConstant_ae _ _).trans (Filter.Eventually.of_forall fun x => ?_)
  simp

/-- The step class has vanishing weak gradient. -/
theorem iteratedGradient_stepClass : iteratedGradient 0 stepClass = 0 := by
  rw [iteratedGradient_zero]
  exact W1p.gradient_ofIsLocallyConstant _ _

/-- The top seminorm `|u|_{1,2}` of the step class is `0`. -/
theorem seminorm_one_stepClass : seminorm 1 1 le_rfl stepClass = 0 := by
  rw [seminorm_succ_self_apply, iteratedGradient_stepClass, norm_zero]

/-- The squared step minus `c` is `c²` plus `1 - 2c` on `(2, 3)`. -/
private theorem sq_indicator_sub (c : ℝ) (x : E) :
    ((PDE.intervalDomain 2 3 : Set E).indicator (fun _ => (1 : ℝ)) x - c) ^ 2 =
      c ^ 2 + (PDE.intervalDomain 2 3 : Set E).indicator (fun _ => 1 - 2 * c) x := by
  by_cases hx : x ∈ (PDE.intervalDomain 2 3 : Set E) <;> simp [hx]; ring

/-- **The distance from the step to a constant.** If `v ∈ W^{1,2}(Ω)` is almost everywhere the
constant `c`, then the squared graph-norm distance from the step class to `v` is
`1/2 + 2 (c - 1/2)²`: the value contributes `c²` on `(0, 1)` and `(1 - c)²` on `(2, 3)`, and the
gradient nothing. -/
theorem dist_sq_stepClass_of_ae_eq_const {v : H} {c : ℝ}
    (hv : (value 1 v : E → ℝ) =ᵐ[μ] fun _ => c) :
    dist stepClass v ^ 2 = 1 / 2 + 2 * (c - 1 / 2) ^ 2 := by
  have hmem : v ∈ polynomialClasses 1 0 :=
    mem_polynomialClasses_iff.2 ⟨_, const_mem_polynomialsDegLE (Fin 1) 0 c, hv⟩
  have he := (value_sub_ae 1 stepClass v).trans (value_stepClass_ae.sub hv)
  have hV : MeasurableSet (PDE.intervalDomain 2 3 : Set E) :=
    (PDE.intervalDomain 2 3).isOpen.measurableSet
  have hΩ : volume.real (twoIntervals : Set E) = 2 := by
    rw [coe_twoIntervals, measureReal_union disjoint_intervalDomain hV
        PDE.isBounded_intervalDomain.measure_lt_top.ne
        PDE.isBounded_intervalDomain.measure_lt_top.ne,
      PDE.volume_real_intervalDomain_of_le zero_le_one,
      PDE.volume_real_intervalDomain_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    norm_num
  have hVΩ : volume.real ((PDE.intervalDomain 2 3 : Set E) ∩ twoIntervals) = 1 := by
    rw [inter_eq_left.2 intervalDomain_two_three_subset,
      PDE.volume_real_intervalDomain_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    norm_num
  rw [dist_eq_norm, norm_sq_eq_sum_seminorm_sq, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [seminorm_sub_of_mem_polynomialClasses zero_lt_one le_rfl _ hmem, seminorm_one_stepClass,
    seminorm_zero_apply, L2.norm_sq_eq_integral_sq_of_ae_eq he]
  simp only [Pi.sub_apply, sq_indicator_sub]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hV), integral_const,
    integral_indicator_const _ hV, measureReal_restrict_apply_univ, hΩ,
    measureReal_restrict_apply hV, hVΩ]
  simp only [smul_eq_mul]
  ring

/-- **The step is not a constant.** The step class is not almost everywhere equal to a constant
on `Ω`, although its top seminorm vanishes (`seminorm_one_stepClass`). -/
theorem stepClass_notMem_polynomialClasses : stepClass ∉ polynomialClasses 1 0 := by
  intro hmem
  obtain ⟨q, hq, hv⟩ := mem_polynomialClasses_iff.1 hmem
  obtain ⟨c, rfl⟩ := (mem_polynomialsDegLE_zero_iff (Fin 1)).1 hq
  have h := dist_sq_stepClass_of_ae_eq_const hv
  rw [dist_self] at h
  nlinarith [sq_nonneg (c - 1 / 2)]

/-- Modulo constants, the top seminorm of the step class is still `0`. -/
theorem quotientSeminorm_stepClass :
    quotientSeminorm 0 (Submodule.Quotient.mk stepClass : H ⧸ polynomialClasses 1 0) = 0 :=
  (quotientSeminorm_mk 0 stepClass).trans seminorm_one_stepClass

/-- **The quotient norm of the step modulo constants is `1/√2`**, attained at the constant
`1/2`. -/
theorem norm_mkQL_stepClass : ‖(polynomialClasses 1 0).mkQL stepClass‖ = 1 / √2 := by
  rw [Submodule.norm_mkQL_apply, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
  apply le_antisymm
  · let q : polynomialsDegLE (Fin 1) 0 := ⟨fun _ => 1 / 2, const_mem_polynomialsDegLE _ 0 _⟩
    refine (Metric.infDist_le_dist_of_mem
      (polynomialL_mem_polynomialClasses isBounded_twoIntervals q)).trans ?_
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_stepClass_of_ae_eq_const (c := 1 / 2)
      (value_polynomialL_ae isBounded_twoIntervals 1 0 q)]
    norm_num
  · refine (Metric.le_infDist (Submodule.nonempty _)).2 fun v hmem => ?_
    obtain ⟨q, hq, hv⟩ := mem_polynomialClasses_iff.1 hmem
    obtain ⟨c, rfl⟩ := (mem_polynomialsDegLE_zero_iff (Fin 1)).1 hq
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_stepClass_of_ae_eq_const hv]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c - 1 / 2)])

/-- **The Deny–Lions lemma needs preconnectedness.** On `Ω = (0, 1) ∪ (2, 3)` and for every
`1 ≤ p ≤ ∞`, forgetting the gradient `W^{1,p}(Ω) → Lᵖ(Ω)` is a compact operator, as
`TauCeti.Wkp.exists_norm_le_quotientSeminorm_of_isCompactOperator` asks, but no constant bounds the
quotient norm modulo constants by the descended top seminorm, since `Ω` is not preconnected. -/
theorem isCompactOperator_lowerOrderL_and_not_exists_norm_le_quotientSeminorm {p : ℝ≥0∞}
    [Fact (1 ≤ p)] :
    IsCompactOperator (lowerOrderL (mu := volume) (Omega := twoIntervals) (p := p) 0) ∧
      ¬∃ C : ℝ, ∀ x : Wkp volume twoIntervals p 1 ⧸ polynomialClasses 1 0,
        ‖x‖ ≤ C * quotientSeminorm 0 x :=
  ⟨by
    -- `lowerOrderL 0` is the value map of `W1p`, which `Wkp … 1` unfolds to.
    have h : ⇑(lowerOrderL (mu := volume) (Omega := twoIntervals) (p := p) 0) =
        fun u => W1p.value u := funext fun u => by rw [lowerOrderL_apply, lowerOrder_zero]
    rw [h]
    exact isCompactOperator_value_twoIntervals,
    not_exists_norm_le_quotientSeminorm_of_not_isPreconnected isBounded_twoIntervals
      not_isPreconnected_twoIntervals⟩

end TauCeti.Examples.TwoIntervalsStep
