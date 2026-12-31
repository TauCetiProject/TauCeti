/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.Probability.Process.SimpleProcess.Basic
public import TauCeti.Probability.Process.Variation
import TauCeti.MeasureTheory.Integral.Lebesgue.Variation
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Stieltjes.Variation
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Order.Interval.Finite
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# The elementary integral as a Stieltjes integral

The elementary integral `V ●[B] X` of a simple process `V` is a finite sum of increments of `X`.
This file identifies it, path by path, with the Stieltjes integral `∫_{(⊥, t]} B (V, dX)` when the
path of `X` is right-continuous and has finite variation, and bounds it by integrals of `‖V‖` for
the variation of `X`.

The agreement is stated for any vector measure `μ` of finite variation on `(⊥, t]` which gives mass
`X v ω - X u ω` to the intervals `(u, v]`, on a time index which may have gaps, such as `ℕ`. It is
then specialized, on a time index which may have gaps and whose closed intervals are compact, to the
Stieltjes measure of a monotone right-continuous path and to the Stieltjes vector measure of a path
of bounded variation on `[⊥, t]`, right-continuous within `[⊥, t]`.
The value of `V` at `⊥` does not contribute.

The bounds hold with no completeness assumption. The intervals of a simple process may overlap, so
the bounds do not follow from the triangle inequality in the defining sum: they are proved on the
intervals between consecutive endpoints of `V`, on which `V` is constant, and then added. They are
stated for any measure `m` dominating the increments of `X`, and, when the path of `X` is
right-continuous and has locally bounded variation, for the Stieltjes measure of its cumulative
variation `|X|`, which is the path of the variation process `TauCeti.variationProcess X ⊥`.

## Main statements

* `TauCeti.SimpleProcess.integral_apply_eq_setIntegral`: the elementary integral is the integral
  for a vector measure with the increments of `X`;
  `TauCeti.SimpleProcess.integral_apply_sub_eq_setIntegral` is the version for the increments of the
  integral.
* `TauCeti.SimpleProcess.integral_apply_eq_setIntegral_stieltjesMeasureOfMono`: the case of a
  monotone right-continuous path.
* `TauCeti.SimpleProcess.integral_apply_eq_setIntegral_vectorMeasureIcc`: the case of a path of
  bounded variation on `[⊥, t]`, right-continuous within `[⊥, t]`.
* `TauCeti.SimpleProcess.eVariationOn_integral_le_lintegral`: the variation of the path of
  `V ●[B] X` on `[s, t]` is at most `‖B‖ ∫_{(s, t]} ‖V‖ dm`, for a measure `m` dominating the
  increments of `X`.
* `TauCeti.SimpleProcess.locallyBoundedVariationOn_integral`: the elementary integral of a process
  with paths of locally bounded variation has paths of locally bounded variation.
* `TauCeti.SimpleProcess.eNorm_integral_sq_le`:
  `‖(V ●[B] X) t‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖V‖² d|X|` for a right-continuous path of locally
  bounded variation.
* `TauCeti.SimpleProcess.iSup_eNorm_integral_sq_le`: the same bound for the supremum over the times
  strictly before a time `τ`, in which only the values of `|X|` strictly before `τ` enter.
* `TauCeti.SimpleProcess.iSup_eNorm_integral_le_eVariationOn`: if `‖V‖ ≤ c` on `(⊥, T]`, then
  `sup_{t ≤ T} ‖(V ●[B] X) t‖ ≤ ‖B‖ c Var(X; [⊥, T])`, for an arbitrary path of `X`;
  `TauCeti.SimpleProcess.iSup_eNorm_integral_le_variationProcess` is the version for the variation
  process, when the path of `X` has bounded variation on `[⊥, T]`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982, Chapter VI.

## Provenance

The agreement with the Stieltjes integral and the bound of the squared integral follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion, commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne), files
`BrownianMotion/FiniteVariation/SimpleProcess.lean` (`stieltjesIntegralProcess_simpleProcess`) and
`BrownianMotion/Integral/ControlFiniteVariation.lean` (`HasFiniteVariation.eNorm_integral_sq_le` and
the supremum before a time in `HasFiniteVariation.isControlProcess`), by Rémy Degenne.
The statements here are for general measures with, or dominating, the increments of the integrator,
and the proofs were written for this file.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

namespace SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {s t : ι} {ω : Ω}

/-! ### Agreement with the Stieltjes integral -/

section Agreement

variable [MeasurableSpace ι] [TopologicalSpace ι] [ClosedIicTopology ι] [OpensMeasurableSpace ι]

/-- **The increments of the elementary integral are Stieltjes integrals.** Let `s ≤ t`. If the
vector measure `μ` has finite variation on `(s, t]` and gives mass `X v ω - X u ω` to the intervals
`(u, v]` with `s ≤ u ≤ v ≤ t`, then
`(V ●[B] X) t ω - (V ●[B] X) s ω = ∫_{(s, t]} B (V u ω) dμ(u)`. -/
theorem integral_apply_sub_eq_setIntegral [CompleteSpace G] (V : SimpleProcess E 𝓕) (hst : s ≤ t)
    {μ : VectorMeasure ι F} (hμ_fin : μ.variation (Ioc s t) ≠ ∞)
    (hμ : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → μ (Ioc u v) = X v ω - X u ω) :
    (V ●[B] X) t ω - (V ●[B] X) s ω = ∫ᵛ u in Ioc s t, V u ω ∂[B; μ] := by
  have hfin : IsFiniteMeasure (μ.restrict (Ioc s t)).variation := by
    rw [VectorMeasure.variation_restrict measurableSet_Ioc]
    exact isFiniteMeasure_restrict.2 hμ_fin
  rw [V.integral_apply_sub_integral_apply_eq_sum X hst,
    VectorMeasure.setIntegral_congr_fun (g := fun u ↦ ∑ p ∈ V.value.support,
      (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) u)
      (fun u (hu : u ∈ Ioc s t) ↦ V.apply_of_ne_bot (bot_le.trans_lt hu.1).ne' ω),
    VectorMeasure.integral_finsetSum _
      fun p _ ↦ (integrable_const _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp := V.le_of_mem_support_value p hp
  have h : Ioc p.1 p.2 ∩ Ioc s t = Ioc (max s (min p.1 t)) (max s (min p.2 t)) := by
    ext u; simp only [mem_inter_iff, mem_Ioc]; grind
  rw [VectorMeasure.integral_indicator_const _ measurableSet_Ioc,
    VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, h,
    hμ le_sup_left (by gcongr) (max_le hst inf_le_right)]

/-- **The elementary integral is the Stieltjes integral.** If the vector measure `μ` has finite
variation on `(⊥, t]` and gives mass `X v ω - X u ω` to the intervals `(u, v]` with `u ≤ v ≤ t`,
then `(V ●[B] X) t ω = ∫_{(⊥, t]} B (V u ω) dμ(u)`. The value of `V` at `⊥` does not contribute. -/
theorem integral_apply_eq_setIntegral [CompleteSpace G] (V : SimpleProcess E 𝓕)
    {μ : VectorMeasure ι F} (hμ_fin : μ.variation (Ioc ⊥ t) ≠ ∞)
    (hμ : ∀ ⦃u v⦄, u ≤ v → v ≤ t → μ (Ioc u v) = X v ω - X u ω) :
    (V ●[B] X) t ω = ∫ᵛ u in Ioc ⊥ t, V u ω ∂[B; μ] := by
  simpa using V.integral_apply_sub_eq_setIntegral (B := B) bot_le hμ_fin
    fun u v _ ↦ hμ (u := u) (v := v)

end Agreement

/-- Against a process whose path has bounded variation on `[⊥, t]` and is right-continuous within
`[⊥, t]`, the elementary integral is the integral for the Stieltjes vector measure of this path. The
path is arbitrary after `t`, and the time index may have gaps. -/
theorem integral_apply_eq_setIntegral_vectorMeasureIcc [MeasurableSpace ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [BorelSpace ι] [CompactIccSpace ι]
    [CompleteSpace F] [CompleteSpace G] (V : SimpleProcess E 𝓕)
    (hX : BoundedVariationOn (X · ω) (Icc ⊥ t))
    (hX_rc : ∀ u ∈ Icc ⊥ t, ContinuousWithinAt (X · ω) (Icc u t) u) :
    (V ●[B] X) t ω = ∫ᵛ u in Ioc ⊥ t, V u ω ∂[B; hX.vectorMeasureIcc bot_le] :=
  V.integral_apply_eq_setIntegral (measure_ne_top _ _) fun u v huv hv ↦
    hX.vectorMeasureIcc_Ioc bot_le (hX_rc u ⟨bot_le, huv.trans hv⟩) (hX_rc v ⟨bot_le, hv⟩)
      ⟨bot_le, huv.trans hv⟩ ⟨bot_le, hv⟩ huv

section Monotone

variable [MeasurableSpace ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [BorelSpace ι] [CompactIccSpace ι] {A : ι → Ω → ℝ}

/-- Against a process with a monotone right-continuous path, the elementary integral is the Bochner
integral for the Stieltjes measure of this path. The time index may have gaps. -/
theorem integral_apply_eq_setIntegral_stieltjesMeasureOfMono [CompleteSpace G]
    {B : E →L[ℝ] ℝ →L[ℝ] G} (V : SimpleProcess E 𝓕) (hA : Monotone (A · ω))
    (hA_rc : IsRightContinuous (A · ω)) (t : ι) :
    (V ●[B] A) t ω = ∫ u in Ioc ⊥ t, B (V u ω) 1 ∂stieltjesMeasureOfMono (A · ω) := by
  set m := stieltjesMeasureOfMono (A · ω)
  have hm (u v : ι) : m (Ioc u v) = ENNReal.ofReal (A v ω - A u ω) :=
    hA.stieltjesMeasureOfMono_Ioc hA_rc u v
  have hfin : IsFiniteMeasure (m.restrict (Ioc ⊥ t)) := ⟨by simp [hm]⟩
  -- the restriction of `m` to `(⊥, t]`, as a vector measure
  set μ : VectorMeasure ι ℝ := (m.restrict (Ioc ⊥ t)).withDensityᵥ fun _ ↦ (1 : ℝ) with hμ
  have hvar : μ.variation = m.restrict (Ioc ⊥ t) := Measure.variation_withDensityᵥ_one
  obtain ⟨C, hC⟩ := V.exists_norm_coe_le
  rw [V.integral_apply_eq_setIntegral (μ := μ) (by simp [hvar, hm]) fun u v huv hv ↦ ?_,
    VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero measurableSet_Ioc ?_,
    VectorMeasure.integral_withDensityᵥ B (integrable_const _) <|
      VectorMeasure.integrable_withDensityᵥ_of_bound
        V.isStronglyPredictable.stronglyMeasurable_path.aestronglyMeasurable C
        (ae_of_all _ fun u ↦ hC u ω)]
  · rw [hvar]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu hu' using absurd hu hu'
  · rw [hμ, withDensityᵥ_one_apply measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioc bot_le hv)]
    simp [measureReal_def, hm, hA huv]

end Monotone

/-! ### Bounds by a measure dominating the increments -/

section Dominated

variable [MeasurableSpace ι] [TopologicalSpace ι] [OpensMeasurableSpace ι] {m : Measure ι}

/-- If `s ≤ t` and a measure `m` dominates the increments of `X` within `[s, t]`, the increment of
the elementary integral satisfies `‖(V ●[B] X) t - (V ●[B] X) s‖ ≤ ‖B‖ ∫_{(s, t]} ‖V‖ dm`. -/
theorem eNorm_integral_apply_sub_le_lintegral [ClosedIicTopology ι] (V : SimpleProcess E 𝓕)
    (B : E →L[ℝ] F →L[ℝ] G) (hst : s ≤ t)
    (hm : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) :
    ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ≤ ‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ∂m := by
  refine Icc_induction_of_disjoint_Ioo (p := V.endpoints) (s := univ) (Q := fun a b ↦
    (∀ ⦃u v⦄, a ≤ u → u ≤ v → v ≤ b → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) →
    ‖(V ●[B] X) b ω - (V ●[B] X) a ω‖ₑ ≤ ‖B‖ₑ * ∫⁻ u in Ioc a b, ‖V u ω‖ₑ ∂m) ?_ ?_
    hst (subset_univ _) hm
  · intro a b hab _ hV hm
    replace hV (e : ι) (he : e ∈ V.endpoints) : e ∉ Ioo a b := disjoint_left.1 hV he
    rw [V.integral_apply_sub_integral_apply X hab hV, setLIntegral_congr_fun measurableSet_Ioc
      (g := fun _ ↦ ‖V b ω‖ₑ) (fun u hu ↦ by simp [V.apply_eq_of_mem_Ioc hV hu]),
      setLIntegral_const, ← mul_assoc]
    exact (B.le_opENorm₂ _ _).trans (by gcongr; exact hm le_rfl hab le_rfl)
  · intro a r b har hrb _ h₁ h₂ hab
    have h₁ := h₁ fun u v hu huv hv ↦ hab hu huv (hv.trans hrb)
    have h₂ := h₂ fun u v hu huv hv ↦ hab (har.trans hu) huv hv
    rw [← Ioc_union_Ioc_eq_Ioc har hrb, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), mul_add, ← sub_add_sub_cancel']
    exact (eNorm_add_le _ _).trans (add_le_add h₁ h₂)

variable [OrderClosedTopology ι]

/-- If a measure `m` dominates the increments of `X` within `[s, t]`, the variation of the path of
the elementary integral on `[s, t]` is at most `‖B‖ ∫_{(s, t]} ‖V‖ dm`. -/
theorem eVariationOn_integral_le_lintegral (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hm : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) :
    eVariationOn ((V ●[B] X) · ω) (Icc s t) ≤ ‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ∂m := by
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  refine eVariationOn.le_lintegral_of_edist_le_lintegral fun u v hu huv hv ↦ ?_
  rw [lintegral_const_mul' _ _ eNorm_ne_top, edist_comm, eDist_eq_eNorm_sub]
  exact V.eNorm_integral_apply_sub_le_lintegral B huv
    fun a b ha hab hb ↦ hm (hu.trans ha) hab (hb.trans hv)

/-- If `s ≤ t` and a measure `m` dominates the increments of `X` within `[s, t]`, the increment of
the elementary integral satisfies
`‖(V ●[B] X) t - (V ●[B] X) s‖² ≤ ‖B‖² m((s, t]) ∫_{(s, t]} ‖V‖² dm`. -/
theorem eNorm_integral_apply_sub_sq_le_lintegral (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hst : s ≤ t)
    (hm : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) :
    ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * m (Ioc s t) * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ^ 2 ∂m := by
  calc ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ^ 2
      ≤ (‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ∂m) ^ 2 := by
        gcongr; exact V.eNorm_integral_apply_sub_le_lintegral B hst hm
    _ ≤ ‖B‖ₑ ^ 2 * (m (Ioc s t) * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ^ 2 ∂m) := by
        rw [mul_pow]
        gcongr
        simpa using sq_lintegral_le (μ := m.restrict (Ioc s t)) (f := fun _ ↦ 1)
          (g := fun u ↦ ‖V u ω‖ₑ ^ 2) aemeasurable_const
          (V.isStronglyPredictable.stronglyMeasurable_path.eNorm.pow_const 2).aemeasurable (by simp)
    _ = _ := (mul_assoc _ _ _).symm

end Dominated

/-! ### Integrators with paths of locally bounded variation -/

/-- If the path of `X` has locally bounded variation, so does the path of the elementary
integral. -/
theorem locallyBoundedVariationOn_integral (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hX : LocallyBoundedVariationOn (X · ω) univ) :
    LocallyBoundedVariationOn ((V ●[B] X) · ω) univ := by
  classical
  have hmin (a : ι) : LocallyBoundedVariationOn (fun t ↦ X (min a t) ω) univ := by
    intro x y _ _
    refine ne_top_of_le_ne_top (hX (min a x) (min a y) (mem_univ _) (mem_univ _)) ?_
    exact eVariationOn.comp_le_of_monotoneOn (X · ω) (min a ·)
      (fun _ _ _ _ h ↦ min_le_min_left a h)
      fun z hz ↦ ⟨mem_univ _, min_le_min_left a hz.2.1, min_le_min_left a hz.2.2⟩
  simp only [integral_apply]
  induction V.value.support using Finset.induction_on with
  | empty => exact fun x y _ _ ↦ by simp [BoundedVariationOn, eVariationOn.constant_on]
  | insert p S hp ih =>
    simp only [Finset.sum_insert hp]
    exact ((B (V.value p ω)).lipschitzWith.comp_locallyBoundedVariationOn
      ((hmin p.2).sub (hmin p.1))).add ih

/-- If `s ≤ t` and `‖V‖ ≤ c` on `(s, t]` along the path of `ω`, the increment of the elementary
integral satisfies `‖(V ●[B] X) t - (V ●[B] X) s‖ ≤ ‖B‖ c Var(X; [s, t])`. The variation may be
infinite, and the path of `X` need not be right-continuous. -/
theorem eNorm_integral_apply_sub_le_eVariationOn (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    {c : ℝ} (hst : s ≤ t) (hV : ∀ u ∈ Ioc s t, ‖V u ω‖ ≤ c) :
    ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ≤
      ‖B‖ₑ * ENNReal.ofReal c * eVariationOn (X · ω) (Icc s t) := by
  refine Icc_induction_of_disjoint_Ioo (p := V.endpoints) (s := univ) (Q := fun a b ↦
    (∀ u ∈ Ioc a b, ‖V u ω‖ ≤ c) → ‖(V ●[B] X) b ω - (V ●[B] X) a ω‖ₑ ≤
      ‖B‖ₑ * ENNReal.ofReal c * eVariationOn (X · ω) (Icc a b)) ?_ ?_ hst (subset_univ _) hV
  · intro a b hab _ hVp hVc
    rcases hab.eq_or_lt with rfl | hab
    · simp
    rw [V.integral_apply_sub_integral_apply X hab.le fun e he ↦ disjoint_left.1 hVp he]
    refine (B.le_opENorm₂ _ _).trans ?_
    gcongr
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hVc b (right_mem_Ioc.2 hab))
    · rw [← eDist_eq_eNorm_sub]
      exact eVariationOn.edist_le (X · ω) (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le)
  · intro a r b har hrb _ h₁ h₂ hVc
    have h₁ := h₁ fun u hu ↦ hVc u ⟨hu.1, hu.2.trans hrb⟩
    have h₂ := h₂ fun u hu ↦ hVc u ⟨har.trans_lt hu.1, hu.2⟩
    have h_add := eVariationOn.Icc_add_Icc (X · ω) har hrb (mem_univ r)
    simp only [univ_inter] at h_add
    rw [← h_add, mul_add, ← sub_add_sub_cancel']
    exact (eNorm_add_le _ _).trans (add_le_add h₁ h₂)

/-- If `‖V‖ ≤ c` on `(⊥, T]` along the path of `ω`, then
`sup_{t ≤ T} ‖(V ●[B] X) t‖ ≤ ‖B‖ c Var(X; [⊥, T])`. The variation may be infinite, and the path of
`X` need not be right-continuous. -/
theorem iSup_eNorm_integral_le_eVariationOn (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    {c : ℝ} {T : ι} (hV : ∀ t ∈ Ioc ⊥ T, ‖V t ω‖ ≤ c) :
    ⨆ t ≤ T, ‖(V ●[B] X) t ω‖ₑ ≤
      ‖B‖ₑ * ENNReal.ofReal c * eVariationOn (X · ω) (Iic T) := by
  refine iSup₂_le fun t ht ↦ ?_
  have h := V.eNorm_integral_apply_sub_le_eVariationOn (X := X) B (bot_le (a := t))
    fun u hu ↦ hV u ⟨hu.1, hu.2.trans ht⟩
  rw [integral_bot, Pi.zero_apply, sub_zero, Icc_bot] at h
  refine h.trans ?_
  gcongr
  exact eVariationOn.mono _ (Iic_subset_Iic.2 ht)

/-- If the path of `X` has bounded variation on `[⊥, T]`, with cumulative variation `|X|`, and
`‖V‖ ≤ c` on `(⊥, T]` along this path, then `sup_{t ≤ T} ‖(V ●[B] X) t‖ ≤ ‖B‖ c |X|_T`. -/
theorem iSup_eNorm_integral_le_variationProcess (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    {c : ℝ} {T : ι} (hX : BoundedVariationOn (X · ω) (Iic T)) (hV : ∀ t ∈ Ioc ⊥ T, ‖V t ω‖ ≤ c) :
    ⨆ t ≤ T, ‖(V ●[B] X) t ω‖ₑ ≤
      ‖B‖ₑ * ENNReal.ofReal c * ENNReal.ofReal (variationProcess X ⊥ T ω) := by
  rw [variationProcess_bot_apply, ENNReal.ofReal_toReal hX]
  exact V.iSup_eNorm_integral_le_eVariationOn B hV

section Variation

variable [MeasurableSpace ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [BorelSpace ι] [CompactIccSpace ι]

omit [NormedSpace ℝ F] in
/-- The increments of a right-continuous path of locally bounded variation are dominated by the
Stieltjes measure of its cumulative variation: for `u ≤ v`, the norm of `X v ω - X u ω` is at most
the mass of `(u, v]`. -/
private theorem eNorm_sub_le_stieltjesMeasureOfMono (hX : LocallyBoundedVariationOn (X · ω) univ)
    (hX_rc : IsRightContinuous (X · ω)) {u v : ι} (huv : u ≤ v) :
    ‖X v ω - X u ω‖ₑ ≤ stieltjesMeasureOfMono (variationProcess X ⊥ · ω) (Ioc u v) := by
  simp only [variationProcess_apply]
  rw [← eDist_eq_eNorm_sub, edist_comm]
  exact hX.edist_le_stieltjesMeasureOfMono_variationOnFromTo hX_rc ⊥ huv

/-- For a right-continuous path of locally bounded variation with cumulative variation `|X|`, the
variation of the elementary integral on `[s, t]` is at most `‖B‖ ∫_{(s, t]} ‖V‖ d|X|`. -/
theorem eVariationOn_integral_le_lintegral_variationProcess (V : SimpleProcess E 𝓕)
    (B : E →L[ℝ] F →L[ℝ] G) (hX : LocallyBoundedVariationOn (X · ω) univ)
    (hX_rc : IsRightContinuous (X · ω)) (s t : ι) :
    eVariationOn ((V ●[B] X) · ω) (Icc s t) ≤
      ‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ
        ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) :=
  V.eVariationOn_integral_le_lintegral B fun _ _ _ huv _ ↦
    eNorm_sub_le_stieltjesMeasureOfMono hX hX_rc huv

/-- For a right-continuous path of locally bounded variation with cumulative variation `|X|`, the
elementary integral satisfies `‖(V ●[B] X) t‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖V‖² d|X|`. -/
theorem eNorm_integral_sq_le (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hX_rc : IsRightContinuous (X · ω)) (t : ι) :
    ‖(V ●[B] X) t ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * ENNReal.ofReal (variationProcess X ⊥ t ω) *
        ∫⁻ u in Ioc ⊥ t, ‖V u ω‖ₑ ^ 2
          ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) := by
  have h := V.eNorm_integral_apply_sub_sq_le_lintegral B (bot_le (a := t)) fun _ _ _ huv _ ↦
    eNorm_sub_le_stieltjesMeasureOfMono hX hX_rc huv
  rwa [(hX.monotone_variationProcess ⊥).stieltjesMeasureOfMono_Ioc
      (hX.isRightContinuous_variationProcess hX_rc ⊥), variationProcess_self, Pi.zero_apply,
    sub_zero, integral_bot, Pi.zero_apply, sub_zero] at h

/-- **The pathwise control inequality.** For a right-continuous path of locally bounded variation
with cumulative variation `|X|`, and a time `τ`, possibly infinite,
`sup_{t < τ} ‖(V ●[B] X) t‖² ≤ ‖B‖² (sup_{t < τ} |X|_t) ∫_{(⊥, τ)} ‖V‖² d|X|`. Only the values
of `|X|` strictly before `τ` enter. -/
theorem iSup_eNorm_integral_sq_le (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hX_rc : IsRightContinuous (X · ω))
    (τ : WithTop ι) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ), ‖(V ●[B] X) t ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * (⨆ (t : ι) (_ : (t : WithTop ι) < τ),
        ENNReal.ofReal (variationProcess X ⊥ t ω)) *
        ∫⁻ u in {u : ι | ⊥ < u ∧ (u : WithTop ι) < τ}, ‖V u ω‖ₑ ^ 2
          ∂stieltjesMeasureOfMono (variationProcess X ⊥ · ω) := by
  refine iSup₂_le fun t ht ↦ (V.eNorm_integral_sq_le B hX hX_rc t).trans ?_
  gcongr
  · exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ) ↦
      ENNReal.ofReal (variationProcess X ⊥ t ω)) t ht
  · exact fun u hu ↦ ⟨hu.1, (WithTop.coe_le_coe.2 hu.2).trans_lt ht⟩

end Variation

end SimpleProcess

end TauCeti
