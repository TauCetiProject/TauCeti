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
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# The elementary integral as a Stieltjes integral

The elementary integral `V ●[B] X` of a simple process `V` is a finite sum of increments of `X`.
This file identifies it, path by path, with the Stieltjes integral `∫_{(⊥, t]} B (V, dX)` when the
path of `X` has finite variation, and bounds it by integrals of `‖V‖` for the variation of `X`.

The agreement is stated for any vector measure `μ` of finite variation on `(⊥, t]` which gives mass
`X v ω - X u ω` to the intervals `(u, v]`, on a time index which may have gaps, such as `ℕ`. It is
then specialized to the Stieltjes measure of a monotone path, on the same time indices, and to the
Stieltjes vector measure of a path of bounded variation on a densely ordered time index. The value
of `V` at `⊥` does not contribute.

The bounds hold with no completeness assumption. The intervals of a simple process may overlap, so
the bounds do not follow from the triangle inequality in the defining sum: they are proved on the
intervals between consecutive endpoints of `V`, on which `V` is constant, and then added. They are
stated for any measure `m` dominating the increments of `X`, and for the Stieltjes measure of the
cumulative variation `|X| = variationOnFromTo (X · ω) univ ⊥`.

## Main statements

* `TauCeti.SimpleProcess.integral_apply_eq_setIntegral`: the elementary integral is the integral
  for a vector measure with the increments of `X`;
  `TauCeti.SimpleProcess.integral_sub_eq_setIntegral` is the version for the increments of the
  integral.
* `TauCeti.SimpleProcess.integral_apply_eq_setIntegral_stieltjesMeasureOfMono`: the case of a
  monotone right-continuous path; `integral_mul_apply_eq_setIntegral_stieltjesMeasureOfMono` is its
  version for a real simple process.
* `TauCeti.SimpleProcess.integral_apply_eq_setIntegral_vectorMeasureIcc`: the case of a
  right-continuous path of bounded variation on a densely ordered time index.
* `TauCeti.SimpleProcess.eVariationOn_integral_le_lintegral`: the variation of the path of
  `V ●[B] X` on `[s, t]` is at most `‖B‖ ∫_{(s, t]} ‖V‖ dm`.
* `TauCeti.SimpleProcess.locallyBoundedVariationOn_integral`: the elementary integral of a process
  with paths of locally bounded variation has paths of locally bounded variation.
* `TauCeti.SimpleProcess.eNorm_integral_sq_le`:
  `‖(V ●[B] X) t‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖V‖² d|X|`.
* `TauCeti.SimpleProcess.iSup_eNorm_integral_sq_le`: the same bound for the supremum over the times
  strictly before a time `τ`, in which only the values of `|X|` strictly before `τ` enter.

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

/-- A transitive relation which holds between `s ≤ t` whenever no point of the finite set `K` lies
strictly between them holds for all `s ≤ t`. -/
private theorem of_forall_notMem_Ioo {ι : Type*} [LinearOrder ι] (K : Finset ι) {P : ι → ι → Prop}
    (htrans : ∀ ⦃s r t⦄, s ≤ r → r ≤ t → P s r → P r t → P s t)
    (hcell : ∀ ⦃s t⦄, s ≤ t → (∀ k ∈ K, k ∉ Ioo s t) → P s t) {s t : ι} (hst : s ≤ t) :
    P s t := by
  induction hn : (K.filter (· ∈ Ioo s t)).card using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
    subst hn
    by_cases h : ∀ k ∈ K, k ∉ Ioo s t
    · exact hcell hst h
    push Not at h
    obtain ⟨k, hkK, hk⟩ := h
    refine htrans hk.1.le hk.2.le (ih _ (Finset.card_lt_card ?_) hk.1.le rfl)
      (ih _ (Finset.card_lt_card ?_) hk.2.le rfl)
    · refine (Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2
        ⟨k, by simp [hkK, hk.1, hk.2], by simp⟩
      simp only [Finset.mem_filter, mem_Ioo] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.trans hk.2⟩
    · refine (Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2
        ⟨k, by simp [hkK, hk.1, hk.2], by simp⟩
      simp only [Finset.mem_filter, mem_Ioo] at hx ⊢
      exact ⟨hx.1, hk.1.trans hx.2.1, hx.2.2⟩

namespace SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {s t : ι} {ω : Ω}

/-- If `ν` gives mass `X v ω - X u ω` to the intervals `(u, v]` with `s ≤ u ≤ v ≤ t`, the increment
of the elementary integral over `(s, t]` is the sum of the heights paired with the masses of
their intervals in `(s, t]`. -/
private theorem integral_sub_eq_sum (V : SimpleProcess E 𝓕) (hst : s ≤ t) {ν : Set ι → F}
    (hν₀ : ν ∅ = 0) (hν : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ν (Ioc u v) = X v ω - X u ω) :
    (V ●[B] X) t ω - (V ●[B] X) s ω =
      ∑ p ∈ V.value.support, B (V.value p ω) (ν (Ioc s t ∩ Ioc p.1 p.2)) := by
  rw [integral_apply, integral_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp := V.le_of_mem_support_value p hp
  rw [← map_sub, Ioc_inter_Ioc]
  congr 1
  rcases le_total p.2 s with h2 | h2
  · rw [Ioc_eq_empty (by simp [h2]), hν₀, min_eq_left h2, min_eq_left (h2.trans hst),
      min_eq_left (hp.trans h2), min_eq_left (hp.trans (h2.trans hst)), sub_self]
  rcases le_total t p.1 with h1 | h1
  · rw [Ioc_eq_empty (by simp [h1]), hν₀, min_eq_right (h1.trans hp), min_eq_right h1,
      min_eq_right (hst.trans h1), min_eq_right h2]
    simp
  · rw [hν le_sup_left (le_inf (sup_le hst h1) (sup_le h2 hp)) inf_le_left, min_eq_right h2,
      min_eq_left h1, min_comm t]
    rcases le_total p.1 s with h | h
    · rw [min_eq_left h, sup_eq_left.2 h]; abel
    · rw [min_eq_right h, sup_eq_right.2 h]; abel

/-- If no endpoint of the simple process `V` lies strictly between `s ≤ t`, then `V` has a constant
value `c` on `(s, t]`, and the increment of `V ●[B] X` over `(s, t]` is `B c (X t - X s)`. -/
private theorem exists_forall_apply_eq (V : SimpleProcess E 𝓕) (hst : s ≤ t)
    (h : ∀ p ∈ V.value.support, p.1 ∉ Ioo s t ∧ p.2 ∉ Ioo s t) (B : E →L[ℝ] F →L[ℝ] G)
    (X : ι → Ω → F) (ω : Ω) :
    ∃ c, (∀ u ∈ Ioc s t, V u ω = c) ∧
      (V ●[B] X) t ω - (V ●[B] X) s ω = B c (X t ω - X s ω) := by
  classical
  rcases hst.eq_or_lt with rfl | hst'
  · exact ⟨0, by simp, by simp⟩
  refine ⟨∑ p ∈ V.value.support, if p.1 ≤ s ∧ t ≤ p.2 then V.value p ω else 0, fun u hu ↦ ?_, ?_⟩
  · rw [V.apply_of_ne_bot (bot_le.trans_lt hu.1).ne']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := h p hp
    simp only [indicator_apply, mem_Ioc, mem_Ioo] at this hu ⊢
    grind
  · rw [integral_apply, integral_apply, ← Finset.sum_sub_distrib, map_sum,
      sum_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h12 := V.le_of_mem_support_value p hp
    obtain ⟨h1, h2⟩ := h p hp
    simp only [mem_Ioo, not_and, not_lt] at h1 h2
    rw [← map_sub]
    rcases le_or_gt p.1 s with hp1 | hp1
    · rcases le_or_gt p.2 s with hp2 | hp2
      · simp [hp2, hp1, hp1.trans hst, hp2.trans hst, (hp2.trans_lt hst').not_ge]
      · simp [hp1, hp1.trans hst, hp2.le, h2 hp2]
    · simp [hp1.not_ge, hp1.le, h1 hp1, (h1 hp1).trans h12, hst.trans ((h1 hp1).trans h12)]

/-! ### Agreement with the Stieltjes integral -/

section Agreement

variable [MeasurableSpace ι] [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι]

/-- **The increments of the elementary integral are Stieltjes integrals.** If the vector measure
`μ` has finite variation on `(s, t]` and gives mass `X v ω - X u ω` to the intervals `(u, v]`
with `s ≤ u ≤ v ≤ t`, then `(V ●[B] X) t ω - (V ●[B] X) s ω = ∫_{(s, t]} B (V u ω) dμ(u)`. -/
theorem integral_sub_eq_setIntegral [CompleteSpace G] (V : SimpleProcess E 𝓕) (hst : s ≤ t)
    {μ : VectorMeasure ι F} (hμ_fin : μ.variation (Ioc s t) ≠ ∞)
    (hμ : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → μ (Ioc u v) = X v ω - X u ω) :
    (V ●[B] X) t ω - (V ●[B] X) s ω = ∫ᵛ u in Ioc s t, V u ω ∂[B; μ] := by
  have hfin (A : Set ι) : IsFiniteMeasure (μ.variation.restrict (Ioc s t ∩ A)) :=
    ⟨by simpa using (measure_mono inter_subset_left).trans_lt hμ_fin.lt_top⟩
  have hfin' : IsFiniteMeasure (μ.restrict (Ioc s t)).variation := by
    rw [VectorMeasure.variation_restrict measurableSet_Ioc]
    simpa using hfin univ
  rw [integral_sub_eq_sum V hst (ν := μ) (by simp) hμ,
    VectorMeasure.setIntegral_congr_fun (g := fun u ↦ ∑ p ∈ V.value.support,
      (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) u)
      (fun u (hu : u ∈ Ioc s t) ↦ V.apply_of_ne_bot (bot_le.trans_lt hu.1).ne' ω),
    VectorMeasure.integral_finsetSum _
      fun p _ ↦ (integrable_const _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have := hfin (Ioc p.1 p.2)
  rw [VectorMeasure.setIntegral_indicator measurableSet_Ioc measurableSet_Ioc,
    VectorMeasure.setIntegral_const]

/-- **The elementary integral is the Stieltjes integral.** If the vector measure `μ` has finite
variation on `(⊥, t]` and gives mass `X v ω - X u ω` to the intervals `(u, v]` with `u ≤ v ≤ t`,
then `(V ●[B] X) t ω = ∫_{(⊥, t]} B (V u ω) dμ(u)`. The value of `V` at `⊥` does not contribute. -/
theorem integral_apply_eq_setIntegral [CompleteSpace G] (V : SimpleProcess E 𝓕)
    {μ : VectorMeasure ι F} (hμ_fin : μ.variation (Ioc ⊥ t) ≠ ∞)
    (hμ : ∀ ⦃u v⦄, u ≤ v → v ≤ t → μ (Ioc u v) = X v ω - X u ω) :
    (V ●[B] X) t ω = ∫ᵛ u in Ioc ⊥ t, V u ω ∂[B; μ] := by
  simpa using V.integral_sub_eq_setIntegral (B := B) bot_le hμ_fin fun u v _ ↦ hμ (u := u) (v := v)

end Agreement

/-- Against a process with a right-continuous path of bounded variation on `[⊥, t]`, the elementary
integral is the integral for the Stieltjes vector measure of this path. -/
theorem integral_apply_eq_setIntegral_vectorMeasureIcc [MeasurableSpace ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [BorelSpace ι] [DenselyOrdered ι]
    [CompactIccSpace ι] [CompleteSpace F] [CompleteSpace G] (V : SimpleProcess E 𝓕)
    (hX : BoundedVariationOn (X · ω) (Icc ⊥ t)) (hX_rc : IsRightContinuous (X · ω)) :
    (V ●[B] X) t ω = ∫ᵛ u in Ioc ⊥ t, V u ω ∂[B; hX.vectorMeasureIcc bot_le] := by
  have hc (u : ι) : ContinuousWithinAt (X · ω) (Icc u t) u :=
    (isRightContinuous_iff_continuousWithinAt_Ici.1 hX_rc u).mono Icc_subset_Ici_self
  exact V.integral_apply_eq_setIntegral (measure_ne_top _ _) fun u v huv hv ↦
    hX.vectorMeasureIcc_Ioc bot_le (hc u) (hc v) ⟨bot_le, huv.trans hv⟩ ⟨bot_le, hv⟩ huv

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
  have h := V.integral_sub_eq_sum (B := B) (X := A) (ω := ω) (bot_le (a := t))
    (ν := fun S ↦ m.real S) (by simp)
    fun u v _ huv _ ↦ by simp [measureReal_def, hm, hA huv]
  rw [integral_bot, Pi.zero_apply, sub_zero] at h
  rw [h, setIntegral_congr_fun (g := fun u ↦ ∑ p ∈ V.value.support,
      (Ioc p.1 p.2).indicator (fun _ ↦ B (V.value p ω) 1) u) measurableSet_Ioc,
    integral_finsetSum _ fun p _ ↦ (integrable_const _).indicator measurableSet_Ioc]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      inter_comm, ← map_smul, smul_eq_mul, mul_one]
  · intro u hu
    simp only [V.apply_of_ne_bot (bot_le.trans_lt hu.1).ne', map_sum, sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hup : u ∈ Ioc p.1 p.2 <;> simp [hup]

/-- Against a process with a monotone right-continuous path, the elementary integral of a real
simple process is its integral for the Stieltjes measure of this path. -/
theorem integral_mul_apply_eq_setIntegral_stieltjesMeasureOfMono (V : SimpleProcess ℝ 𝓕)
    (hA : Monotone (A · ω)) (hA_rc : IsRightContinuous (A · ω)) (t : ι) :
    (V ● A) t ω = ∫ u in Ioc ⊥ t, V u ω ∂stieltjesMeasureOfMono (A · ω) := by
  simpa using V.integral_apply_eq_setIntegral_stieltjesMeasureOfMono (B := .mul ℝ ℝ) hA hA_rc t

end Monotone

/-! ### Bounds by a measure dominating the increments -/

section Dominated

variable [MeasurableSpace ι] [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι]
  {m : Measure ι}

/-- If a measure `m` dominates the increments of `X` within `[s, t]`, the increment of the
elementary integral satisfies `‖(V ●[B] X) t - (V ●[B] X) s‖ ≤ ‖B‖ ∫_{(s, t]} ‖V‖ dm`. -/
theorem eNorm_integral_sub_le_lintegral (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hst : s ≤ t)
    (hm : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) :
    ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ≤ ‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ∂m := by
  classical
  let K : Finset ι := V.value.support.image Prod.fst ∪ V.value.support.image Prod.snd
  refine of_forall_notMem_Ioo K (P := fun a b ↦
    (∀ ⦃u v⦄, a ≤ u → u ≤ v → v ≤ b → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) →
    ‖(V ●[B] X) b ω - (V ●[B] X) a ω‖ₑ ≤ ‖B‖ₑ * ∫⁻ u in Ioc a b, ‖V u ω‖ₑ ∂m) ?_ ?_ hst hm
  · intro a r b har hrb h₁ h₂ hab
    have h₁ := h₁ fun u v hu huv hv ↦ hab hu huv (hv.trans hrb)
    have h₂ := h₂ fun u v hu huv hv ↦ hab (har.trans hu) huv hv
    rw [← Ioc_union_Ioc_eq_Ioc har hrb, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), mul_add, ← sub_add_sub_cancel']
    exact (eNorm_add_le _ _).trans (add_le_add h₁ h₂)
  · intro a b hab hK hm
    obtain ⟨c, hc, hinc⟩ := V.exists_forall_apply_eq hab (fun p hp ↦
      ⟨hK _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
        hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩) B X ω
    rw [hinc, setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ‖c‖ₑ)
      (fun u hu ↦ by simp [hc u hu]), setLIntegral_const, ← mul_assoc]
    exact (B.le_opENorm₂ c _).trans (by gcongr; exact hm le_rfl hab le_rfl)

/-- If a measure `m` dominates the increments of `X` within `[s, t]`, the variation of the path of
the elementary integral on `[s, t]` is at most `‖B‖ ∫_{(s, t]} ‖V‖ dm`. -/
theorem eVariationOn_integral_le_lintegral (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hm : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) :
    eVariationOn ((V ●[B] X) · ω) (Icc s t) ≤ ‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ∂m := by
  refine iSup_le fun ⟨n, u, hu, hut⟩ ↦ ?_
  have key (k : ℕ) : ∑ i ∈ Finset.range k, edist ((V ●[B] X) (u (i + 1)) ω) ((V ●[B] X) (u i) ω) ≤
      ‖B‖ₑ * ∫⁻ r in Ioc (u 0) (u k), ‖V r ω‖ₑ ∂m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Ioc_union_Ioc_eq_Ioc (hu k.zero_le) (hu k.le_succ),
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), mul_add,
        eDist_eq_eNorm_sub]
      exact add_le_add ih (V.eNorm_integral_sub_le_lintegral B (hu k.le_succ)
        fun a b ha hab hb ↦ hm ((hut k).1.trans ha) hab (hb.trans (hut _).2))
  exact (key n).trans (by gcongr; exacts [(hut 0).1, (hut n).2])

/-- If a measure `m` dominates the increments of `X` within `[s, t]`, the increment of the
elementary integral satisfies
`‖(V ●[B] X) t - (V ●[B] X) s‖² ≤ ‖B‖² m((s, t]) ∫_{(s, t]} ‖V‖² dm`. -/
theorem eNorm_integral_sub_sq_le_lintegral (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hst : s ≤ t)
    (hm : ∀ ⦃u v⦄, s ≤ u → u ≤ v → v ≤ t → ‖X v ω - X u ω‖ₑ ≤ m (Ioc u v)) :
    ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * m (Ioc s t) * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ^ 2 ∂m := by
  calc ‖(V ●[B] X) t ω - (V ●[B] X) s ω‖ₑ ^ 2
      ≤ (‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ ∂m) ^ 2 := by
        gcongr; exact V.eNorm_integral_sub_le_lintegral B hst hm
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

section Variation

variable [MeasurableSpace ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  [BorelSpace ι] [CompactIccSpace ι]

omit [NormedSpace ℝ F] in
/-- The Stieltjes measure of the cumulative variation of a right-continuous path of locally bounded
variation gives mass `|X|_v - |X|_u` to `(u, v]`. -/
private theorem stieltjesMeasureOfMono_variationOnFromTo_Ioc
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hX_rc : IsRightContinuous (X · ω)) (u v : ι) :
    stieltjesMeasureOfMono (variationOnFromTo (X · ω) univ ⊥) (Ioc u v) =
      ENNReal.ofReal (variationOnFromTo (X · ω) univ ⊥ v -
        variationOnFromTo (X · ω) univ ⊥ u) := by
  refine (monotoneOn_univ.1 (variationOnFromTo.monotoneOn hX
    (mem_univ _))).stieltjesMeasureOfMono_Ioc (fun x ↦ ?_) u v
  -- the variation on `[x, y]` tends to `0` when `y` decreases to `x`
  have h := hX.tendsto_eVariationOn_Icc_right (x := x) (l := X x ω)
    (by simpa [ContinuousWithinAt] using hX_rc x) (mem_univ x)
  simp only [univ_inter, edist_self] at h
  have h' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_add
    (variationOnFromTo (X · ω) univ ⊥ x)
  simp only [ENNReal.toReal_zero, add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hX.variationOnFromTo_eq_add_toReal_eVariationOn_Icc (mem_univ _) (subset_univ _)
    (le_of_lt hy)).symm

omit [NormedSpace ℝ F] in
/-- The Stieltjes measure of the cumulative variation of a path dominates its increments. -/
private theorem eNorm_sub_le_stieltjesMeasureOfMono (hX : LocallyBoundedVariationOn (X · ω) univ)
    (hX_rc : IsRightContinuous (X · ω)) {u v : ι} (huv : u ≤ v) :
    ‖X v ω - X u ω‖ₑ ≤ stieltjesMeasureOfMono (variationOnFromTo (X · ω) univ ⊥) (Ioc u v) := by
  rw [stieltjesMeasureOfMono_variationOnFromTo_Ioc hX hX_rc, ← eDist_eq_eNorm_sub, edist_comm]
  exact hX.edist_le_ofReal_variationOnFromTo_sub (mem_univ _) (mem_univ _) (mem_univ _) huv

/-- For a right-continuous path of locally bounded variation with cumulative variation `|X|`, the
variation of the elementary integral on `[s, t]` is at most `‖B‖ ∫_{(s, t]} ‖V‖ d|X|`. -/
theorem eVariationOn_integral_le_lintegral_variationOnFromTo (V : SimpleProcess E 𝓕)
    (B : E →L[ℝ] F →L[ℝ] G) (hX : LocallyBoundedVariationOn (X · ω) univ)
    (hX_rc : IsRightContinuous (X · ω)) (s t : ι) :
    eVariationOn ((V ●[B] X) · ω) (Icc s t) ≤
      ‖B‖ₑ * ∫⁻ u in Ioc s t, ‖V u ω‖ₑ
        ∂stieltjesMeasureOfMono (variationOnFromTo (X · ω) univ ⊥) :=
  V.eVariationOn_integral_le_lintegral B fun _ _ _ huv _ ↦
    eNorm_sub_le_stieltjesMeasureOfMono hX hX_rc huv

/-- For a right-continuous path of locally bounded variation with cumulative variation `|X|`, the
elementary integral satisfies `‖(V ●[B] X) t‖² ≤ ‖B‖² |X|_t ∫_{(⊥, t]} ‖V‖² d|X|`. -/
theorem eNorm_integral_sq_le (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hX_rc : IsRightContinuous (X · ω)) (t : ι) :
    ‖(V ●[B] X) t ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * ENNReal.ofReal (variationOnFromTo (X · ω) univ ⊥ t) *
        ∫⁻ u in Ioc ⊥ t, ‖V u ω‖ₑ ^ 2
          ∂stieltjesMeasureOfMono (variationOnFromTo (X · ω) univ ⊥) := by
  have h := V.eNorm_integral_sub_sq_le_lintegral B (bot_le (a := t)) fun _ _ _ huv _ ↦
    eNorm_sub_le_stieltjesMeasureOfMono hX hX_rc huv
  rwa [stieltjesMeasureOfMono_variationOnFromTo_Ioc hX hX_rc, variationOnFromTo.self, sub_zero,
    integral_bot, Pi.zero_apply, sub_zero] at h

/-- **The pathwise control inequality.** For a right-continuous path of locally bounded variation
with cumulative variation `|X|`, and a time `τ`, possibly infinite,
`sup_{t < τ} ‖(V ●[B] X) t‖² ≤ ‖B‖² (sup_{t < τ} |X|_t) ∫_{(⊥, τ)} ‖V‖² d|X|`. Only the values
of `|X|` strictly before `τ` enter. -/
theorem iSup_eNorm_integral_sq_le (V : SimpleProcess E 𝓕) (B : E →L[ℝ] F →L[ℝ] G)
    (hX : LocallyBoundedVariationOn (X · ω) univ) (hX_rc : IsRightContinuous (X · ω))
    (τ : WithTop ι) :
    ⨆ (t : ι) (_ : (t : WithTop ι) < τ), ‖(V ●[B] X) t ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * (⨆ (t : ι) (_ : (t : WithTop ι) < τ),
        ENNReal.ofReal (variationOnFromTo (X · ω) univ ⊥ t)) *
        ∫⁻ u in {u : ι | ⊥ < u ∧ (u : WithTop ι) < τ}, ‖V u ω‖ₑ ^ 2
          ∂stieltjesMeasureOfMono (variationOnFromTo (X · ω) univ ⊥) := by
  refine iSup₂_le fun t ht ↦ (V.eNorm_integral_sq_le B hX hX_rc t).trans ?_
  gcongr
  · exact le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < τ) ↦
      ENNReal.ofReal (variationOnFromTo (X · ω) univ ⊥ t)) t ht
  · exact fun u hu ↦ ⟨hu.1, (WithTop.coe_le_coe.2 hu.2).trans_lt ht⟩

end Variation

end SimpleProcess

end TauCeti
