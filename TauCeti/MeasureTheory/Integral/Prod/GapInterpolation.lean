/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.GapInterpolation
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.LineDeriv.Measurable
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Integrating a partial derivative over a closed part of a rectangle

Let `F` be a closed subset of a rectangle `R = [x₀, x₁] × [y₀, y₁]` in `ℝ × ℝ`, contained in
`[a, b] × [α, β]` and meeting the two horizontal lines `y = α` and `y = β`. Suppose that the
increments of `φ` from each point of `F` along the horizontal and vertical lines of `R` are
bounded by `N` times the displacement. If `R` is not too wide, `x₁ - x₀ ≤ 2 (y₁ - y₀)`, then the
integral over `F` of the partial derivative `∂φ/∂y` recovers the integral over `[a, b]` of the
difference of the values on the lines `y = β` and `y = α`, up to an error of at most `5 N` times
the area of `R \ F`. Exchanging the coordinates gives the same estimate for `∂φ/∂x`. Nothing is
assumed of the partial derivative off `F`, nor of its regularity on `F`.

These are the estimates for balanced rectangles in the proof of the Looman–Menchoff theorem. If
`R` is balanced in both directions and a complex-valued `φ` satisfies the Cauchy–Riemann equation
`∂φ/∂y = i ∂φ/∂x` on `F`, the two area integrals cancel in the boundary integral of `φ dz` along
the smallest rectangle containing `F`, which is therefore at most `10 N` times the area of `R \ F`.

## Main results

* `ContinuousOn.norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_snd`: the estimate
  for `∂φ/∂y`, along vertical slices.
* `ContinuousOn.norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_fst`: the estimate
  for `∂φ/∂x`, along horizontal slices.

## Implementation notes

Each nonempty vertical slice of `F` is handled by the one-dimensional estimate
`LipschitzOnWith.norm_sub_sub_setIntegral_le_of_isClosed`, which fills the gaps of the slice by
chords. On an empty slice the increment along the line is bounded through a path of four
horizontal or vertical segments, each ending at a point of `F` on the line `y = α` or `y = β`.
Fubini's theorem then adds up the slices. The partial derivative is integrable on `F`, since it
is bounded by `N` there and, at almost every point of `F`, is a line derivative of `φ` in the
interior of `R` (`MeasureTheory.AEStronglyMeasurable.of_ae_hasLineDerivAt_of_mem_nhds`).

## References

* J. D. Gray and S. A. Morris, *When Is a Function That Satisfies the Cauchy–Riemann Equations
  Analytic?*, Amer. Math. Monthly 85 (1978), Appendix, Lemma 1, pp. 252–254.
-/

public section

open Set MeasureTheory Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ φ' : ℝ × ℝ → E} {F : Set (ℝ × ℝ)} {x₀ x₁ y₀ y₁ a b α β : ℝ} {N : ℝ≥0}

namespace TauCeti

/-- Almost every point of a measurable subset of a closed rectangle lies in the open rectangle. -/
private theorem ae_restrict_mem_Ioo_prod_Ioo (hFm : MeasurableSet F)
    (hF : F ⊆ Icc x₀ x₁ ×ˢ Icc y₀ y₁) : ∀ᵐ p ∂volume.restrict F, p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ := by
  have h : Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ =ᵐ[volume] Icc x₀ x₁ ×ˢ Icc y₀ y₁ :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  filter_upwards [ae_restrict_of_ae h.mem_iff, ae_restrict_mem hFm] with p hp hpF
  exact hp.mpr (hF hpF)

/-- A partial derivative in the second coordinate of a function continuous on a rectangle is
integrable on a measurable part `F` of the rectangle, if the increments of the function along
vertical lines from the points of `F` are at most `N` times the displacement. -/
private theorem integrableOn_of_hasDerivWithinAt_snd
    (hφ : ContinuousOn φ (Icc x₀ x₁ ×ˢ Icc y₀ y₁)) (hFm : MeasurableSet F)
    (hFR : F ⊆ Icc x₀ x₁ ×ˢ Icc y₀ y₁)
    (hd : ∀ p ∈ F, HasDerivWithinAt (fun y ↦ φ (p.1, y)) (φ' p) (Icc y₀ y₁) p.2)
    (hN : ∀ p ∈ F, ∀ η ∈ Icc y₀ y₁, ‖φ (p.1, η) - φ p‖ ≤ N * |η - p.2|) :
    IntegrableOn φ' F := by
  -- Almost every point of `F` is interior to the rectangle, where `φ'` is a two-sided derivative.
  have hae : ∀ᵐ p ∂volume.restrict F, p ∈ F ∧ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ :=
    (ae_restrict_mem hFm).and (ae_restrict_mem_Ioo_prod_Ioo hFm hFR)
  have hderiv (p : ℝ × ℝ) (hp : p ∈ F ∧ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁) :
      HasDerivAt (fun y ↦ φ (p.1, y)) (φ' p) p.2 :=
    (hd p hp.1).hasDerivAt (Icc_mem_nhds hp.2.2.1 hp.2.2.2)
  have : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (measure_mono hFR))
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- `φ'` is a measurable line derivative, bounded by `N`.
  refine Integrable.of_bound ?_ N (hae.mono fun p hp ↦ (hderiv p hp).le_of_lip' N.coe_nonneg ?_)
  · refine (hφ.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))
      |>.of_ae_hasLineDerivAt_of_mem_nhds (𝕜 := ℝ) (v := ((0 : ℝ), (1 : ℝ)))
      (hae.mono fun p hp ↦ mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp.2)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) (hae.mono fun p hp ↦ ?_)
    have hline : (fun t : ℝ ↦ φ (p + t • ((0 : ℝ), (1 : ℝ)))) = fun t ↦ φ (p.1, p.2 + t) := by
      ext t
      congr 1
      ext <;> simp
    rw [HasLineDerivAt, hline]
    exact HasDerivAt.comp_const_add p.2 0 (by simpa using hderiv p hp)
  · filter_upwards [Icc_mem_nhds hp.2.2.1 hp.2.2.2] with η hη
    simpa [Real.norm_eq_abs] using hN p hp.1 η hη

omit [NormedSpace ℝ E] in
/-- On a vertical line of the rectangle, the increment between the heights `α ≤ β` is at most
`5 N (y₁ - y₀)` when `F` has points at both heights, going around through those two points. -/
private theorem norm_sub_le_of_mem_of_mem {xα xβ x : ℝ} (hxα : (xα, α) ∈ F) (hxβ : (xβ, β) ∈ F)
    (hxα' : xα ∈ Icc x₀ x₁) (hxβ' : xβ ∈ Icc x₀ x₁) (hαβ : α ≤ β) (hα₀ : y₀ ≤ α) (hβ₁ : β ≤ y₁)
    (hN : ∀ p ∈ F, (∀ ξ ∈ Icc x₀ x₁, ‖φ (ξ, p.2) - φ p‖ ≤ N * |ξ - p.1|) ∧
      ∀ η ∈ Icc y₀ y₁, ‖φ (p.1, η) - φ p‖ ≤ N * |η - p.2|)
    (hratio : x₁ - x₀ ≤ 2 * (y₁ - y₀)) (hx : x ∈ Icc x₀ x₁) :
    ‖φ (x, β) - φ (x, α)‖ ≤ 5 * N * (y₁ - y₀) := by
  have h₁ := (hN _ hxβ).1 x hx
  have h₂ := (hN _ hxβ).1 xα hxα'
  have h₃ := (hN _ hxα).2 β ⟨hα₀.trans hαβ, hβ₁⟩
  have h₄ := (hN _ hxα).1 x hx
  dsimp only at h₁ h₂ h₃ h₄
  have hsplit : φ (x, β) - φ (x, α) = (φ (x, β) - φ (xβ, β)) - (φ (xα, β) - φ (xβ, β)) +
      (φ (xα, β) - φ (xα, α)) - (φ (x, α) - φ (xα, α)) := by abel
  -- Three points of `[x₀, x₁]` are joined by a closed path of length at most `2 (x₁ - x₀)`.
  have hpath : |x - xβ| + |xα - xβ| + |x - xα| ≤ 2 * (x₁ - x₀) := by
    rcases abs_cases (x - xβ) with h | h <;> rcases abs_cases (xα - xβ) with h' | h' <;>
      rcases abs_cases (x - xα) with h'' | h'' <;> linarith [hx.1, hx.2, hxα'.1, hxα'.2,
        hxβ'.1, hxβ'.2]
  have htri : ‖φ (x, β) - φ (x, α)‖ ≤ ‖φ (x, β) - φ (xβ, β)‖ + ‖φ (xα, β) - φ (xβ, β)‖ +
      ‖φ (xα, β) - φ (xα, α)‖ + ‖φ (x, α) - φ (xα, α)‖ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _)
  rw [abs_of_nonneg (sub_nonneg.mpr hαβ)] at h₃
  have key : (N : ℝ) * (|x - xβ| + |xα - xβ| + |x - xα| + (β - α)) ≤ N * (5 * (y₁ - y₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) N.coe_nonneg
  linarith

/-- The estimate on a single vertical line `x = const` of the rectangle. -/
private theorem norm_sub_sub_setIntegral_slice_le [CompleteSpace E] (hF : IsClosed F)
    (hFJ : F ⊆ Icc a b ×ˢ Icc α β) (ha : x₀ ≤ a) (hb : b ≤ x₁) (hα₀ : y₀ ≤ α) (hβ₁ : β ≤ y₁)
    (hα : ∃ x, (x, α) ∈ F) (hβ : ∃ x, (x, β) ∈ F)
    (hd : ∀ p ∈ F, HasDerivWithinAt (fun y ↦ φ (p.1, y)) (φ' p) (Icc y₀ y₁) p.2)
    (hN : ∀ p ∈ F, (∀ ξ ∈ Icc x₀ x₁, ‖φ (ξ, p.2) - φ p‖ ≤ N * |ξ - p.1|) ∧
      ∀ η ∈ Icc y₀ y₁, ‖φ (p.1, η) - φ p‖ ≤ N * |η - p.2|)
    (hratio : x₁ - x₀ ≤ 2 * (y₁ - y₀)) {x : ℝ} (hx : x ∈ Icc x₀ x₁) :
    ‖φ (x, β) - φ (x, α) - ∫ y in Prod.mk x ⁻¹' F, φ' (x, y)‖ ≤
      5 * N * volume.real (Icc y₀ y₁ \ Prod.mk x ⁻¹' F) := by
  obtain ⟨xα, hxα⟩ := hα
  obtain ⟨xβ, hxβ⟩ := hβ
  have hαβ : α ≤ β := (hFJ hxα).2.2
  have hxα' : xα ∈ Icc x₀ x₁ := ⟨ha.trans (hFJ hxα).1.1, (hFJ hxα).1.2.trans hb⟩
  have hxβ' : xβ ∈ Icc x₀ x₁ := ⟨ha.trans (hFJ hxβ).1.1, (hFJ hxβ).1.2.trans hb⟩
  set P := Prod.mk x ⁻¹' F
  rcases P.eq_empty_or_nonempty with hP | hP
  · -- An empty slice: go around through the points of `F` at the heights `β` and `α`.
    rw [hP, Measure.restrict_empty, integral_zero_measure, sub_zero, sdiff_empty,
      Real.volume_real_Icc_of_le (hα₀.trans (hαβ.trans hβ₁))]
    exact norm_sub_le_of_mem_of_mem hxα hxβ hxα' hxβ' hαβ hα₀ hβ₁ hN hratio hx
  -- A nonempty slice: fill its gaps by chords.
  have hPJ : P ⊆ Icc α β := fun y hy ↦ (hFJ hy).2
  have hlip : LipschitzOnWith N (fun y ↦ φ (x, y)) (insert α (insert β P)) := by
    refine Set.Nonempty.lipschitzOnWith_insert_endpoints (by simpa [inter_eq_left.mpr hPJ])
      fun y hy η hη ↦ ?_
    have hηI : η ∈ Icc y₀ y₁ := by
      rcases hη with rfl | rfl | hη
      exacts [⟨le_rfl.trans hα₀, hαβ.trans hβ₁⟩, ⟨hα₀.trans hαβ, hβ₁⟩,
        ⟨hα₀.trans (hPJ hη).1, (hPJ hη).2.trans hβ₁⟩]
    rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_sub_comm]
    exact (hN _ hy).2 η hηI
  have hPI : P ⊆ Icc y₀ y₁ := fun y hy ↦ ⟨hα₀.trans (hPJ hy).1, (hPJ hy).2.trans hβ₁⟩
  refine (hlip.norm_sub_sub_setIntegral_le_of_isClosed (hF.preimage (by fun_prop)) hPJ hαβ
    fun y _ hy ↦ (hd _ hy).mono hPI).trans ?_
  have hmono : volume.real (Icc α β \ P) ≤ volume.real (Icc y₀ y₁ \ P) :=
    measureReal_mono (sdiff_subset_sdiff_left (Icc_subset_Icc hα₀ hβ₁))
      ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top).ne
  calc (N : ℝ) * volume.real (Icc α β \ P) ≤ 1 * N * volume.real (Icc y₀ y₁ \ P) := by
        rw [one_mul]; gcongr
    _ ≤ 5 * N * volume.real (Icc y₀ y₁ \ P) := by gcongr; norm_num

end TauCeti

namespace ContinuousOn

open TauCeti

/-- **Integrating `∂φ/∂y` over a closed part of a rectangle.** Let `F` be a closed subset of
`[a, b] × [α, β]`, which lies in the rectangle `R = [x₀, x₁] × [y₀, y₁]`, and let `F` meet both
lines `y = α` and `y = β`. Suppose `φ` is continuous on `R`, has the partial derivative `φ'` in the
second coordinate (relative to `[y₀, y₁]`) at every point of `F`, and that its increments from each
point of `F` along the horizontal and the vertical line through it in `R` are at most `N` times
the displacement. If `x₁ - x₀ ≤ 2 (y₁ - y₀)`, then the integral of `φ'` over `F` differs from
`∫ x in a..b, φ (x, β) - φ (x, α)` by at most `5 N` times the area of `R \ F`. -/
theorem norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_snd
    (hφ : ContinuousOn φ (Icc x₀ x₁ ×ˢ Icc y₀ y₁)) (hF : IsClosed F)
    (hFJ : F ⊆ Icc a b ×ˢ Icc α β) (ha : x₀ ≤ a) (hb : b ≤ x₁) (hα₀ : y₀ ≤ α) (hβ₁ : β ≤ y₁)
    (hα : ∃ x, (x, α) ∈ F) (hβ : ∃ x, (x, β) ∈ F)
    (hd : ∀ p ∈ F, HasDerivWithinAt (fun y ↦ φ (p.1, y)) (φ' p) (Icc y₀ y₁) p.2)
    (hN : ∀ p ∈ F, (∀ ξ ∈ Icc x₀ x₁, ‖φ (ξ, p.2) - φ p‖ ≤ N * |ξ - p.1|) ∧
      ∀ η ∈ Icc y₀ y₁, ‖φ (p.1, η) - φ p‖ ≤ N * |η - p.2|)
    (hratio : x₁ - x₀ ≤ 2 * (y₁ - y₀)) :
    ‖(∫ x in a..b, (φ (x, β) - φ (x, α))) - ∫ p in F, φ' p‖ ≤
      5 * N * volume.real (Icc x₀ x₁ ×ˢ Icc y₀ y₁ \ F) := by
  -- Over an incomplete space every integral vanishes.
  by_cases hE : CompleteSpace E
  swap
  · simp only [intervalIntegral, integral_of_not_completeSpace hE, sub_self, norm_zero]
    positivity
  set R := Icc x₀ x₁ ×ˢ Icc y₀ y₁
  have hab : a ≤ b := (hFJ hα.choose_spec).1.1.trans (hFJ hα.choose_spec).1.2
  have hFR : F ⊆ R := fun p hp ↦ ⟨⟨ha.trans (hFJ hp).1.1, (hFJ hp).1.2.trans hb⟩,
    ⟨hα₀.trans (hFJ hp).2.1, (hFJ hp).2.2.trans hβ₁⟩⟩
  have hint : IntegrableOn φ' F (volume.prod volume) :=
    integrableOn_of_hasDerivWithinAt_snd hφ hF.measurableSet hFR hd fun p hp ↦ (hN p hp).2
  -- Fubini: integrate `φ'` over `F` slice by slice; the slices are empty off `[a, b]`.
  set G : ℝ → E := fun x ↦ ∫ y in Prod.mk x ⁻¹' F, φ' (x, y)
  have hFub : ∫ p in F, φ' p = ∫ x in a..b, G x := by
    rw [Measure.volume_eq_prod, setIntegral_eq_integral_setIntegral_prodMk_left _ hF.measurableSet
      hint, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    have : Prod.mk x ⁻¹' F = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hx (hFJ hy).1
    simp [G, this]
  have hcont : IntervalIntegrable (fun x ↦ φ (x, β) - φ (x, α)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hmaps (y : ℝ) (hy : y ∈ Icc y₀ y₁) : MapsTo (fun x ↦ (x, y)) (Icc a b) R :=
      fun x hx ↦ ⟨⟨ha.trans hx.1, hx.2.trans hb⟩, hy⟩
    exact (hφ.comp (by fun_prop) (hmaps β ⟨hα₀.trans (hFJ hβ.choose_spec).2.1, hβ₁⟩)).sub
      (hφ.comp (by fun_prop) (hmaps α ⟨hα₀, (hFJ hα.choose_spec).2.2.trans hβ₁⟩))
  -- The bound: the lengths of the slices of `R \ F`, which integrate to its area.
  have hRF : MeasurableSet (R \ F) :=
    (measurableSet_Icc.prod measurableSet_Icc).diff hF.measurableSet
  have hRFfin : volume.prod volume (R \ F) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  set m : ℝ → ℝ := fun x ↦ volume.real (Prod.mk x ⁻¹' (R \ F))
  have hmint : Integrable m := Measure.integrable_measure_prodMk_left hRF hRFfin
  calc ‖(∫ x in a..b, (φ (x, β) - φ (x, α))) - ∫ p in F, φ' p‖
      = ‖∫ x in a..b, (φ (x, β) - φ (x, α) - G x)‖ := by
        rw [hFub, intervalIntegral.integral_sub hcont
          (hint.integrable_setIntegral_prodMk_left hF.measurableSet).intervalIntegrable]
    _ ≤ ∫ x in a..b, 5 * N * m x := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun x hx ↦ ?_)
          (hmint.const_mul _).intervalIntegrable
        have hx : x ∈ Icc x₀ x₁ := ⟨ha.trans hx.1.le, hx.2.trans hb⟩
        simp only [G, m]
        rw [preimage_sdiff, mk_preimage_prod_right hx]
        exact norm_sub_sub_setIntegral_slice_le hF hFJ ha hb hα₀ hβ₁ hα hβ hd hN hratio hx
    _ ≤ ∫ x, 5 * N * m x := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral (hmint.const_mul _)
          (ae_of_all _ fun x ↦ mul_nonneg (by positivity) measureReal_nonneg)
    _ = 5 * N * volume.real (R \ F) := by
        rw [integral_const_mul, integral_measureReal_prodMk_left hRF hRFfin, Measure.volume_eq_prod]

/-- **Integrating `∂φ/∂x` over a closed part of a rectangle.** Let `F` be a closed subset of
`[a, b] × [α, β]`, which lies in the rectangle `R = [x₀, x₁] × [y₀, y₁]`, and let `F` meet both
lines `x = a` and `x = b`. Suppose `φ` is continuous on `R`, has the partial derivative `φ'` in the
first coordinate (relative to `[x₀, x₁]`) at every point of `F`, and that its increments from each
point of `F` along the horizontal and the vertical line through it in `R` are at most `N` times
the displacement. If `y₁ - y₀ ≤ 2 (x₁ - x₀)`, then the integral of `φ'` over `F` differs from
`∫ y in α..β, φ (b, y) - φ (a, y)` by at most `5 N` times the area of `R \ F`. -/
theorem norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_fst
    (hφ : ContinuousOn φ (Icc x₀ x₁ ×ˢ Icc y₀ y₁)) (hF : IsClosed F)
    (hFJ : F ⊆ Icc a b ×ˢ Icc α β) (ha : x₀ ≤ a) (hb : b ≤ x₁) (hα₀ : y₀ ≤ α) (hβ₁ : β ≤ y₁)
    (ha' : ∃ y, (a, y) ∈ F) (hb' : ∃ y, (b, y) ∈ F)
    (hd : ∀ p ∈ F, HasDerivWithinAt (fun x ↦ φ (x, p.2)) (φ' p) (Icc x₀ x₁) p.1)
    (hN : ∀ p ∈ F, (∀ ξ ∈ Icc x₀ x₁, ‖φ (ξ, p.2) - φ p‖ ≤ N * |ξ - p.1|) ∧
      ∀ η ∈ Icc y₀ y₁, ‖φ (p.1, η) - φ p‖ ≤ N * |η - p.2|)
    (hratio : y₁ - y₀ ≤ 2 * (x₁ - x₀)) :
    ‖(∫ y in α..β, (φ (b, y) - φ (a, y))) - ∫ p in F, φ' p‖ ≤
      5 * N * volume.real (Icc x₀ x₁ ×ˢ Icc y₀ y₁ \ F) := by
  -- Exchange the coordinates, which preserves area.
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
  have h := norm_intervalIntegral_sub_sub_setIntegral_le_of_hasDerivWithinAt_snd
    (φ := fun p ↦ φ p.swap) (φ' := fun p ↦ φ' p.swap) (F := Prod.swap ⁻¹' F)
    (hφ.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩) (hF.preimage continuous_swap)
    (fun p hp ↦ ⟨(hFJ hp).2, (hFJ hp).1⟩) hα₀ hβ₁ ha hb
    (by simpa using ha') (by simpa using hb') (fun p hp ↦ hd _ hp)
    (fun p hp ↦ ⟨(hN _ hp).2, (hN _ hp).1⟩) hratio
  rwa [hsw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding,
    ← preimage_swap_prod, ← preimage_sdiff, measureReal_def, hsw.measure_preimage
      ((measurableSet_Icc.prod measurableSet_Icc).diff hF.measurableSet).nullMeasurableSet,
    ← measureReal_def] at h

end ContinuousOn
