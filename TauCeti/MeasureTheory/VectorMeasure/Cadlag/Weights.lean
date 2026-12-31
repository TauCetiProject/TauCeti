/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Data.Finset.GridNext
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Sums of point masses with càdlàg weights

Let `p k i ∈ [a, t)` be points carrying masses `m k i`, for `i` in a finite set `I k`, and suppose
that for every `s ∈ (a, t]` the total mass of the points before `s` converges to `μ (a, s]`, where
`μ` is a vector measure of finite variation on `(a, t]`. If the sums `∑ i ∈ I k, ‖m k i‖` stay
bounded, then for every càdlàg weight `w` the weighted sums converge to the integral of the *left
values* of `w`:

  `∑ i ∈ I k, B (w (p k i)) (m k i) → ∫ᵛ s in (a, t], w(s-) ∂[B; μ]`.

The left values appear because the cumulative mass `μ (a, s]`, which includes the atom of `μ` at
`s`, is the limit of the total masses of the points *strictly before* `s`. The points which carry
the atom at `s` in the limit are therefore before `s`, where the weight is close to `w(s-)`. This is
what happens for the second-order sums `∑ i, w (u i) * (f (u (i + 1)) - f (u i)) ^ 2` of a path `f`
along finer and finer grids: the mass `(f (u (i + 1)) - f (u i)) ^ 2` of a cell sits at its left
endpoint, and it converges to the square of the jump of `f` at `s` if the cell contains `s`.

The masses `m k i` are not assumed to be values of `μ`. The convergence of the masses is only
required after pairing with each value of the weight.

## Main results

* `IsCadlag.tendsto_sum_apply_setIntegral`: convergence of the weighted sums, for masses in a normed
  space.
* `IsCadlag.tendsto_sum_smul_setIntegral`: the case of nonnegative real masses and a positive
  measure, where the masses are automatically bounded.

## Conventions

The left value `w(s-)` is the limit of `w` along `atTop` on `Set.Iio s`, as in
`TauCeti.Topology.Order.Cadlag.PartitionSum`: it is the left limit when `s` is a limit of earlier
times and the value at the predecessor of `s` when there is one. The statements take a function `w'`
with `w' s = w(s-)` for `s ∈ (a, t]`.

## References

* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de Probabilités XV, Lecture Notes in
  Mathematics 850, Springer, 1981, pp. 143–150.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace IsCadlag

/-- Replacing in a weighted sum of point masses each weight `w (p i)` by the value of `w` at the
left endpoint of the cell of a grid which contains `p i` changes the sum by at most
`‖B‖ * ε * ∑ i, ‖m i‖`, if `w` varies by at most `ε` on each cell. -/
private theorem norm_sum_sub_sum_grid_le {X E F G ι : Type*} [LinearOrder X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a t : X} {w : X → E} {B : E →L[ℝ] F →L[ℝ] G}
    {I : Finset ι} {p : ι → X} {m : ι → F}
    (hp : ∀ i ∈ I, p i ∈ Ico a t) {ε : ℝ} {P : Finset X} (haP : a ∈ P) (htP : t ∈ P)
    (hP : ∀ s ∈ P, s ∈ Ico a t → ∀ x ∈ Ico s (P.gridNext s), dist (w x) (w s) ≤ ε) :
    ‖∑ i ∈ I, B (w (p i)) (m i) - ∑ s ∈ {s ∈ P | s ∈ Ico a t},
      (∑ i ∈ I with p i < P.gridNext s, B (w s) (m i) - ∑ i ∈ I with p i < s, B (w s) (m i))‖ ≤
      ‖B‖ * ε * ∑ i ∈ I, ‖m i‖ := by
  classical
  have : Nonempty X := ⟨a⟩
  choose! c hcP hc hpc using fun i hi ↦ Finset.exists_mem_Ico_gridNext haP htP (hp i hi)
  have hcell (s : X) (hs : s ∈ {s ∈ P | s ∈ Ico a t}) :
      ∑ i ∈ I with p i < P.gridNext s, B (w s) (m i) - ∑ i ∈ I with p i < s, B (w s) (m i) =
        ∑ i ∈ I with c i = s, B (w (c i)) (m i) := by
    have hsP := (Finset.mem_filter.1 hs).1
    have hsub : {i ∈ I | p i < s} ⊆ {i ∈ I | p i < P.gridNext s} :=
      Finset.monotone_filter_right _ fun i _ h ↦ h.trans_le (P.le_gridNext s)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨fun ⟨⟨hi, h₁⟩, h₂⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, h⟩ ↦ ?_⟩
    · have h₃ : s ≤ p i := not_lt.1 fun h ↦ h₂ ⟨hi, h⟩
      refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ ?_)
      · exact ((Finset.gridNext_le (hcP i hi) h).trans (hpc i hi).1).not_gt h₁
      · exact ((Finset.gridNext_le hsP h).trans h₃).not_gt (hpc i hi).2
    · subst h
      exact ⟨⟨hi, (hpc i hi).2⟩, fun h ↦ (hpc i hi).1.not_gt h.2⟩
  rw [Finset.sum_congr rfl hcell, Finset.sum_fiberwise_of_maps_to
    fun i hi ↦ Finset.mem_filter.2 ⟨hcP i hi, hc i hi⟩, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  rw [← sub_apply, ← map_sub]
  refine (B.le_opNorm₂ _ _).trans ?_
  gcongr
  rw [← dist_eq_norm]
  exact hP _ (hcP i hi) (hc i hi) _ (hpc i hi)

variable {X E F G : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X]
  [OrderTopology X] {a t : X}

variable [MeasurableSpace X] [OpensMeasurableSpace X]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

section VectorMeasure

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {w w' : X → E} {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G}

/-- **Sums of point masses with càdlàg weights.** Let `w` be càdlàg with left values `w'`, let `μ`
be a vector measure of finite variation on `(a, t]`, and let `p k i ∈ [a, t)`, `i ∈ I k`, be points
with masses `m k i` such that `∑ i ∈ I k, ‖m k i‖` stays bounded. If for every `s ∈ (a, t]` the
total mass of the points before `s` converges to `μ (a, s]`, after pairing with each value of `w`,
then `∑ i ∈ I k, B (w (p k i)) (m k i)` converges to the integral of `w'` on `(a, t]`. -/
theorem tendsto_sum_apply_setIntegral [CompleteSpace G] (hw : IsCadlag w)
    (hw' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ w x) atTop (𝓝 (w' s)))
    (hμ : μ.variation (Ioc a t) ≠ ⊤) {κ ι : Type*} {l : Filter κ} {I : κ → Finset ι}
    {p : κ → ι → X} {m : κ → ι → F} (hp : ∀ᶠ k in l, ∀ i ∈ I k, p k i ∈ Ico a t)
    (hm : ∀ s ∈ Ioc a t, ∀ r ∈ Ico a t,
      Tendsto (fun k ↦ ∑ i ∈ I k with p k i < s, B (w r) (m k i)) l (𝓝 (B (w r) (μ (Ioc a s)))))
    {C : ℝ} (hC : ∀ᶠ k in l, ∑ i ∈ I k, ‖m k i‖ ≤ C) :
    Tendsto (fun k ↦ ∑ i ∈ I k, B (w (p k i)) (m k i)) l (𝓝 (∫ᵛ s in Ioc a t, w' s ∂[B; μ])) := by
  classical
  have hint : μ.IntegrableOn w' (Ioc a t) := by
    rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
      VectorMeasure.variation_restrict measurableSet_Ioc]
    exact hw.integrableOn_Ioc_of_tendsto_coe_Iio hw' hμ
  -- The total mass before a point of `[a, t]` converges, also at the point `a`.
  have hm' (s : X) (hs : s ∈ Icc a t) (r : X) (hr : r ∈ Ico a t) :
      Tendsto (fun k ↦ ∑ i ∈ I k with p k i < s, B (w r) (m k i)) l
        (𝓝 (B (w r) (μ (Ioc a s)))) := by
    rcases hs.1.eq_or_lt with rfl | has
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp] with k hk
      rw [Finset.filter_false_of_mem fun i hi ↦ (hk i hi).1.not_gt]
      simp
    · exact hm s ⟨has, hs.2⟩ r hr
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  set M := ‖B‖ * |C| + ‖B‖ * μ.variation.real (Ioc a t) with hM
  obtain ⟨ε, hε, hεM⟩ := exists_pos_mul_lt (half_pos hη) M
  obtain ⟨P, haP, htP, hP⟩ := hw.exists_finset_forall_gridNext_dist_le hw' hε
  have hlim : Tendsto (fun k ↦ ∑ s ∈ {s ∈ P | s ∈ Ico a t},
      (∑ i ∈ I k with p k i < P.gridNext s, B (w s) (m k i) -
        ∑ i ∈ I k with p k i < s, B (w s) (m k i))) l
      (𝓝 (∑ s ∈ {s ∈ P | s ∈ Ico a t}, B (w s) (μ (Ioc s (P.gridNext s))))) := by
    refine tendsto_finsetSum _ fun s hs ↦ ?_
    obtain ⟨-, hs⟩ := Finset.mem_filter.1 hs
    have hle := P.le_gridNext s
    rw [show μ (Ioc s (P.gridNext s)) = μ (Ioc a (P.gridNext s)) - μ (Ioc a s) by
      rw [← Ioc_union_Ioc_eq_Ioc hs.1 hle, VectorMeasure.of_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc measurableSet_Ioc, add_sub_cancel_left], map_sub]
    exact (hm' _ ⟨hs.1.trans hle, Finset.gridNext_le htP hs.2⟩ s hs).sub
      (hm' s ⟨hs.1, hs.2.le⟩ s hs)
  filter_upwards [hp, hC, Metric.tendsto_nhds.1 hlim (η / 2) (half_pos hη)] with k hk hCk hlimk
  have h₁ := norm_sum_sub_sum_grid_le (B := B) (m := m k) hk haP htP fun s hs hst ↦ (hP s hs hst).1
  have h₂ := VectorMeasure.norm_sum_gridNext_sub_setIntegral_Ioc_le (B := B) hμ hint haP htP
    fun s hs hst x hx ↦ (dist_eq_norm' (w' x) (w s)).symm.trans_le ((hP s hs hst).2 x hx)
  have h₃ : ‖B‖ * ε * ∑ i ∈ I k, ‖m k i‖ ≤ ‖B‖ * ε * |C| := by
    gcongr
    exact hCk.trans (le_abs_self C)
  rw [← dist_eq_norm] at h₁ h₂
  have hεM' : ‖B‖ * ε * |C| + ε * ‖B‖ * μ.variation.real (Ioc a t) < η / 2 :=
    hεM.trans_eq' (by rw [hM]; ring)
  linarith [dist_triangle4 (∑ i ∈ I k, B (w (p k i)) (m k i))
    (∑ s ∈ {s ∈ P | s ∈ Ico a t}, (∑ i ∈ I k with p k i < P.gridNext s, B (w s) (m k i) -
      ∑ i ∈ I k with p k i < s, B (w s) (m k i)))
    (∑ s ∈ {s ∈ P | s ∈ Ico a t}, B (w s) (μ (Ioc s (P.gridNext s))))
    (∫ᵛ s in Ioc a t, w' s ∂[B; μ]), hεM']

end VectorMeasure

/-- **Sums of nonnegative point masses with càdlàg weights.** Let `w` be càdlàg with left values
`w'`, let `ν` be a measure which is finite on `(a, t]`, and let `p k i ∈ [a, t)`, `i ∈ I k`, be
points with masses `m k i ≥ 0`. If for every `s ∈ (a, t]` the total mass of the points before `s`
converges to `ν (a, s]`, then `∑ i ∈ I k, m k i • w (p k i)` converges to the integral of `w'` on
`(a, t]`. -/
theorem tendsto_sum_smul_setIntegral [CompleteSpace E] {w w' : X → E} (hw : IsCadlag w)
    (hw' : ∀ s ∈ Ioc a t, Tendsto (fun x : Iio s ↦ w x) atTop (𝓝 (w' s))) {ν : Measure X}
    (hν : ν (Ioc a t) ≠ ⊤) {κ ι : Type*} {l : Filter κ} {I : κ → Finset ι} {p : κ → ι → X}
    {m : κ → ι → ℝ} (hp : ∀ᶠ k in l, ∀ i ∈ I k, p k i ∈ Ico a t)
    (hm0 : ∀ᶠ k in l, ∀ i ∈ I k, 0 ≤ m k i)
    (hm : ∀ s ∈ Ioc a t,
      Tendsto (fun k ↦ ∑ i ∈ I k with p k i < s, m k i) l (𝓝 (ν.real (Ioc a s)))) :
    Tendsto (fun k ↦ ∑ i ∈ I k, m k i • w (p k i)) l (𝓝 (∫ s in Ioc a t, w' s ∂ν)) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ k in l, ∑ i ∈ I k, ‖m k i‖ ≤ C := by
    rcases le_or_gt t a with hat | hat
    · refine ⟨0, hp.mono fun k hk ↦ (Finset.sum_eq_zero fun i hi ↦ ?_).le⟩
      exact absurd (hk i hi) (by simp [hat])
    · refine ⟨ν.real (Ioc a t) + 1, ?_⟩
      filter_upwards [hp, hm0, (hm t (right_mem_Ioc.2 hat)).eventually_le_const (lt_add_one _)]
        with k hk hk0 hkt
      rw [Finset.filter_true_of_mem fun i hi ↦ (hk i hi).2] at hkt
      exact (Finset.sum_congr rfl fun i hi ↦ Real.norm_of_nonneg (hk0 i hi)).trans_le hkt
  have : IsFiniteMeasure (ν.restrict (Ioc a t)) := ⟨by simpa using hν.lt_top⟩
  have h := hw.tendsto_sum_apply_setIntegral (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (μ := (ν.restrict (Ioc a t)).toSignedMeasure) hw' (by simpa using hν) hp (m := m)
    (fun s hs r _ ↦ ?_) hC
  · rw [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_self] at h
    simpa using h
  · rw [Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
      measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc_right hs.2)]
    simpa [← Finset.sum_smul] using (hm s hs).smul_const (w r)

end IsCadlag
