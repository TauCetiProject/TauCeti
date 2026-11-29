/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Uniform limits of holomorphic maps on a complex normed space

Mathlib's `TendstoLocallyUniformlyOn.differentiableOn` shows that a locally uniform limit of
holomorphic functions on an open subset of `ℂ` is holomorphic; its proof uses the Cauchy integral
formula on circles. This file proves the corresponding statement for uniform limits on an open
subset of an arbitrary complex normed space `V`, with values in a complex Banach space `E`
(`TendstoUniformlyOn.differentiableOn`). It is the input needed to see that bounded holomorphic
functions form a closed subspace of the bounded continuous functions. On a locally compact, that is
finite-dimensional, domain such as `ℂⁿ`, locally uniform convergence is uniform on compact
neighbourhoods, so locally uniform limits of holomorphic maps are holomorphic as well
(`TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`); this identifies the limits
produced by Montel's theorem in several variables.

## Main results

* `TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`: if `‖f‖ ≤ M` on `ball c r`, then
  `‖fderiv ℂ f c‖ ≤ 2 * M / r`.
* `TendstoUniformlyOn.differentiableOn`: a uniform limit of holomorphic maps on an open set is
  holomorphic.
* `TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`: on a locally compact
  complex normed space, a locally uniform limit of holomorphic maps on an open set is holomorphic.
* `TauCeti.tsum_eqOn_sum_add_tail_and_differentiableOn`: splitting a uniformly bounded series
  with holomorphic tail terms into a finite prefix plus a holomorphic tail on an open set.
* `TauCeti.differentiableOn_tsum_of_eventually`: holomorphy on an open set of a series of
  holomorphic maps with eventual (`Filter.cofinite`) uniform summable bounds.
* `IsOpen.exists_differentiableOn_eqOn_add_tsum`: the telescoping step in exhaustion proofs of
  the `\bar∂`-lemma. Local solutions `h k` whose consecutive differences are holomorphic on an open
  set `U`, corrected by holomorphic approximations `P k` of these differences, converge to a
  function that is `h m` plus a holomorphic function on `U`.
* `TauCeti.exists_differentiableOn_eqOn_add_tsum`: the same step on growing balls, with entire
  corrections.

## References

* J. Mujica, *Complex Analysis in Banach Spaces*, North-Holland Mathematics Studies **120**,
  North-Holland, 1986.
-/

public section

open Filter Metric Set Topology

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

namespace TauCeti

/-- **Cauchy's estimate on a ball in a complex normed space.** If `f` is holomorphic on
`ball c r` and bounded there by `M`, then `‖fderiv ℂ f c‖ ≤ 2 * M / r`. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le {f : V → E} {c : V} {r M : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r)) (hr : 0 < r) (hM : ∀ y ∈ ball c r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ 2 * M / r :=
  Complex.norm_fderiv_le_div_of_mapsTo_ball hd
    (mapsTo_closedBall_of_forall_norm_le hM (mem_ball_self hr)) hr

end TauCeti

/-- **A uniform limit of holomorphic maps is holomorphic.** If holomorphic maps `F n` on an open
subset `U` of a complex normed space converge uniformly on `U` to `f`, with values in a complex
Banach space, then `f` is holomorphic on `U`.

This is the analogue, for domains in an arbitrary complex normed space, of Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn` for domains in `ℂ`. -/
theorem TendstoUniformlyOn.differentiableOn [CompleteSpace E] {l : Filter ι} [l.NeBot]
    {F : ι → V → E} {f : V → E} {U : Set V} (hf : TendstoUniformlyOn F f l U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) : DifferentiableOn ℂ f U := by
  -- The Cauchy estimate `TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le` makes the derivatives
  -- uniformly Cauchy on a smaller ball, so they converge uniformly there by completeness of
  -- `V →L[ℂ] E`, and `hasFDerivAt_of_tendstoUniformlyOnFilter` identifies the limit as the
  -- derivative of the limit function.
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  have hr : 0 < R / 2 := half_pos hR
  -- Around each point of `ball x (R / 2)`, the ball of radius `R / 2` stays inside `U`.
  have hsub : ∀ z ∈ ball x (R / 2), ball z (R / 2) ⊆ U := fun z hz =>
    (ball_subset_ball' (by linarith [mem_ball.mp hz])).trans hRU
  -- The derivatives are uniformly Cauchy on `ball x (R / 2)`, by the Cauchy estimate applied to
  -- the differences `F m - F n` on balls of radius `R / 2`.
  have hcauchy : UniformCauchySeqOn (fun n => fderiv ℂ (F n)) l (ball x (R / 2)) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := mem_uniformity_dist.mp hu
    have hδ : 0 < ε * (R / 2) / 4 := by positivity
    filter_upwards [hf.uniformCauchySeqOn _ (dist_mem_uniformity hδ), hF.prod_mk hF]
      with m hm hFm z hz
    have hd₁ := hFm.1.differentiableAt (hU.mem_nhds (hsub z hz (mem_ball_self hr)))
    have hd₂ := hFm.2.differentiableAt (hU.mem_nhds (hsub z hz (mem_ball_self hr)))
    have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      ((hFm.1.sub hFm.2).mono (hsub z hz)) hr fun y hy => by
        simpa [dist_eq_norm] using (hm y (hsub z hz hy)).le
    rw [fderiv_sub hd₁ hd₂] at hest
    refine hεu ?_
    rw [dist_eq_norm]
    calc ‖fderiv ℂ (F m.1) z - fderiv ℂ (F m.2) z‖ ≤ 2 * (ε * (R / 2) / 4) / (R / 2) := hest
      _ < ε := by field_simp; linarith
  -- By completeness, the derivatives converge pointwise, hence uniformly on the small ball.
  choose! g' hg' using fun z (hz : z ∈ ball x (R / 2)) =>
    cauchy_map_iff_exists_tendsto.mp (hcauchy.cauchy_map hz)
  have hT := hcauchy.tendstoUniformlyOn_of_tendsto hg'
  refine (hasFDerivAt_of_tendstoUniformlyOnFilter
    (hT.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr (ball_mem_nhds x hr)))
    ((hF.prod_mk (hU.mem_nhds hx)).mono fun n hn =>
      (hn.1.differentiableAt (hU.mem_nhds hn.2)).hasFDerivAt)
    (eventually_of_mem (hU.mem_nhds hx) fun y hy => hf.tendsto_at hy)).differentiableAt
    |>.differentiableWithinAt

/-- **A locally uniform limit of holomorphic maps is holomorphic.** If holomorphic maps `F n` on an
open subset `U` of a locally compact complex normed space, such as `ℂⁿ`, converge locally uniformly
on `U` to `f`, with values in a complex Banach space, then `f` is holomorphic on `U`.

This is the analogue, for domains in a finite-dimensional complex normed space, of Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn` for domains in `ℂ`. -/
theorem TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace [LocallyCompactSpace V]
    [CompleteSpace E] {l : Filter ι} [l.NeBot] {F : ι → V → E} {f : V → E} {U : Set V}
    (hf : TendstoLocallyUniformlyOn F f l U) (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U)
    (hU : IsOpen U) : DifferentiableOn ℂ f U := by
  intro x hx
  -- On a compact neighbourhood `K ⊆ U` of `x` the convergence is uniform, so `f` is holomorphic
  -- on the interior of `K`, which contains `x`.
  obtain ⟨K, ⟨hKx, hK⟩, hKU⟩ := (compact_basis_nhds x).mem_iff.mp (hU.mem_nhds hx)
  have hT : TendstoUniformlyOn F f l (interior K) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hf K hKU hK).mono interior_subset
  have hd : DifferentiableOn ℂ f (interior K) :=
    hT.differentiableOn (hF.mono fun _ hn => hn.mono (interior_subset.trans hKU)) isOpen_interior
  exact (hd.differentiableAt (interior_mem_nhds.mpr hKx)).differentiableWithinAt

namespace TauCeti

/-- For a series `∑' j, g j` on an open set `U` of a complex normed space whose shifted terms
`g (j + N)` are holomorphic on `U` and uniformly bounded by a summable sequence `r j`, the sum
splits on `U` into the first `N` terms plus a `ℂ`-differentiable tail. -/
theorem tsum_eqOn_sum_add_tail_and_differentiableOn [CompleteSpace E]
    (g : ℕ → V → E) {U : Set V} (hU : IsOpen U) (N : ℕ) {r : ℕ → ℝ} (hr : Summable r)
    (hhol : ∀ j, DifferentiableOn ℂ (g (j + N)) U)
    (hbd : ∀ j, ∀ y ∈ U, ‖g (j + N) y‖ ≤ r j) :
    EqOn (fun y ↦ ∑' j, g j y)
        (fun y ↦ ∑ j ∈ Finset.range N, g j y + ∑' j, g (j + N) y) U ∧
      DifferentiableOn ℂ (fun y ↦ ∑' j, g (j + N) y) U := by
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have hs_y : Summable fun j ↦ g j y :=
      (summable_nat_add_iff N).1 (.of_norm_bounded hr fun j ↦ hbd j y hy)
    exact (hs_y.sum_add_tsum_nat_add N).symm
  · exact (tendstoUniformlyOn_tsum hr hbd).differentiableOn
      (.of_forall fun _ ↦ DifferentiableOn.fun_sum fun j _ ↦ hhol j) hU

/-- **Holomorphy of a series with eventual uniform summable bounds.** A series `∑' i, g i` of
holomorphic maps on an open set `U` of a complex normed space, with values in a complex Banach
space `E`, whose terms are bounded uniformly on `U` by a summable sequence `r` outside a finite set
of indices, is holomorphic on `U`. -/
theorem differentiableOn_tsum_of_eventually [CompleteSpace E] {α : Type*} {g : α → V → E}
    {U : Set V} (hU : IsOpen U) {r : α → ℝ} (hr : Summable r)
    (hhol : ∀ i, DifferentiableOn ℂ (g i) U)
    (hbd : ∀ᶠ i in Filter.cofinite, ∀ y ∈ U, ‖g i y‖ ≤ r i) :
    DifferentiableOn ℂ (fun y ↦ ∑' i, g i y) U := by
  classical
  let T : Finset α := (eventually_cofinite.1 hbd).toFinset
  have htail_bd : ∀ i : { i // i ∉ T }, ∀ y ∈ U, ‖g i.val y‖ ≤ r i.val := fun i ↦
    not_not.mp (mt (eventually_cofinite.1 hbd).mem_toFinset.2 i.property)
  have hsplit : EqOn (fun y ↦ ∑' i, g i y)
      (fun y ↦ ∑ i ∈ T, g i y + ∑' i : { i // i ∉ T }, g i.val y) U := fun y hy ↦ by
    refine (Summable.sum_add_tsum_subtype_compl (.of_norm_bounded_eventually hr ?_) T).symm
    filter_upwards [hbd] with i hi
    exact hi y hy
  have htail : DifferentiableOn ℂ (fun y ↦ ∑' i : { i // i ∉ T }, g i.val y) U :=
    (tendstoUniformlyOn_tsum (hr.subtype _) htail_bd).differentiableOn
      (.of_forall fun _ ↦ DifferentiableOn.fun_sum fun i _ ↦ hhol i.val) hU
  exact ((DifferentiableOn.fun_sum fun i _ ↦ hhol i).add htail).congr fun y hy ↦ hsplit hy

/-- **Telescoping step.** If consecutive differences `h (k + 1) - h k`, from the `m`-th on, are
holomorphic on an open set `U` of a complex normed space and are approximated within `2⁻ᵏ` on `U`
by functions `P k` holomorphic on `U`, then on `U` the corrected limit
`h 0 + ∑' k, (h (k + 1) - h k - P k)` is `h m` plus a holomorphic function. -/
theorem _root_.IsOpen.exists_differentiableOn_eqOn_add_tsum [CompleteSpace E] {h P : ℕ → V → E}
    {U : Set V} (hU : IsOpen U) {m : ℕ} (hP : ∀ k, DifferentiableOn ℂ (P k) U)
    (hdiff : ∀ k, m ≤ k → DifferentiableOn ℂ (h (k + 1) - h k) U)
    (hP_le : ∀ k, m ≤ k → ∀ z ∈ U, ‖(h (k + 1) - h k) z - P k z‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ K : V → E, DifferentiableOn ℂ K U ∧
      EqOn (fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z) (h m + K) U := by
  set e : ℕ → V → E := fun k ↦ h (k + 1) - h k - P k
  obtain ⟨hsplit, htail⟩ := tsum_eqOn_sum_add_tail_and_differentiableOn e hU m
    ((summable_nat_add_iff m).2 summable_geometric_two)
    (fun k ↦ (hdiff (k + m) (Nat.le_add_left m k)).sub (hP (k + m)))
    fun k z hz ↦ hP_le _ (Nat.le_add_left m k) z hz
  refine ⟨fun z ↦ ∑' k, e (k + m) z - ∑ k ∈ Finset.range m, P k z,
    htail.sub (DifferentiableOn.fun_sum fun k _ ↦ hP k), fun z hz ↦ ?_⟩
  have htel : ∑ k ∈ Finset.range m, e k z = h m z - h 0 z - ∑ k ∈ Finset.range m, P k z := by
    simp only [e, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_range_sub fun k ↦ h k z]
  simp only [Pi.add_apply]
  have hsz : (∑' k, (h (k + 1) - h k - P k) z) =
      ∑ k ∈ Finset.range m, e k z + ∑' k, e (k + m) z := hsplit hz
  rw [hsz, htel]
  abel

/-- **Telescoping step on growing balls.** If consecutive differences `h (k + 1) - h k` are
holomorphic on the growing balls `ball c (r k)` of a complex normed space and are approximated
within `2⁻ᵏ` on `closedBall c (r k)` by entire functions `P k`, then on `ball c (r m)` the corrected
limit `h 0 + ∑' k, (h (k + 1) - h k - P k)` is `h m` plus a holomorphic function. -/
theorem exists_differentiableOn_eqOn_add_tsum [CompleteSpace E] {h P : ℕ → V → E} {c : V}
    {r : ℕ → ℝ} (hr : Monotone r) (hP : ∀ k, Differentiable ℂ (P k))
    (hdiff : ∀ k, DifferentiableOn ℂ (h (k + 1) - h k) (ball c (r k)))
    (hP_lt : ∀ k, ∀ z ∈ closedBall c (r k), ‖(h (k + 1) - h k) z - P k z‖ < (1 / 2 : ℝ) ^ k)
    (m : ℕ) : ∃ K : V → E, DifferentiableOn ℂ K (ball c (r m)) ∧
      EqOn (fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z) (h m + K) (ball c (r m)) :=
  isOpen_ball.exists_differentiableOn_eqOn_add_tsum (fun k ↦ (hP k).differentiableOn)
    (fun k hk ↦ (hdiff k).mono (ball_subset_ball (hr hk)))
    fun k hk z hz ↦
      (hP_lt k z (closedBall_subset_closedBall (hr hk) (ball_subset_closedBall hz))).le

end TauCeti
