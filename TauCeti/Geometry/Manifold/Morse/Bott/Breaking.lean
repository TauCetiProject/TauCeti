/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
import Mathlib.Topology.Sequences

/-!
# Breaking of Morse–Bott trajectories at a critical point

Let `X` be a pseudo-gradient field adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`) on a compact boundaryless manifold. Every orbit of its flow
converges forward and backward in time to a critical point of `f`, its forward and backward
endpoints (`TauCeti.IsBottAdaptedPseudoGradient.stableEndpoint`,
`TauCeti.IsBottAdaptedPseudoGradient.unstableEndpoint`). This file proves that a sequence of points
converging to a point of the stable set `W^s(x)` of a critical point `x`, but whose forward
endpoints do not converge to `x`, *breaks* at `x`: along a subsequence, the points of its orbits at
times tending to `+∞` converge to a point `z ≠ x` of the unstable set `W^u(x)` of the same critical
point `x`.

The breaking is seen in a Morse–Bott chart at `x`, in which the flow is the linear flow
`z ↦ (e^{-wᵢ t} zᵢ)ᵢ` with weights `wᵢ ∈ {-1, 0, 1}`. Once the orbit of a point of the sequence has
come close to `x`, its coordinates of negative weight cannot all vanish, since the point would then
flow to a critical point of the chart close to `x`. So the orbit leaves the cube of size `ρ` along
the linear flow, at the time `T = log (ρ / m)` at which the largest coordinate of negative weight,
of size `m`, has grown to size `ρ`. Since `m → 0`, these exit times tend to `+∞`. Meanwhile the
coordinates of weight `0` do not move and those of weight `1` decay, so the exit points converge,
along a subsequence, to a point of the cube of size `ρ` all of whose coordinates of nonnegative
weight vanish: a point of the local unstable slice of `x`, which flows backward to `x` itself.

The critical points of a Morse–Bott function are not isolated, and a broken limit of trajectories
must still be glued at a single critical point: the incoming piece converges forward to `x`, and the
outgoing piece converges backward to the same `x`. This is what the linear model guarantees,
because the flow does not move the coordinates of weight `0`, which run along the critical set. For
a Morse function, this is the breaking lemma
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`.

## Main results

In the namespace `TauCeti.IsBottAdaptedPseudoGradient`:

* `exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`: a sequence converging to a point of
  `W^s(x)`, whose forward endpoints do not converge to `x`, has orbit points, at times tending to
  `+∞`, converging to a point of `W^u(x)` other than `x`.
* `exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet`: the time-reversed statement.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (trajectories between critical submanifolds).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness of spaces of trajectories, in the Morse case).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)
include hX

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] hX in
/-- If some coordinate of negative weight of `z` is nonzero, then so is one of largest size among
the coordinates of negative weight. -/
private theorem exists_weight_neg_forall_abs_le (φ : MorseBottChart E f x)
    {z : Fin (Module.finrank ℝ E) → ℝ} (h : ∃ i, φ.weight i < 0 ∧ z i ≠ 0) :
    ∃ j, φ.weight j < 0 ∧ z j ≠ 0 ∧ ∀ i, φ.weight i < 0 → |z i| ≤ |z j| := by
  obtain ⟨i₀, hi₀, hi₀z⟩ := h
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.filter (φ.weight · < 0))
    (fun i ↦ |z i|) ⟨i₀, by simp [hi₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hjmax
  refine ⟨j, hj, fun h0 ↦ hi₀z (abs_nonpos_iff.1 ?_), hjmax⟩
  simpa [h0] using hjmax i₀ hi₀

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] hX in
/-- **Leaving the cube along the linear flow.** Let `z` lie in the cube of size `ρ`, and let `z j`
be a nonzero coordinate of negative weight, of largest size among those of negative weight. At the
time `T = log (ρ / |z j|) ≥ 0`, every coordinate of negative weight of the linear orbit has size at
most `ρ`, and the linear orbit lies on the boundary of the cube of size `ρ`: the coordinate `j` has
grown to size `ρ`, while the coordinates of nonnegative weight have not grown. -/
private theorem linearFlow_log_div_abs (φ : MorseBottChart E f x)
    {z : Fin (Module.finrank ℝ E) → ℝ} {ρ : ℝ} (hzρ : ‖z‖ ≤ ρ) {j : Fin (Module.finrank ℝ E)}
    (hj : φ.weight j < 0) (hjz : z j ≠ 0)
    (hmax : ∀ i, φ.weight i < 0 → |z i| ≤ |z j|) :
    0 ≤ Real.log (ρ / |z j|) ∧
      (∀ i, φ.weight i < 0 → Real.exp (Real.log (ρ / |z j|)) * |z i| ≤ ρ) ∧
      ‖φ.linearFlow (Real.log (ρ / |z j|)) z‖ = ρ := by
  have hm : 0 < |z j| := abs_pos.2 hjz
  have hmρ : |z j| ≤ ρ := (norm_le_pi_norm z j).trans hzρ
  have hρ : 0 < ρ := hm.trans_le hmρ
  have hexp : Real.exp (Real.log (ρ / |z j|)) = ρ / |z j| := Real.exp_log (by positivity)
  have hT : 0 ≤ Real.log (ρ / |z j|) := Real.log_nonneg (by rwa [le_div_iff₀ hm, one_mul])
  have hneg (i) (hi : φ.weight i < 0) : Real.exp (Real.log (ρ / |z j|)) * |z i| ≤ ρ := by
    rw [hexp, div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (hmax i hi) hρ.le
  have hwneg (i) (hi : φ.weight i < 0) : φ.weight i = -1 := by
    rcases φ.weight_eq_neg_one_or_eq_zero_or_eq_one i with h | h | h
    · exact h
    all_goals rw [h] at hi; norm_num at hi
  refine ⟨hT, hneg, le_antisymm ((pi_norm_le_iff_of_nonneg hρ.le).2 fun i ↦ ?_) ?_⟩
  · rw [Real.norm_eq_abs]
    rcases lt_or_ge (φ.weight i) 0 with hi | hi
    · rw [φ.linearFlow_of_weight_eq_neg_one (hwneg i hi), abs_mul, Real.abs_exp]
      exact hneg i hi
    · rw [φ.linearFlow_apply, abs_mul, Real.abs_exp]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((norm_le_pi_norm z i).trans hzρ)
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hi hT))
  · have h := norm_le_pi_norm (φ.linearFlow (Real.log (ρ / |z j|)) z) j
    rwa [φ.linearFlow_of_weight_eq_neg_one (hwneg j hj), Real.norm_eq_abs, abs_mul, Real.abs_exp,
      hexp, div_mul_cancel₀ _ hm.ne'] at h

/-- A point of a Morse–Bott chart with small coordinates, all of whose coordinates of nonnegative
weight vanish, lies on the unstable set of the centre: it flows backward to `x` along the linear
flow. -/
private theorem toChart_symm_coord_symm_mem_unstableSet (φ : MorseBottChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {r : ℝ} (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target)
    {e : Fin (Module.finrank ℝ E) → ℝ} (he : ‖e‖ < r / 2) (he0 : ∀ i, 0 ≤ φ.weight i → e i = 0) :
    φ.toChart.symm (φ.coord.symm e) ∈ hX.flow.unstableSet x := by
  have hT : φ.coord.symm e ∈ φ.toChart.target := hrT e (by linarith [norm_nonneg e])
  have hc : φ.coord (φ.toChart (φ.toChart.symm (φ.coord.symm e))) = e := by
    rw [φ.toChart.right_inv hT, LinearEquiv.apply_symm_apply]
  -- Along the reversed field, adapted to `-f`, the point lies on the stable slice of `x`.
  have hlim := hX.neg.tendsto_flow_of_forall_coord_eq_zero φ.neg (φ.coord_mfderiv_neg hφ)
    (r := r) (by simpa using hrT) (by simpa using φ.toChart.map_target hT)
    (by simpa [hc] using he) fun i hi ↦ by
      simp only [MorseBottChart.neg_weight, Pi.neg_apply, neg_neg_iff_pos,
        MorseBottChart.neg_coord, MorseBottChart.neg_toChart, hc] at hi ⊢
      exact he0 i hi.le
  have hproj : (fun i ↦ if φ.neg.weight i = 0 then
      φ.neg.coord (φ.neg.toChart (φ.toChart.symm (φ.coord.symm e))) i else 0) = 0 := by
    funext i
    simp only [MorseBottChart.neg_weight, Pi.neg_apply, neg_eq_zero, MorseBottChart.neg_coord,
      MorseBottChart.neg_toChart, hc, Pi.zero_apply, ite_eq_right_iff]
    exact fun hi ↦ he0 i hi.ge
  rw [hproj, MorseBottChart.neg_toChart, MorseBottChart.neg_coord,
    φ.toChart_symm_coord_symm_zero, hX.neg_flow] at hlim
  rw [← Flow.stableSet_reverse]
  exact Flow.mem_stableSet.2 hlim

/-- If the orbits of a sequence approach the stable slice of a Morse–Bott chart at `x` through
points of the slice itself, then their forward endpoints converge to `x`: each of them flows to the
projection of its coordinates onto the critical set, and these projections converge to that of the
limit, which is `x`. -/
private theorem tendsto_stableEndpoint_of_forall_coord_eq_zero (φ : MorseBottChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {r : ℝ} (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ φ.toChart.source) (hy0 : ∀ i, φ.weight i = 0 → φ.coord (φ.toChart y) i = 0)
    {q : ℕ → M} (hq : Tendsto q atTop (𝓝 y))
    (hqr : ∀ᶠ n in atTop, q n ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart (q n))‖ < r / 2 ∧
      ∀ i, φ.weight i < 0 → φ.coord (φ.toChart (q n)) i = 0) :
    Tendsto (fun n ↦ hX.stableEndpoint (q n)) atTop (𝓝 x) := by
  set P : (Fin (Module.finrank ℝ E) → ℝ) → Fin (Module.finrank ℝ E) → ℝ :=
    fun z i ↦ if φ.weight i = 0 then z i else 0
  have hP : Continuous P := continuous_pi fun i ↦ by
    by_cases hi : φ.weight i = 0
    · simpa [P, hi] using continuous_apply i
    · simpa [P, hi] using continuous_const
  have hPy : P (φ.coord (φ.toChart y)) = 0 := by
    funext i
    by_cases hi : φ.weight i = 0
    · simp [P, hi, hy0 i hi]
    · simp [P, hi]
  have hcoord : Tendsto (fun n ↦ φ.coord (φ.toChart (q n))) atTop (𝓝 (φ.coord (φ.toChart y))) :=
    (φ.continuous_coord.continuousAt.comp (φ.toChart.continuousAt hy)).tendsto.comp hq
  have hlim := φ.tendsto_toChart_symm_coord_symm_nhds_zero.comp
    (hPy ▸ (hP.tendsto _).comp hcoord)
  refine hlim.congr' ?_
  filter_upwards [hqr] with n ⟨hn, hnr, hn0⟩
  exact (hX.stableEndpoint_eq_iff_mem_stableSet.2
    (Flow.mem_stableSet.2 (hX.tendsto_flow_of_forall_coord_eq_zero φ hφ hrT hn hnr hn0))).symm

/-- **Exit points of orbits leaving a Morse–Bott chart.** In a Morse–Bott chart at `x`, let the
coordinates of the points `p k` lie in the cube of size `r / 4`, each with a nonzero coordinate of
negative weight, and converge to coordinates whose components of weight `≤ 0` vanish, those of a
point of the local stable slice of `x`. Then, along a subsequence, the points of the orbits of the
`p k` at the times at which they leave the cube of size `r / 4`, which tend to `+∞`, converge to a
point `z ≠ x` of the unstable set of `x`. -/
private theorem exists_tendsto_flow_mem_unstableSet_of_coord (φ : MorseBottChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {r : ℝ} (hrT : ∀ z, ‖z‖ < r → φ.coord.symm z ∈ φ.toChart.target)
    {p : ℕ → M} (hp : ∀ k, p k ∈ φ.toChart.source)
    (hpr : ∀ k, ‖φ.coord (φ.toChart (p k))‖ < r / 4)
    (hpneg : ∀ k, ∃ i, φ.weight i < 0 ∧ φ.coord (φ.toChart (p k)) i ≠ 0)
    {ζ' : Fin (Module.finrank ℝ E) → ℝ}
    (hζ : Tendsto (fun k ↦ φ.coord (φ.toChart (p k))) atTop (𝓝 ζ'))
    (hζ'neg : ∀ i, φ.weight i < 0 → ζ' i = 0) (hζ'0 : ∀ i, φ.weight i = 0 → ζ' i = 0) :
    ∃ z ∈ hX.flow.unstableSet x, z ≠ x ∧ ∃ (ψ : ℕ → ℕ) (T : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto T atTop atTop ∧
        Tendsto (fun k ↦ hX.flow (T k) (p (ψ k))) atTop (𝓝 z) := by
  set ζ : ℕ → Fin (Module.finrank ℝ E) → ℝ := fun k ↦ φ.coord (φ.toChart (p k))
  have hr : 0 < r := by linarith [norm_nonneg (ζ 0), hpr 0]
  -- The largest coordinate of negative weight of each `ζ k`, and the exit time it determines.
  choose j hj hjz hjmax using fun k ↦ exists_weight_neg_forall_abs_le φ (hpneg k)
  set T : ℕ → ℝ := fun k ↦ Real.log (r / 4 / |ζ k (j k)|)
  set e : ℕ → Fin (Module.finrank ℝ E) → ℝ := fun k ↦ φ.linearFlow (T k) (ζ k)
  have hexit (k : ℕ) := linearFlow_log_div_abs φ (hpr k).le (hj k) (hjz k) (hjmax k)
  have hflowT (k : ℕ) : hX.flow (T k) (p k) = φ.toChart.symm (φ.coord.symm (e k)) :=
    (hX.norm_linearFlow_lt_and_flow_eq_of_exp_mul_lt φ hφ hrT (hp k) ((hpr k).trans (by linarith))
      (hexit k).1 fun i hi ↦ ((hexit k).2.1 i hi).trans_lt (by linarith)).2
  -- The largest coordinates of negative weight tend to `0`, so the exit times tend to `+∞`.
  have hm : Tendsto (fun k ↦ |ζ k (j k)|) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k ↦ abs_nonneg _) (fun k ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hζ), .of_forall fun k ↦ abs_pos.2 (hjz k)⟩
    simpa [hζ'neg _ (hj k)] using norm_le_pi_norm (ζ k - ζ') (j k)
  have hT : Tendsto T atTop atTop := by
    refine (Real.tendsto_log_atTop.comp
      ((hm.inv_tendsto_nhdsGT_zero).const_mul_atTop (by positivity : (0 : ℝ) < r / 4))).congr
      fun k ↦ ?_
    simp [T, div_eq_mul_inv]
  -- The coordinates of nonnegative weight of the exit points tend to `0`.
  have he0 (i) (hi : 0 ≤ φ.weight i) : Tendsto (fun k ↦ e k i) atTop (𝓝 0) := by
    have hζi : Tendsto (fun k ↦ ζ k i) atTop (𝓝 (ζ' i)) :=
      ((continuous_apply i).tendsto _).comp hζ
    rcases φ.weight_eq_neg_one_or_eq_zero_or_eq_one i with h | h | h
    · rw [h] at hi; norm_num at hi
    · simpa [e, h, hζ'0 i h] using hζi
    · simpa [e, h] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).mul hζi
  -- The exit points lie on the boundary of the cube of size `r / 4`, so a subsequence converges.
  obtain ⟨e₀, -, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) (r / 4)).tendsto_subseq (x := e)
      fun k ↦ mem_closedBall_zero_iff.2 (hexit k).2.2.le
  have hnorm : ‖e₀‖ = r / 4 :=
    tendsto_nhds_unique hlim.norm (tendsto_const_nhds.congr fun k ↦ ((hexit (ψ k)).2.2).symm)
  have he₀0 (i) (hi : 0 ≤ φ.weight i) : e₀ i = 0 :=
    tendsto_nhds_unique (((continuous_apply i).tendsto _).comp hlim)
      ((he0 i hi).comp hψ.tendsto_atTop)
  have hT₀ : φ.coord.symm e₀ ∈ φ.toChart.target := hrT e₀ (by linarith)
  refine ⟨φ.toChart.symm (φ.coord.symm e₀),
    hX.toChart_symm_coord_symm_mem_unstableSet φ hφ hrT (by linarith) he₀0, fun h ↦ ?_,
    ψ, T ∘ ψ, hψ, hT.comp hψ.tendsto_atTop, ?_⟩
  · have h' := congrArg φ.toChart h
    rw [φ.toChart.right_inv hT₀, φ.apply_self, LinearEquiv.map_eq_zero_iff] at h'
    rw [h', norm_zero] at hnorm
    linarith
  · have hcont : ContinuousAt (fun w ↦ φ.toChart.symm (φ.coord.symm w)) e₀ :=
      (φ.toChart.continuousAt_symm hT₀).comp
        (φ.coordL.symm.continuous.continuousAt.congr (.of_forall φ.coordL_symm_apply))
    exact (hcont.tendsto.comp hlim).congr fun k ↦ (hflowT (ψ k)).symm

/-- **Sequences converging into a stable set break at its critical point.** Let `x` be a critical
point and `v` a sequence converging to a point `y` of the stable set `W^s(x)`, whose forward
endpoints do not converge to `x`. Then along a subsequence, the points of the orbits of `v` at
times tending to `+∞` converge to a point `z ≠ x` of the unstable set `W^u(x)` of the same critical
point `x`.

The hypothesis on the forward endpoints holds, for instance, when they all lie in a closed set not
containing `x`; it cannot be weakened to `v n ∉ W^s(x)`, since the critical points of a Morse–Bott
function are not isolated: the points `v n` may flow to critical points converging to `x`. -/
theorem exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet {y : M}
    (hy : y ∈ hX.flow.stableSet x) {v : ℕ → M} (hv : Tendsto v atTop (𝓝 y))
    (hvx : ¬ Tendsto (fun n ↦ hX.stableEndpoint (v n)) atTop (𝓝 x)) :
    ∃ z ∈ hX.flow.unstableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      StrictMono n ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ hX.flow (t k) (v (n k))) atTop (𝓝 z) := by
  have hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 := hX.mfderiv_eq_zero_of_mem_stableSet hy
  obtain ⟨φ, hφ⟩ := hX.exists_morseBottChart x hx
  obtain ⟨r, hr, hrT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  obtain ⟨ε₀, hε₀, hstab⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  set ε := min ε₀ (r / 4)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  -- At some time `s` the orbit of `y` lies in an open set `U` of points with coordinates smaller
  -- than `ε`, and so do the orbits of the `v n` for large `n`.
  obtain ⟨U, hUW, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (φ.eventually_mem_source_norm_coord_lt hε)
  obtain ⟨s, hsU⟩ := ((Flow.mem_stableSet.1 hy).eventually (hUo.mem_nhds hxU)).exists
  have hq : Tendsto (fun n ↦ hX.flow s (v n)) atTop (𝓝 (hX.flow s y)) :=
    ((hX.flow.continuous_toFun s).tendsto y).comp hv
  have hqU : ∀ᶠ n in atTop, hX.flow s (v n) ∈ U := hq.eventually (hUo.mem_nhds hsU)
  obtain ⟨hys, hyε⟩ := hUW hsU
  -- The point `Φ_s y` lies on the stable slice of `x`, with the coordinates of weight `0` of `x`.
  obtain ⟨hyneg, hy0⟩ := (hstab _ hys (hyε.trans_le (min_le_left _ _)) x φ.mem_source hx).1
    (Flow.isInvariant_stableSet _ _ s hy)
  simp only [φ.apply_self, map_zero, Pi.zero_apply] at hy0
  -- Infinitely many of the orbits are not on the stable slice: otherwise their forward endpoints
  -- would converge to `x`.
  have hfreq : ∃ᶠ n in atTop,
      ∃ i, φ.weight i < 0 ∧ φ.coord (φ.toChart (hX.flow s (v n))) i ≠ 0 := fun h ↦ hvx <| by
    refine (hX.tendsto_stableEndpoint_of_forall_coord_eq_zero φ hφ hrT hys hy0 hq ?_).congr
      fun n ↦ hX.stableEndpoint_flow s (v n)
    filter_upwards [hqU, h] with n hn hn'
    simp only [not_exists, not_and, not_not] at hn'
    exact ⟨(hUW hn).1, (hUW hn).2.trans_le ((min_le_right _ _).trans (by linarith)), hn'⟩
  obtain ⟨n₁, hn₁, hP⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hqU)
  -- Their exit points from the cube of size `r / 4` converge to a point of `W^u(x)`.
  obtain ⟨z, hz, hzx, ψ, T, hψ, hT, hlim⟩ :=
    hX.exists_tendsto_flow_mem_unstableSet_of_coord φ hφ hrT (fun k ↦ (hUW (hP k).2).1)
      (fun k ↦ (hUW (hP k).2).2.trans_le (min_le_right _ _)) (fun k ↦ (hP k).1)
      (((φ.continuous_coord.continuousAt.comp (φ.toChart.continuousAt hys)).tendsto.comp
        hq).comp hn₁.tendsto_atTop) hyneg hy0
  refine ⟨z, hz, hzx, n₁ ∘ ψ, fun k ↦ T k + s, hn₁.comp hψ,
    tendsto_atTop_add_const_right _ s hT, hlim.congr fun k ↦ ?_⟩
  simp only [comp_apply, Flow.map_add]

/-- **Sequences converging into an unstable set break at its critical point.** The time reversal of
`TauCeti.IsBottAdaptedPseudoGradient.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`: if
`v` converges to a point of the unstable set `W^u(x)` and the backward endpoints of the `v n` do not
converge to `x`, then along a subsequence, the points of the orbits of `v` at times tending to `-∞`
converge to a point `z ≠ x` of the stable set `W^s(x)`. -/
theorem exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet {y : M}
    (hy : y ∈ hX.flow.unstableSet x) {v : ℕ → M} (hv : Tendsto v atTop (𝓝 y))
    (hvx : ¬ Tendsto (fun n ↦ hX.unstableEndpoint (v n)) atTop (𝓝 x)) :
    ∃ z ∈ hX.flow.stableSet x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      StrictMono n ∧ Tendsto t atTop atBot ∧
        Tendsto (fun k ↦ hX.flow (t k) (v (n k))) atTop (𝓝 z) := by
  obtain ⟨z, hz, hzx, n, t, hn, ht, hlim⟩ :=
    hX.neg.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet
      (by rwa [hX.neg_flow, Flow.stableSet_reverse]) hv (by rwa [hX.neg_stableEndpoint])
  rw [hX.neg_flow, Flow.unstableSet_reverse] at hz
  refine ⟨z, hz, hzx, n, fun k ↦ -t k, hn, tendsto_neg_atTop_atBot.comp ht, ?_⟩
  simpa [hX.neg_flow] using hlim

end IsBottAdaptedPseudoGradient

end TauCeti
