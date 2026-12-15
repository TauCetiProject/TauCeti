/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Breaking
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Sequences

/-!
# Sequential compactness of Morse–Bott trajectories

Let `X` be a pseudo-gradient field adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`) on a compact boundaryless manifold `M`, and let `C` and
`D` be closed sets, such as two critical submanifolds. The trajectories from `C` to `D` are the
points of

`W^u(C) ∩ W^s(D) = (⋃ p ∈ C, W^u(p)) ∩ ⋃ q ∈ D, W^s(q)`.

This file proves that they are sequentially compact up to breaking. Every sequence of such points
has a subsequence converging, after time shifts, to a *broken trajectory*: a chain of critical
points `x 0, x 1, …, x k` with `x 0 ∈ C` and `x k ∈ D`, along which `f` strictly decreases,
where `x 0` and `x k` are the limits of the backward and forward endpoints of the subsequence,
together with points `z i` on trajectories from `x i` to `x (i + 1)`, which are the limits of the
points of the orbits of the subsequence at times `s i`. The time shifts are ordered, `s i' - s i`
tending to `+∞` whenever `i < i'`, so the components appear in order and move apart.

The components are glued at single critical points: the component through `z i` converges forward
to the same point `x (i + 1)` from which the component through `z (i + 1)` starts. So the limit
lies on an iterated fibre product of the spaces of trajectories between the critical sets, along
their target and source maps, as in the broken strata of the compactified Morse–Bott trajectory
spaces. This rests on the breaking lemma
`TauCeti.IsBottAdaptedPseudoGradient.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`,
which keeps track of the critical point at which a sequence breaks, although the critical points are
not isolated.

No transversality is assumed, so the chain is bounded only through the values of `f`: a Morse–Bott
function on a compact manifold has finitely many critical values
(`TauCeti.IsBottAdaptedPseudoGradient.finite_image_criticalPoints`), and the values
`f (x i)` are distinct critical values. In particular, when `f` has no critical value strictly
between the levels of `C` and `D`, nothing can break, and the trajectories from `C` to `D` are
sequentially compact up to time translation
(`TauCeti.IsBottAdaptedPseudoGradient.exists_subseq_tendsto_of_forall_notMem_Ioo`).

For a Morse function, these are
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken` and its companions,
where the chain is bounded by the Morse index under the Morse–Smale condition.

## Main results

In the namespace `TauCeti.IsBottAdaptedPseudoGradient`:

* `exists_subseq_tendsto_broken_of_tendsto_mem_stableSet`: a sequence of `W^s(D)` converging to a
  point of `W^s(b)` converges, after time shifts tending to `+∞`, to a broken trajectory from `b`
  to the limit of its forward endpoints in `D`.
* `exists_subseq_tendsto_broken`: sequential compactness of the trajectories from `C` to `D`, with
  broken limits and ordered time shifts.
* `exists_subseq_tendsto_of_forall_notMem_Ioo`: without critical values between the levels of `C`
  and `D`, the limit is unbroken.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (trajectories between critical submanifolds and
  their broken limits).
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
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsBottAdaptedPseudoGradient

variable (hX : IsBottAdaptedPseudoGradient f X)
include hX

/-- **Forward broken limits.** Let `D` be a closed set and `v` a sequence of points of the stable
set `W^s(D)` converging to a point `y` of the stable set `W^s(b)` of a critical point `b`. Then a
subsequence of `v` converges, after time shifts tending to `+∞`, to a trajectory broken along a
chain of critical points `b = x 0, x 1, …, x k ∈ D` along which `f` strictly decreases. The
component from `x i` to `x (i + 1)` passes through the point `z i`, which is the limit of the
points of the orbits of the subsequence at the times `s i`. The time shifts are ordered:
`s i' - s i` tends to `+∞` whenever `i < i'`. The last point `x k` is the limit of the forward
endpoints of the subsequence; when the forward endpoints of `v` converge to `b`, the chain is the
single point `b`. -/
theorem exists_subseq_tendsto_broken_of_tendsto_mem_stableSet {D : Set M} (hD : IsClosed D)
    {b y : M} (hy : y ∈ hX.flow.stableSet b) {v : ℕ → M} (hv : Tendsto v atTop (𝓝 y))
    (hvD : ∀ j, v j ∈ ⋃ q ∈ D, hX.flow.stableSet q) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = b ∧ x (Fin.last k) ∈ D ∧
      Tendsto (fun j ↦ hX.stableEndpoint (v (n j))) atTop (𝓝 (x (Fin.last k))) ∧
      (∀ i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x i) = 0) ∧ StrictAnti (fun i ↦ f (x i)) ∧
      (∀ i, z i ∈ hX.flow.unstableSet (x i.castSucc) ∩ hX.flow.stableSet (x i.succ)) ∧
      (∀ i, Tendsto (s i) atTop atTop) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ hX.flow (s i j) (v (n j))) atTop (𝓝 (z i)) := by
  -- Break the limit at `b`, follow the outgoing orbit to its forward endpoint `b'`, on a lower
  -- level, and continue from there by induction on the number of critical values below `f b`.
  set V := hX.finite_image_criticalPoints.toFinset
  induction hm : (V.filter (· < f b)).card using Nat.strong_induction_on
    generalizing b y v with
  | _ m ih =>
    -- If the forward endpoints of the `v j`, which lie in `D`, converge to `b`, nothing breaks.
    by_cases hvb : Tendsto (fun j ↦ hX.stableEndpoint (v j)) atTop (𝓝 b)
    · exact ⟨0, fun _ ↦ b, Fin.elim0, Fin.elim0, id, strictMono_id, rfl,
        hD.mem_of_tendsto hvb (.of_forall fun j ↦ hX.mem_biUnion_stableSet_iff.1 (hvD j)), hvb,
        fun _ ↦ hX.mfderiv_eq_zero_of_mem_stableSet hy,
        fun i j hij ↦ (hij.ne (Subsingleton.elim (α := Fin 1) i j)).elim, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain ⟨w, hwU, hwb, n₁, t, hn₁, ht, hlim⟩ :=
      hX.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet hy hv hvb
    have hwb' : w ∈ hX.flow.stableSet (hX.stableEndpoint w) :=
      hX.stableEndpoint_eq_iff_mem_stableSet.1 rfl
    have hlt : f (hX.stableEndpoint w) < f b :=
      (hX.apply_stableEndpoint_le w).trans_lt (hX.apply_lt_of_mem_unstableSet_of_ne hwU hwb)
    -- There are fewer critical values below `f (stableEndpoint w)` than below `f b`.
    have hV : f (hX.stableEndpoint w) ∈ V := by
      exact hX.finite_image_criticalPoints.mem_toFinset.2
        ⟨_, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_stableEndpoint_eq_zero w), rfl⟩
    have hcard : (V.filter (· < f (hX.stableEndpoint w))).card < m :=
      hm ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset (by grind)).2
        ⟨f (hX.stableEndpoint w), by simp [hV, hlt], by simp⟩)
    obtain ⟨k, x, z, s, n, hn, hx0, hxk, hend, hxc, hxf, hz, hs, hss, hzlim⟩ :=
      ih _ hcard hwb' hlim (fun j ↦ by simpa [hX.mem_biUnion_stableSet_iff] using hvD (n₁ j)) rfl
    have hT : Tendsto (fun j ↦ t (n j)) atTop atTop := ht.comp hn.tendsto_atTop
    refine ⟨k + 1, Fin.cons b x, Fin.cons w z,
      Fin.cons (fun j ↦ t (n j)) (fun i j ↦ s i j + t (n j)), n₁ ∘ n,
      hn₁.comp hn, rfl, by rwa [← Fin.succ_last, Fin.cons_succ],
      by simpa [← Fin.succ_last, Fin.cons_succ] using hend,
      Fin.forall_fin_succ.2 ⟨hX.mfderiv_eq_zero_of_mem_stableSet hy, hxc⟩,
      ?_, Fin.forall_fin_succ.2 ⟨?_, fun i ↦ ?_⟩,
      Fin.forall_fin_succ.2 ⟨hT, fun i ↦ (hs i).atTop_add_atTop hT⟩, ?_,
      Fin.forall_fin_succ.2 ⟨hlim.comp hn.tendsto_atTop, fun i ↦ ?_⟩⟩
    · rw [Fin.strictAnti_iff_succ_lt] at hxf ⊢
      refine Fin.forall_fin_succ.2 ⟨by simpa [hx0] using hlt, fun i ↦ ?_⟩
      simpa [← Fin.succ_castSucc] using hxf i
    · simpa [hx0] using And.intro hwU hwb'
    · simpa [← Fin.succ_castSucc] using hz i
    · intro i i' hii'
      induction i' using Fin.cases with
      | zero => exact absurd hii' (Fin.not_lt_zero i)
      | succ i' =>
        induction i using Fin.cases with
        | zero => simpa using hs i'
        | succ i => simpa using hss i i' (Fin.succ_lt_succ_iff.1 hii')
    · simpa [Flow.map_add] using hzlim i

/-- **Sequential compactness of Morse–Bott trajectories, with broken limits.** Let `C` and `D` be
closed sets, and `u` a sequence of points of trajectories from `C` to `D`. Then a subsequence of `u`
converges, after time shifts, to a trajectory broken along a chain of critical points
`x 0, x 1, …, x k` with `x 0 ∈ C` and `x k ∈ D`, along which `f` strictly decreases. The component
from `x i` to `x (i + 1)` passes through the point `z i`, which is the limit of the points of the
orbits of the subsequence at the times `s i`, and the time shifts are ordered: `s i' - s i` tends
to `+∞` whenever `i < i'`. The starting point `x 0` is the limit of the backward endpoints of the
subsequence, and the last point `x k` is the limit of its forward endpoints.

Consecutive components are glued at a single critical point `x (i + 1)`: the limit is a point of an
iterated fibre product of trajectory spaces over the intermediate critical sets. -/
theorem exists_subseq_tendsto_broken {C D : Set M} (hC : IsClosed C) (hD : IsClosed D)
    (u : ℕ → M)
    (hu : ∀ j, u j ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 ∈ C ∧ x (Fin.last k) ∈ D ∧
      Tendsto (fun j ↦ hX.unstableEndpoint (u (n j))) atTop (𝓝 (x 0)) ∧
      Tendsto (fun j ↦ hX.stableEndpoint (u (n j))) atTop (𝓝 (x (Fin.last k))) ∧
      (∀ i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x i) = 0) ∧ StrictAnti (fun i ↦ f (x i)) ∧
      (∀ i, z i ∈ hX.flow.unstableSet (x i.castSucc) ∩ hX.flow.stableSet (x i.succ)) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ hX.flow (s i j) (u (n j))) atTop (𝓝 (z i)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  -- The backward endpoints of the `u j` lie in the compact set `C`: a subsequence converges to a
  -- point `p` of `C`, a critical point.
  obtain ⟨p, hpC, σ, hσ, hpσ⟩ := hC.isCompact.tendsto_subseq
    (x := fun j ↦ hX.unstableEndpoint (u j)) fun j ↦ hX.mem_biUnion_unstableSet_iff.1 (hu j).1
  have hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 <|
    hX.isClosed_criticalPoints.mem_of_tendsto hpσ <| .of_forall fun j ↦
      mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_unstableEndpoint_eq_zero _)
  -- Flow each `u (σ j)` backward until it is `1 / (j + 1)`-close to its backward endpoint. The
  -- resulting points converge to `p`, a point of `W^s(p)`, and break forward along the chain.
  have hτ (j : ℕ) : ∃ τ, dist (hX.flow τ (u (σ j))) (hX.unstableEndpoint (u (σ j))) < 1 / (j + 1) :=
    ((hX.tendsto_flow_unstableEndpoint _).eventually
      (Metric.ball_mem_nhds _ j.one_div_pos_of_nat)).exists
  choose τ hτ using hτ
  have hw : Tendsto (fun j ↦ hX.flow (τ j) (u (σ j))) atTop (𝓝 p) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ (dist_triangle _ _ _).trans (add_le_add_left (hτ j).le _)) ?_)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.1 hpσ)
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hend, hxc, hxf, hz, -, hss, hzlim⟩ :=
    hX.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet hD
      (Flow.self_mem_stableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hp)) hw
      fun j ↦ by simpa [hX.mem_biUnion_stableSet_iff] using (hu (σ j)).2
  refine ⟨k, x, z, fun i j ↦ s i j + τ (n j), σ ∘ n, hσ.comp hn, hx0 ▸ hpC, hxk,
    hx0 ▸ hpσ.comp hn.tendsto_atTop, by simpa using hend, hxc, hxf, hz, fun i i' hii' ↦ ?_,
    fun i ↦ ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hss i i' hii'
  · simpa only [comp_apply, Flow.map_add] using hzlim i

/-- **Trajectories between adjacent critical levels are sequentially compact.** Let `C` and `D` be
closed sets on the levels `c` and `d < c`, such as two critical submanifolds, and suppose that `f`
has no critical value strictly between `d` and `c`. Then every sequence of points of trajectories
from `C` to `D` has a subsequence converging, after time shifts, to a point of a trajectory from `C`
to `D`: no trajectory can break, since a broken limit would pass through a critical point on an
intermediate level. -/
theorem exists_subseq_tendsto_of_forall_notMem_Ioo {C D : Set M} {c d : ℝ} (hC : IsClosed C)
    (hD : IsClosed D) (hCc : ∀ p ∈ C, f p = c) (hDd : ∀ q ∈ D, f q = d) (hdc : d < c)
    (hcrit : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → f p ∉ Ioo d c) (u : ℕ → M)
    (hu : ∀ j, u j ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q) :
    ∃ z ∈ (⋃ p ∈ C, hX.flow.unstableSet p) ∩ ⋃ q ∈ D, hX.flow.stableSet q,
      ∃ (s : ℕ → ℝ) (n : ℕ → ℕ), StrictMono n ∧
        Tendsto (fun j ↦ hX.flow (s j) (u (n j))) atTop (𝓝 z) := by
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, -, -, hxc, hxf, hz, -, hzlim⟩ :=
    hX.exists_subseq_tendsto_broken hC hD u hu
  -- The chain has exactly one component: it cannot be a single point, since `d < c`, and an
  -- intermediate critical point would lie strictly between the levels `d` and `c`.
  obtain rfl : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · refine (Nat.lt_succ_iff.1 hk).antisymm (Nat.one_le_iff_ne_zero.2 fun hk0 ↦ ?_)
      subst hk0
      exact hdc.ne ((hDd _ hxk).symm.trans (hCc _ hx0))
    · have h1 : (0 : Fin (k + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 one_pos
      have h2 : (⟨1, by omega⟩ : Fin (k + 1)) < Fin.last k := Fin.mk_lt_mk.2 (by omega)
      refine absurd ⟨?_, ?_⟩ (hcrit _ (hxc ⟨1, by omega⟩))
      · exact (hDd _ hxk).symm.trans_lt (hxf h2)
      · exact (hxf h1).trans_eq (hCc _ hx0)
  exact ⟨z 0, ⟨mem_biUnion hx0 (hz 0).1, mem_biUnion hxk (hz 0).2⟩, s 0, n, hn, hzlim 0⟩

end IsBottAdaptedPseudoGradient

end TauCeti
