/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Conjugacy
public import TauCeti.Dynamics.Flow.Transitive
public import TauCeti.Dynamics.TopologicalMixing
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Compact

/-!
# Topologically mixing flows

A flow `ϕ` is *topologically mixing* when for all nonempty open sets `U` and `V` the image
`ϕ t '' U` meets `V` at every large time `t`. This is the continuous-time form of
`TauCeti.IsTopologicallyMixing` for maps.

## Main definitions

* `Flow.IsTopologicallyMixing ϕ`: the flow `ϕ` is topologically mixing.

## Main results

* `Flow.IsTopologicallyMixing.isTopologicallyTransitive_restrictNonneg`,
  `Flow.IsTopologicallyMixing.isTopologicallyTransitive`: a mixing flow is transitive in forward
  time, hence also in signed time.
* `Flow.IsTopologicallyMixing.of_isSemiconjugacy`: mixing passes to factors.
* `Homeomorph.isTopologicallyMixing_conjFlow_iff`: mixing is invariant under conjugacy by a
  homeomorphism.
* `Flow.isTopologicallyMixing_iff_apply`: a real flow is mixing if and only if its time-`t` map is
  mixing, for any `t > 0`. The forward implication restricts to the times `n t`; the converse
  covers the offsets `[0, t]` by finitely many short intervals, along each of which a fixed open
  set flows into `V`.
-/

public section

open Set Filter Topology

namespace Flow

variable {τ X Y : Type*} [TopologicalSpace τ] [TopologicalSpace X] [TopologicalSpace Y]

section Monoid

variable [AddMonoid τ] [Preorder τ]

/-- A flow is *topologically mixing* when for nonempty open sets `U` and `V` the image
`ϕ t '' U` meets `V` at every large time `t`. -/
def IsTopologicallyMixing (ϕ : Flow τ X) : Prop :=
  ∀ ⦃U V : Set X⦄, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∀ᶠ t in atTop, (ϕ t '' U ∩ V).Nonempty

variable {ϕ : Flow τ X} {ψ : Flow τ Y}

/-- The defining property of a topologically mixing flow. -/
theorem isTopologicallyMixing_iff :
    ϕ.IsTopologicallyMixing ↔ ∀ ⦃U V : Set X⦄, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∀ᶠ t in atTop, (ϕ t '' U ∩ V).Nonempty :=
  Iff.rfl

/-- **Mixing implies forward transitivity**: nonempty open sets `U` and `V` meet after some time
`t ≥ 0`. -/
theorem IsTopologicallyMixing.isTopologicallyTransitive_restrictNonneg [IsDirectedOrder τ]
    [AddLeftMono τ] (h : ϕ.IsTopologicallyMixing) :
    ϕ.restrictNonneg.IsTopologicallyTransitive :=
  isTopologicallyTransitive_restrictNonneg_iff.2 fun _ _ hU hU₀ hV hV₀ ↦
    ((h hU hU₀ hV hV₀).and (eventually_ge_atTop 0)).exists.imp fun _ ht ↦ ⟨ht.2, ht.1⟩

/-- A topologically mixing flow is topologically transitive. -/
theorem IsTopologicallyMixing.isTopologicallyTransitive [IsDirectedOrder τ]
    (h : ϕ.IsTopologicallyMixing) : ϕ.IsTopologicallyTransitive :=
  isTopologicallyTransitive_iff.2 fun _ _ hU hU₀ hV hV₀ ↦ (h hU hU₀ hV hV₀).exists

/-- **Factors.** Topological mixing passes from a flow to its factors. -/
theorem IsTopologicallyMixing.of_isSemiconjugacy {e : X → Y} (he : IsSemiconjugacy e ϕ ψ)
    (h : ϕ.IsTopologicallyMixing) : ψ.IsTopologicallyMixing := by
  intro U V hU hU₀ hV hV₀
  filter_upwards [h (hU.preimage he.cont) (hU₀.preimage he.surj) (hV.preimage he.cont)
    (hV₀.preimage he.surj)] with t ⟨_, ⟨x, hx, rfl⟩, hxV⟩
  exact ⟨e (ϕ t x), ⟨e x, hx, (he.semiconj t x).symm⟩, hxV⟩

end Monoid

section Real

variable {ϕ : Flow ℝ X}

/-- **Time-`t` maps of a mixing flow.** For `t > 0` the time-`t` map of a topologically mixing
real flow is topologically mixing. -/
theorem IsTopologicallyMixing.isTopologicallyMixing_apply (h : ϕ.IsTopologicallyMixing) {t : ℝ}
    (ht : 0 < t) : TauCeti.IsTopologicallyMixing (ϕ t) := by
  refine TauCeti.isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * t) atTop atTop :=
    Tendsto.atTop_mul_const ht tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (h hU hU₀ hV hV₀)] with n hn
  rwa [← ϕ.map_nsmul, nsmul_eq_mul]

/-- For an offset `r` and a point `v` of an open set `V`, a neighbourhood of `r` and a nonempty
open set flowing into `V` at every time of that neighbourhood. -/
private theorem exists_nhds_isOpen_mapsTo {V : Set X} (hV : IsOpen V) {v : X} (hv : v ∈ V)
    (r : ℝ) : ∃ I ∈ 𝓝 r, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ ∀ s ∈ I, ∀ w ∈ W, ϕ s w ∈ V := by
  have hc : ContinuousAt (fun p : ℝ × X ↦ ϕ p.1 p.2) (r, ϕ (-r) v) :=
    (ϕ.continuous continuous_fst continuous_snd).continuousAt
  have hmem : (fun p : ℝ × X ↦ ϕ p.1 p.2) ⁻¹' V ∈ 𝓝 (r, ϕ (-r) v) := by
    refine hc.preimage_mem_nhds (hV.mem_nhds ?_)
    rwa [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply]
  obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨W', hW'W, hW'o, hW'mem⟩ := mem_nhds_iff.1 hW
  exact ⟨I, hI, W', hW'o, ⟨_, hW'mem⟩, fun s hs w hw ↦ hIW (mk_mem_prod hs (hW'W hw))⟩

/-- **Mixing from one time-`t` map.** If the time-`t` map of a real flow is topologically mixing
for some `t > 0`, then so is the flow. -/
theorem isTopologicallyMixing_of_apply {t : ℝ} (ht : 0 < t)
    (h : TauCeti.IsTopologicallyMixing (ϕ t)) : ϕ.IsTopologicallyMixing := by
  intro U V hU hU₀ hV ⟨v, hv⟩
  choose I hI W hWo hW₀ hIW using exists_nhds_isOpen_mapsTo (ϕ := ϕ) hV hv
  obtain ⟨F, -, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).elim_nhds_subcover I
    fun r _ ↦ hI r
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| (eventually_all_finset F).2 fun r _ ↦
    TauCeti.isTopologicallyMixing_iff.1 h hU hU₀ (hWo r) (hW₀ r)
  filter_upwards [eventually_ge_atTop ((N : ℝ) * t)] with s hs
  have hs₀ : 0 ≤ s / t :=
    div_nonneg ((mul_nonneg (Nat.cast_nonneg N) ht.le).trans hs) ht.le
  set n := ⌊s / t⌋₊
  have hNn : N ≤ n := Nat.le_floor ((le_div_iff₀ ht).2 hs)
  have hoff : s - n * t ∈ Icc 0 t := by
    refine ⟨sub_nonneg.2 ((le_div_iff₀ ht).1 (Nat.floor_le hs₀)), ?_⟩
    have := (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one (s / t))
    linarith
  obtain ⟨r, hrF, hr⟩ := mem_iUnion₂.1 (hcover hoff)
  obtain ⟨_, ⟨x, hx, rfl⟩, hxW⟩ := hN n hNn r hrF
  refine ⟨ϕ s x, ⟨x, hx, rfl⟩, ?_⟩
  have hsplit : ϕ s x = ϕ (s - n * t) ((ϕ t)^[n] x) := by
    rw [← ϕ.map_nsmul, nsmul_eq_mul, ← ϕ.map_add, sub_add_cancel]
  rw [hsplit]
  exact hIW r _ hr _ hxW

/-- A real flow is topologically mixing if and only if its time-`t` map is, for any `t > 0`. -/
theorem isTopologicallyMixing_iff_apply {t : ℝ} (ht : 0 < t) :
    ϕ.IsTopologicallyMixing ↔ TauCeti.IsTopologicallyMixing (ϕ t) :=
  ⟨fun h ↦ h.isTopologicallyMixing_apply ht, isTopologicallyMixing_of_apply ht⟩

end Real

end Flow

namespace Homeomorph

variable {τ X Y : Type*} [TopologicalSpace τ] [TopologicalSpace X] [TopologicalSpace Y]
  [AddMonoid τ] [Preorder τ]

/-- **Conjugacy invariance.** A flow is topologically mixing if and only if its transport along a
homeomorphism is. -/
theorem isTopologicallyMixing_conjFlow_iff (e : X ≃ₜ Y) {ϕ : Flow τ X} :
    (e.conjFlow ϕ).IsTopologicallyMixing ↔ ϕ.IsTopologicallyMixing := by
  refine ⟨fun h ↦ h.of_isSemiconjugacy ⟨e.symm.continuous, e.symm.surjective, fun t y ↦ ?_⟩,
    fun h ↦ h.of_isSemiconjugacy (e.isSemiconjugacy_conjFlow ϕ)⟩
  simp

end Homeomorph
