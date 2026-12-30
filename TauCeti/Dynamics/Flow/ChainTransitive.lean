/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.PseudoOrbit.Chain.Transitive
import TauCeti.Algebra.Order.Group.DimensionGroup.OrderUnit
import TauCeti.Dynamics.OmegaLimit

/-!
# Internally chain transitive sets of flows

A set `A` is internally chain transitive for a flow `φ` if any two of its points are joined, for
every entourage `V` and every time `T`, by a finite sequence of points of `A` in which `φ t` carries
each point `V`-close to the next one for some `t ≥ T` (`TauCeti.IsInternallyChainTransitive`). The
main theorem of this file is that the ω-limit set of a point whose forward orbit eventually stays in
a compact set is internally chain transitive. This excludes compact connected invariant sets on
which the flow has a preferred direction, such as a segment that joins two fixed points of a flow on
the line and all of whose other points move the same way: no chain leads back along it.

The times are the elements of a linearly ordered Archimedean additive monoid in which a larger time
is a smaller one plus a further time, such as `ℝ`, the times `AddSubmonoid.nonneg ℝ` of a semiflow,
or `ℕ` for the iterates of a continuous map. For the main theorem the closed intervals of times must
also be compact, as they are in these examples but not in `ℚ`. No separation axiom is needed.

## Main results

* `Flow.isInternallyChainTransitive_omegaLimit`: **ω-limit sets are internally chain transitive.**
* `Continuous.isInternallyChainTransitive_omegaLimit_iterate`: the same for the iterates of a
  continuous map.
* `Flow.isInternallyChainTransitive_restrictNonneg_iff`: a flow and its restriction to nonnegative
  times have the same internally chain transitive sets.
* `Flow.isInternallyChainTransitive_orbit_of_apply_eq_self`: a periodic orbit is internally chain
  transitive.

## References

* H. L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs 41, American Mathematical Society,
  1995.
* M. W. Hirsch, H. L. Smith and X.-Q. Zhao, *Chain transitivity, attractivity, and strong repellors
  for semidynamical systems*, J. Dynam. Differential Equations 13 (2001), 107–131.
-/

public section

open Filter Set Topology TauCeti
open scoped Uniformity omegaLimit

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [UniformSpace X]

/-- A flow and its restriction to nonnegative times have the same internally chain transitive sets:
chains with arbitrarily large times may be taken to have nonnegative times. -/
@[simp]
theorem isInternallyChainTransitive_restrictNonneg_iff [AddMonoid τ] [Preorder τ] [AddLeftMono τ]
    [IsDirectedOrder τ] (φ : Flow τ X) {A : Set X} :
    IsInternallyChainTransitive φ.restrictNonneg A ↔ IsInternallyChainTransitive φ A := by
  simp only [TauCeti.isInternallyChainTransitive_iff]
  refine ⟨fun H a ha b hb V hV T ↦ ?_, fun H a ha b hb V hV T ↦ ?_⟩
  · obtain ⟨S, hTS, hS⟩ := exists_ge_ge T 0
    exact (H a ha b hb V hV ⟨S, hS⟩).map (f := id) fun _ hc _ hd t ht h ↦
      .single hc hd (hTS.trans ht) (by rwa [restrictNonneg, restrictAddSubmonoid_apply] at h)
  · exact (H a ha b hb V hV T).map (f := id) fun _ hc _ hd t ht h ↦
      .single hc hd (t := ⟨t, T.property.trans ht⟩) ht
        (by rwa [restrictNonneg, restrictAddSubmonoid_apply])

section Archimedean

variable [AddCommMonoid τ] [LinearOrder τ] [IsOrderedCancelAddMonoid τ] [ExistsAddOfLE τ]
  [Archimedean τ]

/-- **A periodic orbit is internally chain transitive.** One can flow from each point of the orbit
to any other one in a single step whose time is as large as one likes. -/
theorem isInternallyChainTransitive_orbit_of_apply_eq_self (φ : Flow τ X) {x : X} {P : τ}
    (hP : 0 < P) (hx : φ P x = x) : IsInternallyChainTransitive φ (orbit φ x) := by
  rw [TauCeti.isInternallyChainTransitive_iff]
  intro a ha b hb V hV T
  obtain ⟨s, rfl⟩ := φ.mem_orbit_iff.1 ha
  obtain ⟨r, rfl⟩ := φ.mem_orbit_iff.1 hb
  -- Find a time `t` with `φ t x = x` and `r + t = T + d + s` for some `d ≥ 0`.
  obtain ⟨c, hc⟩ := exists_add_of_le (le_max_right (T + s) r)
  obtain ⟨t, ht, htx⟩ :=
    (frequently_apply_eq_self_of_apply_eq_self hP hx).forall_exists_of_atTop c
  obtain ⟨d, hd, hd'⟩ := exists_nonneg_add_of_le
    ((le_max_left (T + s) r).trans (hc.trans_le (by gcongr) : _ ≤ r + t))
  refine .single ha hb (le_add_of_nonneg_right hd) ?_
  rw [← φ.map_add, add_right_comm, hd', φ.map_add, htx]
  exact refl_mem_uniformity hV

/-- **ω-limit sets are internally chain transitive.** If the orbit of `x` eventually stays in a
compact set, then any two points of its ω-limit set are joined, for every entourage `V` and every
time `T`, by a finite sequence of points of the ω-limit set in which `φ t` carries each point
`V`-close to the next one for some `t ≥ T`. The space need not be Hausdorff, and the times may be
those of a flow, a semiflow or the iterates of a map, as long as closed intervals of times are
compact. -/
theorem isInternallyChainTransitive_omegaLimit [CompactIccSpace τ] (φ : Flow τ X) {x : X}
    {K : Set X} (hK : IsCompact K) (hx : ∀ᶠ t in atTop, φ t x ∈ K) :
    IsInternallyChainTransitive φ (ω atTop φ {x}) := by
  rw [TauCeti.isInternallyChainTransitive_iff]
  intro a ha b hb V hV T
  obtain ⟨S, hTS, hSu⟩ := exists_ge_isNatOrderUnit T
  have hS : 0 ≤ S := hSu.nonneg
  obtain ⟨W, hW, hWs, hWV⟩ := comp_symm_mem_uniformity_sets hV
  -- Points near the orbit in `K` follow it `W`-closely for all times between `S` and `S + S`.
  obtain ⟨W', hW', hφ⟩ := φ.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact
    (isCompact_Icc (a := S) (b := S + S)) hK hW
  have hU : W ∩ W' ∈ 𝓤 X := inter_mem hW hW'
  -- From some time `t₀` on, the orbit is in `K` and near its ω-limit set.
  have hnear : {z | ∃ y ∈ ω atTop φ {x}, (z, y) ∈ W ∩ W'} ∈ 𝓝ˢ (ω atTop φ {x}) :=
    mem_nhdsSet_iff_forall.2 fun y hy ↦
      mem_of_superset (SetRel.ball_mem_nhds y hU) fun z hz ↦ ⟨y, hy, hz⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hx.and (hK.tendsto_nhdsSet_of_mapClusterPt hx
    (fun y _ ↦ (mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).2) hnear))
  -- A point near `φ s x` flows in a single step to a point near `φ (d + s) x`.
  have hstep {s d : τ} {y z : X} (hs : t₀ ≤ s) (hy : y ∈ ω atTop φ {x})
      (hz : z ∈ ω atTop φ {x}) (hsy : (φ s x, y) ∈ W ∩ W') (hdz : (φ (d + s) x, z) ∈ W ∩ W')
      (hSd : S ≤ d) (hdS : d ≤ S + S) : TimedChain φ (ω atTop φ {x}) V T y z := by
    refine .single hy hz (hTS.trans hSd) (hWV ⟨φ (d + s) x, SetRel.symm W ?_, hdz.1⟩)
    rw [φ.map_add]
    exact hφ _ (ht₀ s hs).1 y hsy.2 d ⟨hSd, hdS⟩
  -- Steps of length `S` along the orbit, followed by one of length at most `S + S`, reach `b`.
  have key (n : ℕ) : ∀ {s d : τ} {y : X}, t₀ ≤ s → y ∈ ω atTop φ {x} → (φ s x, y) ∈ W ∩ W' →
      (φ (d + s) x, b) ∈ W ∩ W' → S ≤ d → d ≤ n • S →
        TimedChain φ (ω atTop φ {x}) V T y b := by
    induction n with
    | zero =>
      intro s d y hs hy hsy hdb hSd hdn
      exact hstep hs hy hb hsy hdb hSd
        ((hdn.trans_eq (zero_nsmul S)).trans (add_nonneg hS hS))
    | succ n ih =>
      intro s d y hs hy hsy hdb hSd hdn
      obtain hdS | hdS := le_total d (S + S)
      · exact hstep hs hy hb hsy hdb hSd hdS
      obtain ⟨c, hc, rfl⟩ := exists_nonneg_add_of_le hdS
      have hs' : t₀ ≤ S + s := le_add_of_nonneg_of_le hS hs
      obtain ⟨-, z, hz, hsz⟩ := ht₀ (S + s) hs'
      refine (hstep hs hy hz hsy hsz le_rfl (le_add_of_nonneg_left hS)).trans
        (ih (d := S + c) hs' hz hsz ?_ (le_add_of_nonneg_right hc) ?_)
      · rwa [← add_assoc, add_right_comm S c S]
      · rwa [succ_nsmul', add_assoc, add_le_add_iff_left] at hdn
  -- The orbit is near `a` at some time `s ≥ t₀`, and near `b` at some time `S + c + s`.
  obtain ⟨s, hs, hsa⟩ := exists_ge_mem_of_mem_omegaLimit ha (SetRel.ball_mem_nhds a hU) t₀
  obtain ⟨r, hr, hrb⟩ := exists_ge_mem_of_mem_omegaLimit hb (SetRel.ball_mem_nhds b hU) (s + S)
  obtain ⟨c, hc, rfl⟩ := exists_nonneg_add_of_le hr
  obtain ⟨n, hn⟩ := hSu.exists_le_nsmul (S + c)
  refine key n (d := S + c) hs ha hsa ?_ (le_add_of_nonneg_right hc) hn
  rwa [add_comm, ← add_assoc]

end Archimedean

end Flow

/-- **ω-limit sets of a continuous map are internally chain transitive.** If the iterates of `x`
under a continuous map `g` eventually stay in a compact set, then the ω-limit set of `x` is
internally chain transitive for the iterates of `g`. -/
theorem Continuous.isInternallyChainTransitive_omegaLimit_iterate {X : Type*} [UniformSpace X]
    {g : X → X} (hg : Continuous g) {x : X} {K : Set X} (hK : IsCompact K)
    (hx : ∀ᶠ n in atTop, g^[n] x ∈ K) :
    IsInternallyChainTransitive (fun n ↦ g^[n]) (ω atTop (fun n ↦ g^[n]) {x}) := by
  have h : ⇑(Flow.fromIter hg) = fun n ↦ g^[n] := funext₂ (Flow.fromIter_apply hg)
  rw [← h]
  exact (Flow.fromIter hg).isInternallyChainTransitive_omegaLimit hK
    (by simpa only [Flow.fromIter_apply] using hx)
