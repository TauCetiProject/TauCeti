/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Dynamics.TopologicalMixing
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Mixing from dense unstable sets of periodic points

The unstable set of a periodic point `p` of a homeomorphism `f` consists of the points `y` with
`dist (f⁻ⁿ y) (f⁻ⁿ p) → 0`. If the periodic points are dense and all their unstable sets are dense,
which is Bowen's *C-density*, then `f` is topologically mixing: the iterates of a small open set
around `p` contain larger and larger parts of its unstable set.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Section 2: C-density.
-/

public section

open Filter Function Set TauCeti
open scoped Topology

namespace Homeomorph

/-- If the periodic points of `f` are dense, and the unstable set of every periodic point is dense,
then `f` is topologically mixing. The second condition is Bowen's *C-density*. -/
theorem isTopologicallyMixing_of_dense_unstable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hd : Dense (periodicPts f))
    (hu : ∀ p ∈ periodicPts f,
      Dense {y | Tendsto (fun n ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0)}) :
    IsTopologicallyMixing f := by
  refine isTopologicallyMixing_iff.2 fun U V hU hUne hV hVne ↦ ?_
  obtain ⟨p, hpU, hp⟩ := hd.inter_open_nonempty U hU hUne
  obtain ⟨Q, hQ, hpQ⟩ := hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  -- for each residue `j` mod `Q`, a point of the unstable set of `p` that `f^[j]` maps into `V`
  have hy (j : ℕ) : ∃ y, Tendsto (fun n ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0) ∧
      f^[j] y ∈ V := by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨y, hyV, hy⟩ := (hu p ⟨Q, hQ, hpQ⟩).inter_open_nonempty (f^[j] ⁻¹' V)
      (hV.preimage (f.continuous.iterate j)) ⟨f.symm^[j] v, by
        rwa [mem_preimage, LeftInverse.iterate f.apply_symm_apply j v]⟩
    exact ⟨y, hy, hyV⟩
  choose y hy hyV using hy
  have hpQ' : IsPeriodicPt f.symm Q p := by
    have h := LeftInverse.iterate f.symm_apply_apply Q p
    rwa [hpQ.eq] at h
  have hlarge : ∀ᶠ n in atTop, ∀ j ∈ Finset.range Q,
      dist (f.symm^[n] (y j)) (f.symm^[n] p) < r :=
    (Finset.eventually_all _).2 fun j _ ↦ (hy j).eventually_lt_const hr
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hlarge
  refine eventually_atTop.2 ⟨n₀ + Q, fun n hn ↦ ?_⟩
  have hj := Nat.mod_lt n hQ
  have hdiv : n % Q + Q * (n / Q) = n := Nat.mod_add_div n Q
  refine ⟨f^[n] (f.symm^[Q * (n / Q)] (y (n % Q))), ⟨_, hball ?_, rfl⟩, ?_⟩
  · have h := hn₀ (Q * (n / Q)) (by omega) (n % Q) (Finset.mem_range.2 hj)
    rwa [(hpQ'.mul_const (n / Q)).eq] at h
  · rw [← hdiv, iterate_add_apply, hdiv,
      LeftInverse.iterate f.apply_symm_apply (Q * (n / Q)) _]
    exact hyV _

end Homeomorph
