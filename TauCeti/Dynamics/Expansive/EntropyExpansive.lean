/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.LocalProduct
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Dynamics.TopologicalEntropy.Basic
import TauCeti.Dynamics.TopologicalEntropy.Iterate
import TauCeti.Dynamics.TopologicalEntropy.OrbitTracking
import TauCeti.Topology.Homeomorph.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Entropy-expansive maps

A map `T` is *entropy-expansive* at scale `ε` (`TauCeti.IsEntropyExpansive T ε`) when, for every
`x`, the set `localStableSet T x ε` of points whose forward orbit stays within `ε` of that of `x`
has topological entropy `0`. For a continuous map of a compact metric space, this suffices for the
topological entropy to be finite and to be computed at the single scale `ε`.

An expansive homeomorphism is entropy-expansive at every scale up to its expansive constant. The
converse fails: every isometry of a compact space, for instance the identity of `[0, 1]`, is
entropy-expansive at every scale.

## Main definitions

* `TauCeti.IsEntropyExpansive T ε`: entropy-expansiveness at scale `ε`.

## Main results

* `TauCeti.IsEntropyExpansive.coverEntropy_eq_coverEntropyEntourage`,
  `TauCeti.IsEntropyExpansive.coverEntropy_lt_top`: an entropy-expansive map at scale `ε` of a
  compact space has finite entropy, equal to its entropy at the entourage `{p | dist p.1 p.2 ≤ ε}`.
* `Homeomorph.isEntropyExpansive_iff`: for a homeomorphism of a compact space, the forward sets
  can be replaced by the sets of points whose orbit stays within `ε` at all integer times.
* `TauCeti.IsExpansive.isEntropyExpansive`: expansive homeomorphisms are entropy-expansive.
* `TauCeti.IsEntropyExpansive.exists_iterate`: the iterates of an entropy-expansive map are
  entropy-expansive at some scale.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
-/

public section

open Dynamics Function Set
open scoped Uniformity

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {ε ε' : ℝ}

/-- A map `T` is *entropy-expansive* at scale `ε` when, for every `x`, the set of points whose
forward orbit stays within `ε` of that of `x` has topological entropy `0`. -/
def IsEntropyExpansive (T : X → X) (ε : ℝ) : Prop :=
  ∀ x, coverEntropy T (localStableSet T x ε) = 0

/-- The definition of `TauCeti.IsEntropyExpansive`. -/
theorem isEntropyExpansive_def :
    IsEntropyExpansive T ε ↔ ∀ x, coverEntropy T (localStableSet T x ε) = 0 :=
  Iff.rfl

/-- At a scale `ε ≥ 0`, entropy-expansiveness says that the entropies of the sets tracking an
orbit are at most `0`. -/
theorem isEntropyExpansive_iff_le (hε : 0 ≤ ε) :
    IsEntropyExpansive T ε ↔ ∀ x, coverEntropy T (localStableSet T x ε) ≤ 0 :=
  forall_congr' fun x ↦
    ⟨le_of_eq, fun h ↦ h.antisymm (coverEntropy_nonneg T ⟨x, mem_localStableSet_self hε⟩)⟩

/-- Entropy-expansiveness passes to smaller scales. -/
theorem IsEntropyExpansive.mono (h : IsEntropyExpansive T ε) (hε' : 0 ≤ ε') (hle : ε' ≤ ε) :
    IsEntropyExpansive T ε' :=
  (isEntropyExpansive_iff_le hε').2 fun x ↦
    (coverEntropy_monotone T (localStableSet_mono hle)).trans (h x).le

/-- A uniformly continuous map which is entropy-expansive at a positive scale has iterates
`T^[k]`, `k ≥ 1`, which are entropy-expansive at some positive scale. -/
theorem IsEntropyExpansive.exists_iterate (h : IsEntropyExpansive T ε) (hε : 0 < ε)
    (hT : UniformContinuous T) {k : ℕ} (hk : 0 < k) :
    ∃ δ > 0, IsEntropyExpansive T^[k] δ := by
  obtain ⟨δ, hδ, hsub⟩ := exists_localStableSet_iterate_subset hT hk hε
  refine ⟨δ, hδ, (isEntropyExpansive_iff_le hδ.le).2 fun x ↦ ?_⟩
  calc coverEntropy T^[k] (localStableSet T^[k] x δ)
      ≤ coverEntropy T^[k] (localStableSet T x ε) := coverEntropy_monotone _ (hsub x)
    _ ≤ k * coverEntropy T (localStableSet T x ε) := coverEntropy_iterate_le hk.ne' T _
    _ = 0 := by rw [h x, mul_zero]

section Compact

variable [CompactSpace X]

/-- **Entropy of an entropy-expansive map at a single scale** (Bowen). A continuous map of a compact
space which is entropy-expansive at scale `ε > 0` has topological entropy equal to its entropy at
the entourage `{p | dist p.1 p.2 ≤ ε}`, on every set `F`. -/
theorem IsEntropyExpansive.coverEntropy_eq_coverEntropyEntourage (h : IsEntropyExpansive T ε)
    (hT : Continuous T) (hε : 0 < ε) (F : Set X) :
    coverEntropy T F = coverEntropyEntourage T F {p | dist p.1 p.2 ≤ ε} := by
  refine le_antisymm ?_
    (coverEntropyEntourage_le_coverEntropy T F (Metric.uniformity_basis_dist_le.mem_of_mem hε))
  refine (coverEntropy_le_coverEntropyEntourage_add_iSup hT F hε.le).trans ?_
  calc _ ≤ coverEntropyEntourage T F {p | dist p.1 p.2 ≤ ε} + 0 :=
        add_le_add_right (iSup_le fun x ↦ (h x).le) _
    _ = _ := add_zero _

/-- **Entropy-expansive maps have finite entropy** (Bowen). A continuous map of a compact space
which is entropy-expansive at a positive scale has finite topological entropy. -/
theorem IsEntropyExpansive.coverEntropy_lt_top (h : IsEntropyExpansive T ε)
    (hT : Continuous T) (hε : 0 < ε) : coverEntropy T univ < ⊤ := by
  rw [h.coverEntropy_eq_coverEntropyEntourage hT hε]
  exact coverEntropyEntourage_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ _ _)
    (Metric.uniformity_basis_dist_le.mem_of_mem hε)

/-- An isometry of a compact space is entropy-expansive at every scale `ε ≥ 0`. In particular the
identity of a compact interval is entropy-expansive, although it is not expansive. -/
theorem _root_.Isometry.isEntropyExpansive (hT : Isometry T) (hε : 0 ≤ ε) :
    IsEntropyExpansive T ε := fun x ↦
  coverEntropy_eq_zero_of_lipschitzWith_one hT.lipschitzWith
    (isCompact_univ.totallyBounded.subset (subset_univ _)) ⟨x, mem_localStableSet_self hε⟩

/-- For a homeomorphism `f` of a compact space and `ε ≥ 0`, entropy-expansiveness at scale `ε` can
be tested on the sets of points whose orbit stays within `ε` of that of `x` at all integer
times. -/
theorem _root_.Homeomorph.isEntropyExpansive_iff (f : X ≃ₜ X) (hε : 0 ≤ ε) :
    IsEntropyExpansive f ε ↔
      ∀ x, coverEntropy f (localStableSet f x ε ∩ f.localUnstableSet x ε) = 0 := by
  constructor
  · exact fun h x ↦ le_antisymm
      ((coverEntropy_monotone f inter_subset_left).trans (h x).le)
      (coverEntropy_nonneg f
        ⟨x, mem_localStableSet_self hε, Homeomorph.mem_localUnstableSet_self hε⟩)
  · exact fun h ↦ (isEntropyExpansive_iff_le hε).2 fun x ↦
      (f.coverEntropy_localStableSet_le_iSup x ε).trans (iSup_le fun y ↦ (h y).le)

/-- **Expansive homeomorphisms are entropy-expansive** at every scale up to the expansive
constant. -/
theorem IsExpansive.isEntropyExpansive {f : X ≃ₜ X} {δ : ℝ} (h : IsExpansive f.toEquiv δ)
    (hε : 0 ≤ ε) (hεδ : ε ≤ δ) : IsEntropyExpansive f ε := by
  refine (f.isEntropyExpansive_iff hε).2 fun x ↦ ?_
  have : localStableSet f x ε ∩ f.localUnstableSet x ε = {x} := by
    refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2
      ⟨mem_localStableSet_self hε, Homeomorph.mem_localUnstableSet_self hε⟩)
    refine (h.eq_of_forall_dist_le fun n ↦ ?_).symm
    rw [← Homeomorph.coe_zpow]
    exact (Homeomorph.mem_localStableSet_inter_localUnstableSet_iff.1 hy n).trans hεδ
  rw [this, coverEntropy_singleton]

end Compact

end TauCeti
