/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.StableSet

/-!
# Global stable sets as unions of local ones

The global stable set `W^s(x)` of a map `T` (`TauCeti.stableSet`) is contained, for every `δ > 0`,
in the increasing union of the sets of points `y` with `T^[n] y ∈ W^s_δ(T^[n] x)`: an orbit
asymptotic to that of `x` ends up `δ`-close to it. If the local stable sets of radius `δ` contract
exponentially with a rate `ρ < 1`, the two sets are equal, and the points of `W^s(x)` approach the
orbit of `x` at every exponential rate above `log ρ`. In particular a homeomorphism with hyperbolic
local product structure (Bowen's axioms (A2) and (A3)) has
`W^s(x) = W^s_{<0}(x) = ⋃ n, f^{-n}(W^s_δ(f^n x))`, and the same for the unstable sets. For a
homeomorphism, the local unstable set of the backward orbit of `x` is the local unstable set of `x`.

## Main results

* `TauCeti.stableSet_subset_iUnion_preimage_localStableSet`: the inclusion, for any map.
* `TauCeti.iUnion_preimage_localStableSet_subset_stableSetRateLT`: the reverse inclusion into
  `W^s_{<c}(x)` for every `c` with `ρ < exp c`, for a map contracting its local stable sets at the
  rate `ρ`.
* `TauCeti.stableSet_eq_iUnion_of_contraction`, `TauCeti.stableSetRateLT_eq_iUnion_of_contraction`:
  the equalities, for a map contracting its local stable sets.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_stableSet_eq` and
  `Homeomorph.HasHyperbolicLocalProductStructure.exists_unstableSet_eq`: the case of a homeomorphism
  with hyperbolic local product structure.
* `Homeomorph.localUnstableSetOfBackwardOrbit_eq`: the local unstable set of the backward orbit
  `n ↦ f.symm^[n] x` of a homeomorphism is `f.localUnstableSet x`.
-/

public section

open Filter Function Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {x : X} {δ : ℝ}

/-- The sets of points `y` with `T^[n] y ∈ W^s_δ(T^[n] x)` increase with `n`. -/
theorem monotone_preimage_localStableSet (T : X → X) (x : X) (δ : ℝ) :
    Monotone fun n : ℕ ↦ T^[n] ⁻¹' localStableSet T (T^[n] x) δ :=
  monotone_nat_of_le_succ fun n y hy ↦ by
    simpa only [mem_preimage, iterate_succ_apply'] using apply_mem_localStableSet hy

/-- For every `δ > 0`, a point of the stable set of `x` has an iterate in the local stable set of
radius `δ` of the corresponding iterate of `x`. -/
theorem stableSet_subset_iUnion_preimage_localStableSet (hδ : 0 < δ) :
    stableSet T x ⊆ ⋃ n : ℕ, T^[n] ⁻¹' localStableSet T (T^[n] x) δ := by
  intro y hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((mem_stableSet_iff.1 hy).eventually_le_const hδ)
  refine mem_iUnion.2 ⟨N, mem_localStableSet_iff.2 fun n ↦ ?_⟩
  rw [← iterate_add_apply, ← iterate_add_apply, dist_comm]
  exact hN _ (Nat.le_add_left N n)

/-- If the local stable sets of radius `δ` contract at the rate `ρ`, a point with an iterate in the
local stable set of an iterate of `x` approaches the orbit of `x` at every rate above `log ρ`. -/
theorem iUnion_preimage_localStableSet_subset_stableSetRateLT {ρ C c : ℝ} (hδ : 0 < δ)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < Real.exp c) (hC : 0 ≤ C)
    (hcon : ∀ ⦃x y : X⦄, y ∈ localStableSet T x δ →
      ∀ n : ℕ, dist (T^[n] x) (T^[n] y) ≤ C * ρ ^ n * dist x y) :
    ⋃ n : ℕ, T^[n] ⁻¹' localStableSet T (T^[n] x) δ ⊆ stableSetRateLT T c x := by
  refine iUnion_subset fun N y hy ↦ ?_
  -- a positive rate `ρ'` between `ρ` and `exp c`, and a positive constant `(C + 1) * δ`
  obtain ⟨ρ', hρρ', hρ'⟩ := exists_between (max_lt hρ (Real.exp_pos c))
  have hρ'₀ : 0 < ρ' := (le_max_right _ _).trans_lt hρρ'
  refine (iterate_mem_stableSetRateLT_iff N).1 (mem_stableSetRateLT_iff_exists.2
    ⟨ρ', ⟨hρ'₀, hρ'⟩, (C + 1) * δ, by positivity, fun n ↦ ?_⟩)
  calc dist (T^[n] (T^[N] y)) (T^[n] (T^[N] x))
      = dist (T^[n] (T^[N] x)) (T^[n] (T^[N] y)) := dist_comm _ _
    _ ≤ C * ρ ^ n * dist (T^[N] x) (T^[N] y) := hcon hy n
    _ ≤ (C + 1) * ρ' ^ n * δ := by
      gcongr
      · linarith
      · exact (le_max_left _ _).trans hρρ'.le
      · exact dist_le_of_mem_localStableSet hy
    _ = (C + 1) * δ * ρ' ^ n := by ring

/-- **Global stable sets from local ones, with a rate.** If the local stable sets of radius `δ` of
`T` contract at the exponential rate `ρ`, then for every `c ≤ 0` with `ρ < exp c` the points
approaching the orbit of `x` at a rate below `c` are those with an iterate in the local stable set
of the corresponding iterate of `x`. -/
theorem stableSetRateLT_eq_iUnion_of_contraction {ρ C c : ℝ} (hδ : 0 < δ) (hρ₀ : 0 ≤ ρ)
    (hρ : ρ < Real.exp c) (hc : c ≤ 0) (hC : 0 ≤ C)
    (hcon : ∀ ⦃x y : X⦄, y ∈ localStableSet T x δ →
      ∀ n : ℕ, dist (T^[n] x) (T^[n] y) ≤ C * ρ ^ n * dist x y) (x : X) :
    stableSetRateLT T c x = ⋃ n : ℕ, T^[n] ⁻¹' localStableSet T (T^[n] x) δ :=
  ((stableSetRateLT_subset_stableSet hc).trans
    (stableSet_subset_iUnion_preimage_localStableSet hδ)).antisymm
      (iUnion_preimage_localStableSet_subset_stableSetRateLT hδ hρ₀ hρ hC hcon)

/-- **Global stable sets from local ones.** If the local stable sets of radius `δ` of `T` contract
at an exponential rate `ρ < 1`, the stable set of `x` consists of the points with an iterate in the
local stable set of the corresponding iterate of `x`. -/
theorem stableSet_eq_iUnion_of_contraction {ρ C : ℝ} (hδ : 0 < δ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hC : 0 ≤ C)
    (hcon : ∀ ⦃x y : X⦄, y ∈ localStableSet T x δ →
      ∀ n : ℕ, dist (T^[n] x) (T^[n] y) ≤ C * ρ ^ n * dist x y) (x : X) :
    stableSet T x = ⋃ n : ℕ, T^[n] ⁻¹' localStableSet T (T^[n] x) δ :=
  (stableSet_subset_iUnion_preimage_localStableSet hδ).antisymm
    ((iUnion_preimage_localStableSet_subset_stableSetRateLT hδ hρ₀ (by simpa using hρ₁) hC
      hcon).trans (stableSetRateLT_subset_stableSet le_rfl))

end TauCeti

namespace Homeomorph.HasHyperbolicLocalProductStructure

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}

/-- For a homeomorphism `f` with hyperbolic local product structure there is a scale `δ > 0` such
that the stable set of every point `x` is its exponential stable set and the increasing union of the
sets `f^{-n}(W^s_δ(f^n x))`. For an explicit scale, see
`TauCeti.stableSet_eq_iUnion_of_contraction`. -/
theorem exists_stableSet_eq (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ δ > (0 : ℝ), ∀ x, stableSet f x = stableSetRateLT f 0 x ∧
      stableSet f x = ⋃ n : ℕ, f^[n] ⁻¹' localStableSet f (f^[n] x) δ := by
  obtain ⟨δ, hδ, ρ, ⟨hρ₀, hρ₁⟩, C, hC, hs, -⟩ := hf.contraction
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨δ, hδ, fun x ↦ ?_⟩
  have h := stableSet_eq_iUnion_of_contraction hδ hρ₀.le hρ₁ hC₀ hs x
  exact ⟨h.trans (stableSetRateLT_eq_iUnion_of_contraction hδ hρ₀.le (by simpa using hρ₁) le_rfl
    hC₀ hs x).symm, h⟩

/-- For a homeomorphism `f` with hyperbolic local product structure there is a scale `δ > 0` such
that the unstable set of every point `x` is its exponential unstable set and the increasing union of
the sets `f^n(W^u_δ(f^{-n} x))`. -/
theorem exists_unstableSet_eq (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ δ > (0 : ℝ), ∀ x, f.unstableSet x = stableSetRateLT f.symm 0 x ∧
      f.unstableSet x = ⋃ n : ℕ, f.symm^[n] ⁻¹' f.localUnstableSet (f.symm^[n] x) δ := by
  simpa using hf.symm.exists_stableSet_eq

end Homeomorph.HasHyperbolicLocalProductStructure

namespace Homeomorph

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} {x : X} {ε : ℝ}

/-- For a homeomorphism, the local unstable set of the backward orbit of `x` is the local unstable
set of `x`. -/
theorem localUnstableSetOfBackwardOrbit_eq :
    localUnstableSetOfBackwardOrbit f (fun n ↦ f.symm^[n] x) ε = f.localUnstableSet x ε := by
  ext y
  rw [mem_localUnstableSetOfBackwardOrbit_iff, mem_localUnstableSet_iff]
  simp only [dist_comm (f.symm^[_] x)]
  exact exists_mem_naturalExtensionHistories_iff f.symm_apply_apply f.apply_symm_apply

end Homeomorph
