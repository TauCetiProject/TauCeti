/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.LocalProduct

/-!
# Hölder potentials of hyperbolic homeomorphisms have the Bowen property

Let `f` be a homeomorphism with hyperbolic local product structure (Bowen's axioms (A2) and (A3),
`Homeomorph.HasHyperbolicLocalProductStructure`). Two orbit segments of `f` of length `n` that stay
close to each other are exponentially close away from both ends: the bracket `z = [x, y]` of their
initial points follows the orbit of `x` with an error decaying in forward time, and the orbit of
`y` with an error decaying in backward time from the end of the segment. Hence the Birkhoff sums of
a Hölder potential along the two segments differ by a constant independent of `n`: every Hölder
potential has the Bowen property (`TauCeti.HasBowenProperty`), the regularity hypothesis of Bowen's
uniqueness criterion for equilibrium states.

No compactness is needed: only the two axioms are used.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_forall_iterate_mem_localUnstableSet`: at
  every scale `δ > 0`, close orbit segments of `x` and `y` have a common bracket: a point
  `z ∈ W^s_δ(x)` with `f^[j] z ∈ W^u_δ(f^[j] y)` for every time `j` of the segment.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_geometric_tracking`: the exponential
  estimates for this point `z`.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_dist_iterate_le_pow_min`: close orbit
  segments are exponentially close away from both ends.
* `Homeomorph.HasHyperbolicLocalProductStructure.hasBowenProperty`: Hölder potentials have the
  Bowen property.

## References

* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer (1975), Chapter 1.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §2.4.
-/

public section

open Function Set TauCeti
open scoped NNReal

namespace Homeomorph.HasHyperbolicLocalProductStructure

variable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}

/-- **One bracket for a whole orbit segment.** For every `δ > 0` there is `ε > 0` such that, if the
orbits of `x` and `y` stay `ε`-close at the times `0, …, n - 1`, then some `z ∈ W^s_δ(x)` has
`f^[j] z ∈ W^u_δ(f^[j] y)` at all these times. In terms of the bracket, `z = [x, y]` satisfies
`f^[j] z = [f^[j] x, f^[j] y]`. -/
theorem exists_forall_iterate_mem_localUnstableSet (hf : f.HasHyperbolicLocalProductStructure)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
      ∃ z ∈ localStableSet f x δ, ∀ j < n, f^[j] z ∈ f.localUnstableSet (f^[j] y) δ := by
  obtain ⟨e, he, hprod⟩ := hf.inter_nonempty (δ / 2) (half_pos hδ)
  refine ⟨min (e / 2) (δ / 2), lt_min (half_pos he) (half_pos hδ), fun n x y hxy ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨x, mem_localStableSet_self hδ.le, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  obtain ⟨z, hzs, hzu⟩ := hprod (((hxy 0 hn).trans (min_le_left _ _)).trans_lt (half_lt_self he))
  refine ⟨z, localStableSet_mono (half_le_self hδ.le) hzs, fun j ↦ ?_⟩
  induction j with
  | zero => exact fun _ ↦ localUnstableSet_mono (half_le_self hδ.le) hzu
  | succ j ih =>
    intro hj
    simp only [iterate_succ_apply'] at ih ⊢
    refine apply_mem_localUnstableSet (ih (by omega)) ?_
    simp only [← iterate_succ_apply' (⇑f)]
    calc dist (f^[j + 1] y) (f^[j + 1] z)
        ≤ dist (f^[j + 1] x) (f^[j + 1] y) + dist (f^[j + 1] x) (f^[j + 1] z) :=
          dist_triangle_left _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add ((hxy _ hj).trans (min_le_right _ _))
          (mem_localStableSet_iff.1 hzs _)
      _ = δ := add_halves δ

/-- **Exponential tracking.** For a homeomorphism with hyperbolic local product structure there are
`ε > 0`, `B ≥ 0` and `0 < r < 1` such that, if the orbits of `x` and `y` stay `ε`-close at the times
`0, …, n - 1`, then the orbit of some point `z` follows that of `x` within `B * r ^ j` and that of
`y` within `B * r ^ (n - 1 - j)` at these times `j`. -/
theorem exists_geometric_tracking (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
        ∃ z, (∀ j < n, dist (f^[j] x) (f^[j] z) ≤ B * r ^ j) ∧
          ∀ j < n, dist (f^[j] z) (f^[j] y) ≤ B * r ^ (n - 1 - j) := by
  obtain ⟨δ, hδ, r, hr, c, hc, hs, hu⟩ := hf.contraction
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hr₀ : 0 ≤ r := hr.1.le
  obtain ⟨ε, hε, h⟩ := hf.exists_forall_iterate_mem_localUnstableSet hδ
  refine ⟨ε, hε, c * δ, mul_nonneg hc₀ hδ.le, r, hr, fun n x y hxy ↦ ?_⟩
  obtain ⟨z, hzs, hzu⟩ := h n hxy
  refine ⟨z, fun j _ ↦ ?_, fun j hj ↦ ?_⟩
  · calc dist (f^[j] x) (f^[j] z) ≤ c * r ^ j * dist x z := hs hzs j
      _ ≤ c * r ^ j * δ := by gcongr; exact dist_le_of_mem_localStableSet hzs
      _ = c * δ * r ^ j := by ring
  · -- pull the points back from the last time `n - 1` of the segment
    have hback (w : X) : f.symm^[n - 1 - j] (f^[n - 1] w) = f^[j] w := by
      obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + j := ⟨n - 1 - j, by omega⟩
      rw [hm, Nat.add_sub_cancel, iterate_add_apply]
      exact LeftInverse.iterate f.symm_apply_apply m _
    have hlast := hzu (n - 1) (by omega)
    calc dist (f^[j] z) (f^[j] y)
        = dist (f.symm^[n - 1 - j] (f^[n - 1] y)) (f.symm^[n - 1 - j] (f^[n - 1] z)) := by
          rw [hback, hback, dist_comm]
      _ ≤ c * r ^ (n - 1 - j) * dist (f^[n - 1] y) (f^[n - 1] z) := hu hlast _
      _ ≤ c * r ^ (n - 1 - j) * δ := by gcongr; exact dist_le_of_mem_localUnstableSet hlast
      _ = c * δ * r ^ (n - 1 - j) := by ring

/-- For a homeomorphism with hyperbolic local product structure, orbit segments of length `n` that
stay close to each other are exponentially close away from both ends: their distance at the time
`j` is at most `B * r ^ min j (n - 1 - j)`. -/
theorem exists_dist_iterate_le_pow_min (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ (n : ℕ) ⦃x y : X⦄, (∀ j < n, dist (f^[j] x) (f^[j] y) ≤ ε) →
        ∀ j < n, dist (f^[j] x) (f^[j] y) ≤ B * r ^ min j (n - 1 - j) := by
  obtain ⟨ε, hε, B, hB, r, hr, h⟩ := hf.exists_geometric_tracking
  refine ⟨ε, hε, 2 * B, by positivity, r, hr, fun n x y hxy j hj ↦ ?_⟩
  obtain ⟨z, hx, hy⟩ := h n hxy
  have hpow {k : ℕ} (hk : min j (n - 1 - j) ≤ k) : B * r ^ k ≤ B * r ^ min j (n - 1 - j) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1.le hr.2.le hk) hB
  calc dist (f^[j] x) (f^[j] y)
      ≤ dist (f^[j] x) (f^[j] z) + dist (f^[j] z) (f^[j] y) := dist_triangle _ _ _
    _ ≤ B * r ^ min j (n - 1 - j) + B * r ^ min j (n - 1 - j) :=
        add_le_add ((hx j hj).trans (hpow (min_le_left _ _)))
          ((hy j hj).trans (hpow (min_le_right _ _)))
    _ = 2 * B * r ^ min j (n - 1 - j) := by ring

/-- **Hölder potentials have the Bowen property.** For a homeomorphism `f` with hyperbolic local
product structure and a potential `φ` that is Hölder with a positive exponent, the Birkhoff sums of
`φ` along two orbit segments that stay close differ by a bounded amount, independent of the length
of the segments. -/
theorem hasBowenProperty (hf : f.HasHyperbolicLocalProductStructure) {φ : X → ℝ} {C θ : ℝ≥0}
    (hφ : HolderWith C θ φ) (hθ : 0 < θ) : HasBowenProperty f φ := by
  obtain ⟨ε, hε, B, hB, r, hr, h⟩ := hf.exists_geometric_tracking
  exact hφ.hasBowenProperty_of_geometric_tracking (NNReal.coe_pos.2 hθ) hB hr.1.le hr.2 hε h

end Homeomorph.HasHyperbolicLocalProductStructure
