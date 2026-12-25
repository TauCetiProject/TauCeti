/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic

/-!
# Free motion of hard spheres near a contact

Let two spheres of diameter `ε` be in contact in a configuration `W`, with positive normal relative
velocity. In the free motion of `W` they separate just after time `0` and overlap just before it.
Hence the free motion of a weakly separated configuration whose contacts are all outgoing is
strictly separated just after time `0`. Nothing is assumed on `ε`: a nonzero normal velocity at a
contact forces `ε` to be positive and below the injectivity radius.

## Main results

* `TauCeti.HardSphere.eventually_lt_dist_freeFlow` and
  `TauCeti.HardSphere.eventually_dist_freeFlow_lt`: an outgoing pair separates just after time `0`
  and overlaps just before it.
* `TauCeti.HardSphere.eventually_freeFlow_mem_openHardCoreSet`: the free motion of a configuration
  whose contacts are outgoing is strictly separated just after time `0`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {W : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- Near time `0`, the distance of two spheres in contact with nonzero normal velocity is the norm
of a uniform motion `a + t u` with `‖a‖ = ε`, and `⟪u, a⟫` has the sign of the normal velocity. -/
private theorem exists_dist_freeFlow_eq {i j : Fin N} (hij : s(i, j) ∈ contactPairs ε W)
    (hv : normalVelocity d ε W i j ≠ 0) : ∃ a u : EuclideanSpace ℝ (Fin d), 0 < ε ∧ ‖a‖ = ε ∧
      normalVelocity d ε W i j = ε⁻¹ * ⟪u, a⟫ ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), dist (freeFlow d X N t W i).1 (freeFlow d X N t W j).1 = ‖a + t • u‖ := by
  have hdist := (mk_mem_contactPairs.1 hij).2
  have hn : normalVelocity d ε W i j =
      ε⁻¹ * ⟪(W i).2 - (W j).2, shortLift ((W i).1 - (W j).1)⟫ := by
    rw [normalVelocity_def, contactNormal_def, inner_smul_right]
  have hr : ‖(W i).1 - (W j).1‖ₑ < radius d X := by
    by_contra h
    exact hv (by rw [hn, shortLift_eq_zero_of_radius_le (not_lt.1 h), inner_zero_right, mul_zero])
  have hε : 0 < ε := by
    refine (hdist ▸ dist_nonneg).lt_of_ne' fun h ↦ hv ?_
    rw [hn, h, inv_zero, zero_mul]
  have ha : ‖shortLift (d := d) ((W i).1 - (W j).1)‖ = ε := by
    rw [norm_shortLift hr, ← dist_eq_norm, hdist]
  refine ⟨shortLift ((W i).1 - (W j).1), (W i).2 - (W j).2, hε, ha, hn, ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦
      ‖shortLift ((W i).1 - (W j).1) + t • ((W i).2 - (W j).2)‖ₑ) (𝓝 0)
      (𝓝 ‖(W i).1 - (W j).1‖ₑ) := by
    have h : ContinuousAt (fun t : ℝ ↦
        ‖shortLift ((W i).1 - (W j).1) + t • ((W i).2 - (W j).2)‖ₑ) 0 := by fun_prop
    simpa [ContinuousAt, eNorm_eq_iff_norm_eq.2 (norm_shortLift hr)] using h
  filter_upwards [hlim.eventually_lt_const hr] with t ht
  rw [← norm_cover_eq (X := X) (by rwa [ofReal_norm]), map_add, cover_shortLift hr, dist_eq_norm,
    freeFlow_apply, freeFlow_apply, smul_sub, map_sub, add_sub_add_comm]

/-- An outgoing pair in contact separates just after time `0`. -/
theorem eventually_lt_dist_freeFlow {i j : Fin N} (hij : s(i, j) ∈ contactPairs ε W)
    (hv : 0 < normalVelocity d ε W i j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ε < dist (freeFlow d X N t W i).1 (freeFlow d X N t W j).1 := by
  obtain ⟨a, u, hε, ha, hn, h⟩ := exists_dist_freeFlow_eq hij hv.ne'
  have hau : 0 < ⟪u, a⟫ := pos_of_mul_pos_right (hn ▸ hv) (inv_nonneg.2 hε.le)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht (h0 : 0 < t)
  rw [ht, ← ha]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul]
  nlinarith [mul_pos h0 hau, sq_nonneg (‖t‖ * ‖u‖)]

/-- An outgoing pair in contact overlaps just before time `0`. -/
theorem eventually_dist_freeFlow_lt {i j : Fin N} (hij : s(i, j) ∈ contactPairs ε W)
    (hv : 0 < normalVelocity d ε W i j) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), dist (freeFlow d X N t W i).1 (freeFlow d X N t W j).1 < ε := by
  obtain ⟨a, u, hε, ha, hn, h⟩ := exists_dist_freeFlow_eq hij hv.ne'
  have hau : 0 < ⟪u, a⟫ := pos_of_mul_pos_right (hn ▸ hv) (inv_nonneg.2 hε.le)
  have hlim : ∀ᶠ t : ℝ in 𝓝 0, 0 < 2 * ⟪u, a⟫ + t * ‖u‖ ^ 2 := by
    have h : ContinuousAt (fun t : ℝ ↦ 2 * ⟪u, a⟫ + t * ‖u‖ ^ 2) 0 := by fun_prop
    exact h.tendsto.eventually_const_lt (by simpa using hau)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, mem_nhdsWithin_of_mem_nhds hlim,
    self_mem_nhdsWithin] with t ht hpos (h0 : t < 0)
  rw [ht, ← ha]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  nlinarith [mul_pos_of_neg_of_neg h0 (neg_neg_of_pos hpos)]

/-- **Separation after outgoing contacts**: if all contact pairs of a weakly separated configuration
are outgoing, its free motion is strictly separated just after time `0`. -/
theorem eventually_freeFlow_mem_openHardCoreSet (hW : W ∈ hardCoreSet ε N)
    (hout : ∀ i j, s(i, j) ∈ contactPairs ε W → 0 < normalVelocity d ε W i j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), freeFlow d X N t W ∈ openHardCoreSet ε N := by
  suffices h : ∀ i j, i ≠ j → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ε < dist (freeFlow d X N t W i).1 (freeFlow d X N t W j).1 by
    simpa only [mem_openHardCoreSet_iff, Pairwise, eventually_all, eventually_imp_distrib_left]
      using h
  intro i j hij
  rcases ((mem_hardCoreSet_iff.1 hW) hij).eq_or_lt with h | h
  · have hc : s(i, j) ∈ contactPairs ε W := mk_mem_contactPairs.2 ⟨hij, h.symm⟩
    exact eventually_lt_dist_freeFlow hc (hout i j hc)
  · have hc : Continuous fun t ↦ freeFlow d X N t W :=
      (freeFlow d X N).continuous continuous_id continuous_const
    have hd := ((continuous_pi_iff.1 hc i).fst.dist (continuous_pi_iff.1 hc j).fst).tendsto 0
    exact mem_nhdsWithin_of_mem_nhds (hd.eventually_const_lt (by simpa using h))

end TauCeti.HardSphere
