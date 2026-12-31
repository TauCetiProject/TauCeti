/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Circumcenter
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Powers of parabolic and loxodromic transformations

An element of `PU(1, q)` with a periodic point in the ball has a fixed point there, by taking
the circumcentre of the finite orbit. In the absence of an interior fixed point, passing to
a positive power therefore leaves at most two fixed points on the boundary. Since the original
element fixes at least one of them, it cannot permute them nontrivially.

Thus positive powers preserve the type and boundary fixed points of a parabolic or loxodromic
element. When passing to a finite-index subgroup, a positive power of the parabolic belongs
to the subgroup and witnesses the same cusp.
-/

public section

open Metric MulAction Set

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {n : ℕ}

/-- A positive power fixes a point of the open ball if and only if the element itself does. -/
@[simp]
theorem fixedBy_ball_pow_eq_empty_iff (hn : n ≠ 0) :
    fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) (γ ^ n) = ∅ ↔
      fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅ := by
  constructor
  · intro h
    exact subset_empty_iff.mp ((fixedBy_subset_fixedBy_zpow _ γ (n : ℤ)).trans
      (by simpa only [zpow_natCast] using h.le))
  · intro h
    refine eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    let x : HyperbolicBall 𝕜 q := ⟨w⟩
    have hpow : γ ^ n • x = x := mem_fixedBy.mp (HyperbolicBall.mem_fixedBy_iff.mpr hw)
    have hcard : Nat.card (orbit (Subgroup.zpowers γ) x) ∣ n := by
      rw [natCard_orbit_zpowers]
      exact pow_smul_eq_iff_minimalPeriod_dvd.mp hpow
    have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero hn hcard)
    obtain ⟨c, hc⟩ := HyperbolicBall.exists_forall_smul_eq_of_isBounded_orbit
      (Set.toFinite (orbit (Subgroup.zpowers γ) x)).isBounded
    have hfix : γ • c = c := by
      simpa only [Subgroup.mk_smul] using hc ⟨γ, Subgroup.mem_zpowers γ⟩
    exact eq_empty_iff_forall_notMem.mp h c.toBall
      (HyperbolicBall.mem_fixedBy_iff.mp (mem_fixedBy.mpr hfix))

/-- If there is no interior fixed point, a positive power has precisely the same fixed
points on the sphere. -/
@[simp]
theorem fixedBy_sphere_pow_eq (h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅)
    (hn : n ≠ 0) :
    fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) (γ ^ n) =
      fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ := by
  have hsub : fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ ⊆
      fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) (γ ^ n) := by
    simpa only [zpow_natCast] using fixedBy_subset_fixedBy_zpow
      (α := sphere (0 : EuclideanSpace 𝕜 q) 1) γ (n : ℤ)
  refine Subset.antisymm (fun b hb ↦ ?_) hsub
  obtain ⟨a, ha⟩ := nonempty_fixedBy_sphere h
  have hgb := (smul_mem_of_set_mem_fixedBy
    (fixedBy_mem_fixedBy_of_commute (Commute.refl γ |>.pow_left n))).mpr hb
  by_contra hne
  have hab : a ≠ b := fun he ↦ hne (he ▸ ha)
  have hag : a ≠ γ • b := fun he ↦ hab
    (MulAction.injective γ ((mem_fixedBy.mp ha).trans he))
  have hthree : ({a, b, γ • b} : Set _).encard = 3 :=
    encard_eq_three.mpr ⟨a, b, γ • b, hab, hag, Ne.symm (mt mem_fixedBy.mpr hne), rfl⟩
  have hle := encard_fixedBy_sphere_le_two ((fixedBy_ball_pow_eq_empty_iff hn).mpr h)
  have hbad := (encard_mono (insert_subset (hsub ha) (insert_subset hb
    (singleton_subset_iff.mpr hgb)))).trans hle
  rw [hthree] at hbad
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hbad

/-- Positive powers preserve and reflect parabolicity. -/
@[simp]
theorem isParabolic_pow_iff (hn : n ≠ 0) : IsParabolic (γ ^ n) ↔ IsParabolic γ := by
  rw [isParabolic_iff, isParabolic_iff, fixedBy_ball_pow_eq_empty_iff hn]
  exact and_congr_right fun h ↦ by rw [fixedBy_sphere_pow_eq h hn]

/-- Positive powers preserve and reflect the loxodromic type. -/
@[simp]
theorem isLoxodromic_pow_iff (hn : n ≠ 0) : IsLoxodromic (γ ^ n) ↔ IsLoxodromic γ := by
  rw [isLoxodromic_iff, isLoxodromic_iff, fixedBy_ball_pow_eq_empty_iff hn]
  exact and_congr_right fun h ↦ by rw [fixedBy_sphere_pow_eq h hn]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
