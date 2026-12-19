/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Dynamics.Flow.ConstantVelocity

/-!
# Level slices of the trajectory spaces of the Euclidean quartic

Let `p ≠ q` be critical points of the Euclidean quartic `TauCeti.quarticWellSum` on `ι → ℝ`, with
`q` obtained from `p` by replacing some zero coordinates by `±1`. The time-shift chart
`TauCeti.quarticTrajectoryPoint p q` parametrizes the points of the cube `[-1, 1]^ι` on
trajectories from `p` to `q`, and the flow translates the time shifts along the diagonal
(`TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory`). This file shows that each trajectory from
`p` to `q` crosses each level strictly between the critical values exactly once, and deduces the
description of the unparametrized trajectories as the points of a level slice.

* **Free action.** The flow fixes no point of a trajectory from `p` to `q` for a nonzero time
  (`TauCeti.quarticWellSumFlow_quarticTrajectoryPoint_eq_self_iff`).
* **Strict decrease.** On each moving coordinate the summand `(yᵢ² - 1)² / 4` along the reference
  trajectory is `σ(-2 u)² / 4` for the sigmoid `σ`, which decreases strictly in the time `u`. So
  the quartic decreases strictly along every trajectory from `p` to `q`
  (`TauCeti.strictAnti_quarticWellSum_quarticWellSumFlow_quarticTrajectoryPoint`).
* **Level slices.** Each trajectory from `p` to `q` crosses every level strictly between the
  values at `q` and at `p` exactly once
  (`TauCeti.existsUnique_quarticWellSum_quarticWellSumFlow_eq_iff`).
* **Unparametrized trajectories as a level slice.** For such a level `c`, sending a point of the
  level slice `{y ∈ Wᵘ(p) ∩ Wˢ(q) ∩ [-1, 1]^ι | quarticWellSum y = c}` to its trajectory is a
  homeomorphism onto the space of unparametrized trajectories from `p` to `q`, with the quotient
  topology (`TauCeti.quarticConnectingOrbitHomeomorphLevelSlice`); its inverse evaluates a
  trajectory on the level. So the level slices at two such levels are homeomorphic by following
  the flow (`TauCeti.quarticLevelSliceHomeomorph`), and each is homeomorphic to the time shifts
  modulo constants (`TauCeti.quarticConnectingOrbitHomeomorph`), a real vector space of dimension
  `morseIndex p - morseIndex q - 1`.

Both homeomorphisms come from the general theory of level crossings of flows
(`Flow.orbitQuotientHomeomorphLevelSlice` and `Flow.levelSliceHomeomorph`), applied in the
time-shift chart, where the flow is the translation along the constant vectors
(`TauCeti.constantVelocityFlow`).

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (unparametrized trajectories as points of a level set).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2 (connecting trajectories modulo time translation, represented on a level).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} {p q : ι → ℝ}

/-- **The translation action is free**: for `p ≠ q`, the flow moves every point of a trajectory
from `p` to `q` for every nonzero time. -/
theorem quarticWellSumFlow_quarticTrajectoryPoint_eq_self_iff
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hne : p ≠ q) {s : ℝ} {τ : {i // p i ≠ q i} → ℝ} :
    quarticWellSumFlow s (quarticTrajectoryPoint p q τ) = quarticTrajectoryPoint p q τ ↔
      s = 0 := by
  rw [quarticWellSumFlow_quarticTrajectoryPoint hq,
    (quarticTrajectoryPoint_injective hq hpq).eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  simpa using congrFun h ⟨i, hi⟩

/-- On a moving coordinate the quartic summand of `quarticTrajectoryPoint p q τ` is
`σ(-2 τ j)² / 4`, for the sigmoid `σ`. -/
private theorem intervalBasePotential_quarticTrajectoryPoint_coe
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (τ : {i // p i ≠ q i} → ℝ) (j : {i // p i ≠ q i}) :
    intervalBasePotential 1 (quarticTrajectoryPoint p q τ j) =
      Real.sigmoid (-(2 * 1 * τ j)) ^ 2 / 4 := by
  have hqj := eq_neg_one_or_eq_one_of_ne hq hpq j.property
  have hsq : quarticTrajectoryPoint p q τ j ^ 2 = intervalBaseOrbit 1 (τ j) ^ 2 := by
    rw [quarticTrajectoryPoint_apply_coe]
    rcases hqj with h | h <;> rw [h] <;> ring
  rw [intervalBasePotential_apply, hsq, ← one_sub_intervalBaseOrbit_sq]
  ring

variable [Fintype ι]

/-- **The quartic decreases strictly along the trajectories** from `p` to `q`, for `p ≠ q`. -/
theorem strictAnti_quarticWellSum_quarticWellSumFlow_quarticTrajectoryPoint
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hne : p ≠ q) (τ : {i // p i ≠ q i} → ℝ) :
    StrictAnti fun s ↦ quarticWellSum (quarticWellSumFlow s (quarticTrajectoryPoint p q τ)) := by
  intro s r hsr
  simp only [quarticWellSumFlow_quarticTrajectoryPoint hq, quarticWellSum_def]
  -- On a moving coordinate the summand `σ(-2 (s + τ j))² / 4` decreases strictly.
  have hlt : ∀ j : {i // p i ≠ q i},
      intervalBasePotential 1 (quarticTrajectoryPoint p q (fun j ↦ r + τ j) j) <
        intervalBasePotential 1 (quarticTrajectoryPoint p q (fun j ↦ s + τ j) j) := fun j ↦ by
    rw [intervalBasePotential_quarticTrajectoryPoint_coe hq hpq,
      intervalBasePotential_quarticTrajectoryPoint_coe hq hpq]
    have h := Real.sigmoid_strictMono (show -(2 * 1 * (r + τ j)) < -(2 * 1 * (s + τ j)) by
      linarith)
    have h0 := Real.sigmoid_pos (-(2 * 1 * (r + τ j)))
    gcongr
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hlt ⟨i₀, hi₀⟩⟩
  by_cases hi : p i = q i
  · rw [quarticTrajectoryPoint_apply_of_eq _ hi, quarticTrajectoryPoint_apply_of_eq _ hi]
  · exact (hlt ⟨i, hi⟩).le

/-- **Level slices of the trajectory spaces.** The levels of the quartic crossed exactly once
along each trajectory from `p` to `q` are exactly those strictly between its values at `q` and at
`p`. For `p = q` no level is crossed exactly once, since the trajectory is constant. -/
theorem existsUnique_quarticWellSum_quarticWellSumFlow_eq_iff
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (τ : {i // p i ≠ q i} → ℝ) {c : ℝ} :
    (∃! s, quarticWellSum (quarticWellSumFlow s (quarticTrajectoryPoint p q τ)) = c) ↔
      c ∈ Ioo (quarticWellSum q) (quarticWellSum p) := by
  set g := fun s ↦ quarticWellSum (quarticWellSumFlow s (quarticTrajectoryPoint p q τ))
  obtain rfl | hne := eq_or_ne p q
  · -- For `p = q` the trajectory is constant, so no level is crossed exactly once.
    have hconst : ∀ s, g s = g 0 := fun s ↦ by
      simp only [g, quarticWellSumFlow_quarticTrajectoryPoint hq]
      congr 2
      funext j
      exact (j.property rfl).elim
    simp only [Ioo_self, mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, huniq⟩
    have := huniq (s + 1) ((hconst _).trans ((hconst s).symm.trans hs))
    linarith
  have hanti : StrictAnti g :=
    strictAnti_quarticWellSum_quarticWellSumFlow_quarticTrajectoryPoint hq hpq hne τ
  obtain ⟨hmem, hlimbot, hlimtop⟩ :=
    mem_quarticConnectingSet.1 (quarticTrajectoryPoint_mem_quarticConnectingSet hq hpq τ)
  have hbot : Tendsto g atBot (𝓝 (quarticWellSum p)) :=
    (continuous_quarticWellSum.tendsto p).comp hlimbot
  have htop : Tendsto g atTop (𝓝 (quarticWellSum q)) :=
    (continuous_quarticWellSum.tendsto q).comp hlimtop
  have hflow : Continuous fun s ↦ quarticWellSumFlow s (quarticTrajectoryPoint p q τ) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_quarticWellSumFlow hmem s).continuousAt
  have hcont : Continuous g := by fun_prop
  refine ⟨fun ⟨s, hs, _⟩ ↦ hs ▸ ⟨?_, ?_⟩, fun hc ↦ ?_⟩
  · exact (hanti.antitone.le_of_tendsto htop (s + 1)).trans_lt (hanti (lt_add_one s))
  · exact (hanti (sub_one_lt s)).trans_le (hanti.antitone.ge_of_tendsto hbot (s - 1))
  · obtain ⟨a, ha⟩ := (hbot.eventually (lt_mem_nhds hc.2)).exists
    obtain ⟨b, hb⟩ := (htop.eventually (gt_mem_nhds hc.1)).exists
    obtain ⟨s, hs⟩ := intermediate_value_univ b a hcont ⟨hb.le, ha.le⟩
    exact ⟨s, hs, fun r hr ↦ hanti.injective (hr.trans hs.symm)⟩

/-! ### Unparametrized trajectories as points of a level slice -/

omit [Fintype ι] in
/-- The flow of the quartic, read in the time-shift chart, is the translation along the constant
vectors. -/
private theorem quarticTrajectoryPoint_constantVelocityFlow
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (s : ℝ) (τ : {i // p i ≠ q i} → ℝ) :
    quarticTrajectoryPoint p q (constantVelocityFlow 1 s τ) =
      quarticWellSumFlow s (quarticTrajectoryPoint p q τ) := by
  rw [quarticWellSumFlow_quarticTrajectoryPoint hq]
  congr 1
  funext j
  simp [add_comm]

variable {c : ℝ}

/-- The quartic, read in the time-shift chart, strictly decreases along the translation flow. -/
private theorem strictAnti_quarticWellSum_quarticTrajectoryPoint_constantVelocityFlow
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hne : p ≠ q) (τ : {i // p i ≠ q i} → ℝ) :
    StrictAnti fun s ↦
      quarticWellSum (quarticTrajectoryPoint p q (constantVelocityFlow 1 s τ)) := by
  simpa only [quarticTrajectoryPoint_constantVelocityFlow hq] using
    strictAnti_quarticWellSum_quarticWellSumFlow_quarticTrajectoryPoint hq hpq hne τ

/-- Every translation orbit of the time shifts meets each level strictly between the critical
values. -/
private theorem exists_quarticWellSum_quarticTrajectoryPoint_constantVelocityFlow_eq
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p)) (τ : {i // p i ≠ q i} → ℝ) :
    ∃ s, quarticWellSum (quarticTrajectoryPoint p q (constantVelocityFlow 1 s τ)) = c := by
  simpa only [quarticTrajectoryPoint_constantVelocityFlow hq] using
    ((existsUnique_quarticWellSum_quarticWellSumFlow_eq_iff hq hpq τ).2 hc).exists

/-- A level strictly between the critical values exists only for distinct critical points. -/
private theorem ne_of_mem_Ioo_quarticWellSum (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p)) :
    p ≠ q := by
  rintro rfl
  exact lt_irrefl _ (hc.1.trans hc.2)

/-- Following the translation flow of the time shifts, the quartic in the time-shift chart crosses
each level strictly between the critical values at a continuous time. These are the hypotheses of
`Flow.orbitQuotientHomeomorphLevelSlice` for the translation flow on all time shifts. -/
private theorem quarticTrajectoryPoint_levelCrossing (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p)) :
    IsInvariant (constantVelocityFlow (1 : {i // p i ≠ q i} → ℝ)) univ ∧
      ContinuousOn (fun τ ↦ quarticWellSum (quarticTrajectoryPoint p q τ)) univ ∧
      (∀ τ ∈ univ, StrictAnti fun s ↦
        quarticWellSum (quarticTrajectoryPoint p q (constantVelocityFlow 1 s τ))) ∧
      ∀ τ ∈ univ,
        ∃ s, quarticWellSum (quarticTrajectoryPoint p q (constantVelocityFlow 1 s τ)) = c :=
  ⟨fun _ _ _ ↦ mem_univ _,
    (continuous_quarticWellSum.comp continuous_quarticTrajectoryPoint).continuousOn,
    fun τ _ ↦ strictAnti_quarticWellSum_quarticTrajectoryPoint_constantVelocityFlow hq hpq
      (ne_of_mem_Ioo_quarticWellSum hc) τ,
    fun τ _ ↦ exists_quarticWellSum_quarticTrajectoryPoint_constantVelocityFlow_eq hq hpq hc τ⟩

/-- Lying on the same trajectory, read in the time-shift chart, is lying on the same orbit of the
translation flow. -/
private def quarticConnectingOrbitHomeomorphOrbitQuotient (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) :
    Quotient (quarticConnectingOrbitSetoid p q) ≃ₜ
      Quotient (Flow.orbitRelOn (constantVelocityFlow (1 : {i // p i ≠ q i} → ℝ)) univ) :=
  Homeomorph.Quotient.congr ((quarticTimeShiftHomeomorph hq hpq).trans (Homeomorph.Set.univ _).symm)
    fun y y' ↦ by
      rw [(Flow.orbitRelOn _ _).comm', Flow.orbitRelOn_apply, quarticConnectingOrbitSetoid_apply]
      refine exists_congr fun s ↦ ?_
      rw [← (quarticTrajectoryPoint_injective hq hpq).eq_iff]
      simp only [Homeomorph.trans_apply, quarticTimeShiftHomeomorph_apply,
        Homeomorph.Set.univ_symm_apply_coe, quarticTrajectoryPoint_constantVelocityFlow hq]
      rw [quarticTrajectoryPoint_quarticTimeShift y.property,
        quarticTrajectoryPoint_quarticTimeShift y'.property]

/-- The level slice of the time shifts is the level slice of the connecting set. -/
private def quarticTimeShiftLevelSliceHomeomorph (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (c : ℝ) :
    ↥(univ ∩ {τ : {i // p i ≠ q i} → ℝ | quarticWellSum (quarticTrajectoryPoint p q τ) = c}) ≃ₜ
      ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c}) where
  toFun τ := ⟨quarticTrajectoryPoint p q τ,
    quarticTrajectoryPoint_mem_quarticConnectingSet hq hpq _, τ.property.2⟩
  invFun y := ⟨quarticTimeShift p q y, mem_univ _, by
    rw [mem_ofPred_eq, quarticTrajectoryPoint_quarticTimeShift y.property.1]
    exact y.property.2⟩
  left_inv τ := Subtype.ext (quarticTimeShift_quarticTrajectoryPoint hq hpq τ)
  right_inv y := Subtype.ext (quarticTrajectoryPoint_quarticTimeShift y.property.1)
  continuous_toFun := (continuous_quarticTrajectoryPoint.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuousOn_quarticTimeShift.comp_continuous continuous_subtypeVal
    fun y ↦ y.property.1).subtype_mk _

private theorem coe_quarticTimeShiftLevelSliceHomeomorph (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (c : ℝ)
    (τ : ↥(univ ∩ {τ : {i // p i ≠ q i} → ℝ | quarticWellSum (quarticTrajectoryPoint p q τ) = c})) :
    (quarticTimeShiftLevelSliceHomeomorph hq hpq c τ : ι → ℝ) = quarticTrajectoryPoint p q τ :=
  (rfl)

private theorem coe_quarticTimeShiftLevelSliceHomeomorph_symm
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0) (c : ℝ)
    (y : ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c})) :
    ((quarticTimeShiftLevelSliceHomeomorph hq hpq c).symm y : {i // p i ≠ q i} → ℝ) =
      quarticTimeShift p q y :=
  (rfl)

/-- **The unparametrized trajectories are the points of a level slice.** For a level `c` strictly
between the critical values of `q` and `p`, the space of trajectories of the Euclidean quartic from
`p` to `q` in the cube, with the quotient topology of the connecting set, is homeomorphic to the
level slice `{y ∈ quarticConnectingSet p q | quarticWellSum y = c}`. A trajectory is sent to its
unique point on the level, and the inverse sends a point of the slice to its trajectory. -/
def quarticConnectingOrbitHomeomorphLevelSlice (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p)) :
    Quotient (quarticConnectingOrbitSetoid p q) ≃ₜ
      ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c}) :=
  have h := quarticTrajectoryPoint_levelCrossing hq hpq hc
  (quarticConnectingOrbitHomeomorphOrbitQuotient hq hpq).trans
    ((Flow.orbitQuotientHomeomorphLevelSlice h.1 h.2.1 h.2.2.1 h.2.2.2).trans
      (quarticTimeShiftLevelSliceHomeomorph hq hpq c))

/-- The inverse of `TauCeti.quarticConnectingOrbitHomeomorphLevelSlice` sends a point of the level
slice to its trajectory. -/
@[simp]
theorem quarticConnectingOrbitHomeomorphLevelSlice_symm_apply
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p))
    (x : ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c})) :
    (quarticConnectingOrbitHomeomorphLevelSlice hq hpq hc).symm x =
      ⟦inclusion inter_subset_left x⟧ := by
  simp only [quarticConnectingOrbitHomeomorphLevelSlice, Homeomorph.symm_trans_apply,
    Flow.orbitQuotientHomeomorphLevelSlice_symm_apply]
  rw [Homeomorph.symm_apply_eq]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  simp only [coe_quarticTimeShiftLevelSliceHomeomorph_symm, EquivLike.coe_coe,
    Homeomorph.trans_apply, quarticTimeShiftHomeomorph_apply, Homeomorph.Set.univ_symm_apply_coe]

/-- **Evaluation on the level slice.** A trajectory is sent to the point `x` of the level slice
exactly when `x` lies on it. -/
theorem quarticConnectingOrbitHomeomorphLevelSlice_mk_eq_iff
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p)) (y : quarticConnectingSet p q)
    (x : ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c})) :
    quarticConnectingOrbitHomeomorphLevelSlice hq hpq hc ⟦y⟧ = x ↔
      ∃ s, quarticWellSumFlow s (y : ι → ℝ) = x := by
  rw [← Homeomorph.eq_symm_apply, quarticConnectingOrbitHomeomorphLevelSlice_symm_apply,
    Quotient.eq]
  exact quarticConnectingOrbitSetoid_apply

/-- **Level slices do not depend on the level.** For two levels `c` and `c'` strictly between the
critical values of `q` and `p`, following the trajectories of the quartic from `p` to `q` is a
homeomorphism between the two level slices. -/
def quarticLevelSliceHomeomorph (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) {c' : ℝ}
    (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p))
    (hc' : c' ∈ Ioo (quarticWellSum q) (quarticWellSum p)) :
    ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c}) ≃ₜ
      ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c'}) :=
  have h := quarticTrajectoryPoint_levelCrossing hq hpq hc
  (quarticTimeShiftLevelSliceHomeomorph hq hpq c).symm.trans
    ((Flow.levelSliceHomeomorph h.1 h.2.1 h.2.2.1 h.2.2.2
      (quarticTrajectoryPoint_levelCrossing hq hpq hc').2.2.2).trans
      (quarticTimeShiftLevelSliceHomeomorph hq hpq c'))

/-- `TauCeti.quarticLevelSliceHomeomorph` sends a point of the first slice to the point of the
second slice on the same trajectory. -/
theorem exists_quarticWellSumFlow_eq_quarticLevelSliceHomeomorph
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0) {c' : ℝ}
    (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p))
    (hc' : c' ∈ Ioo (quarticWellSum q) (quarticWellSum p))
    (x : ↥(quarticConnectingSet p q ∩ {y | quarticWellSum y = c})) :
    ∃ s, quarticWellSumFlow s (x : ι → ℝ) = quarticLevelSliceHomeomorph hq hpq hc hc' x := by
  simp only [quarticLevelSliceHomeomorph, Homeomorph.trans_apply]
  rw [coe_quarticTimeShiftLevelSliceHomeomorph, Flow.coe_levelSliceHomeomorph,
    coe_quarticTimeShiftLevelSliceHomeomorph_symm, quarticTrajectoryPoint_constantVelocityFlow hq,
    quarticTrajectoryPoint_quarticTimeShift x.property.1]
  exact ⟨_, rfl⟩

@[simp]
theorem quarticLevelSliceHomeomorph_symm (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) {c' : ℝ}
    (hc : c ∈ Ioo (quarticWellSum q) (quarticWellSum p))
    (hc' : c' ∈ Ioo (quarticWellSum q) (quarticWellSum p)) :
    (quarticLevelSliceHomeomorph hq hpq hc hc').symm =
      quarticLevelSliceHomeomorph hq hpq hc' hc := by
  ext x
  simp only [quarticLevelSliceHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.trans_apply, Flow.levelSliceHomeomorph_symm]

end TauCeti
