/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.Combinatorics.Optimization.Hopfield.Energy

/-!
# Asynchronous dynamics of a binary Hopfield network

A configuration of a Hopfield network with weights `W` and thresholds `θ` is *stable*
(`Matrix.IsStableState`) when no single-unit update `Matrix.asyncUpdate` changes it;
equivalently, at every unit the local field vanishes or has the sign of the spin
(`Matrix.isStableState_iff_forall_spin_mul_localField_nonneg`). For symmetric weights with
nonnegative diagonal, a configuration of least energy is stable
(`Matrix.IsSymm.isStableState_of_forall_hopfieldEnergy_le`), so a stable configuration exists
(`Matrix.IsSymm.exists_isStableState`).

A schedule `u : ℕ → ι` names the unit updated at each time, and `Matrix.asyncTraj` is the
resulting trajectory: at time `t` the unit `u t` is updated and no other. For symmetric weights
with nonnegative self-coupling at the scheduled units, the energy is antitone along the trajectory
(`Matrix.IsSymm.antitone_hopfieldEnergy_asyncTraj`) and strictly decreases at each time the
configuration changes. The configurations reached after the changes are therefore pairwise
distinct and differ from the initial one, so there are finitely many change times
(`Matrix.IsSymm.finite_setOf_asyncTraj_succ_ne`), at most `2 ^ n - 1` for `n` units
(`Matrix.IsSymm.ncard_setOf_asyncTraj_succ_ne_le`), and the trajectory is eventually constant
(`Matrix.IsSymm.exists_forall_ge_asyncTraj_eq`). If moreover the schedule updates every unit
infinitely often, the trajectory comes to rest at a stable configuration
(`Matrix.IsSymm.exists_isStableState_asyncTraj`).

## References

* J. J. Hopfield, *Neural networks and physical systems with emergent collective computational
  abilities*, PNAS 79 (1982), 2554–2558, for the energy argument.
* M. Cipollina, M. Karatarakis and F. Wiedijk, *Formalized Hopfield Networks and Boltzmann
  Machines*, LPAR-26 (2026), whose development HNBM has the trajectory along a schedule
  (`seqStates`), fairness of a schedule (`fair`) and convergence under a fair schedule
  (`HopfieldNet_convergence_fair`), for zero diagonal and a different tie rule.
* M. Cipollina's NeuralNetworks has the same stability predicate (`isFixedPoint`) for this tie
  rule; B. Cassie's hopfield-lean proves that no infinite sequence of changing updates exists
  (`convergence`), for zero diagonal.
-/

noncomputable section

public section

open TauCeti Filter

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable (W : Matrix ι ι ℝ) (θ : ι → ℝ)

/-- A configuration is stable when no single-unit update changes it. -/
def IsStableState (x : ι → Bool) : Prop :=
  ∀ i, W.asyncUpdate θ i x = x

theorem isStableState_def (x : ι → Bool) :
    W.IsStableState θ x ↔ ∀ i, W.asyncUpdate θ i x = x :=
  Iff.rfl

/-- A configuration is stable exactly when, at every unit, the local field vanishes or has the
sign of the spin. -/
theorem isStableState_iff_forall_spin_mul_localField_nonneg (x : ι → Bool) :
    W.IsStableState θ x ↔ ∀ i, 0 ≤ spin x i * W.localField θ x i := by
  simp only [isStableState_def, asyncUpdate_eq_self_iff]

/-- The asynchronous trajectory from `x` along the schedule `u`: at time `t` the unit `u t` is
updated and no other. -/
def asyncTraj (u : ℕ → ι) (x : ι → Bool) : ℕ → ι → Bool
  | 0 => x
  | t + 1 => W.asyncUpdate θ (u t) (asyncTraj u x t)

@[simp]
theorem asyncTraj_zero (u : ℕ → ι) (x : ι → Bool) : W.asyncTraj θ u x 0 = x :=
  (rfl)

@[simp]
theorem asyncTraj_succ (u : ℕ → ι) (x : ι → Bool) (t : ℕ) :
    W.asyncTraj θ u x (t + 1) = W.asyncUpdate θ (u t) (W.asyncTraj θ u x t) :=
  (rfl)

end

variable {W : Matrix ι ι ℝ} {θ : ι → ℝ}

/-- A stable configuration is fixed by every single-unit update. -/
theorem IsStableState.asyncUpdate_eq {x : ι → Bool} (hx : W.IsStableState θ x) (i : ι) :
    W.asyncUpdate θ i x = x :=
  hx i

/-- Along every schedule, the trajectory from a stable configuration never moves. -/
theorem IsStableState.asyncTraj_eq {x : ι → Bool} (hx : W.IsStableState θ x) (u : ℕ → ι)
    (t : ℕ) : W.asyncTraj θ u x t = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [asyncTraj_succ, ih, hx.asyncUpdate_eq]

/-- For symmetric weights with nonnegative diagonal, a configuration of least energy is
stable. -/
theorem IsSymm.isStableState_of_forall_hopfieldEnergy_le (hW : W.IsSymm) (θ : ι → ℝ)
    (hdiag : ∀ i, 0 ≤ W i i) {x : ι → Bool}
    (hx : ∀ y, W.hopfieldEnergy θ x ≤ W.hopfieldEnergy θ y) : W.IsStableState θ x := fun i ↦
  of_not_not fun h ↦ (hx _).not_gt (hW.hopfieldEnergy_asyncUpdate_lt θ i (hdiag i) x h)

/-- For symmetric weights with nonnegative diagonal, a stable configuration exists. -/
theorem IsSymm.exists_isStableState (hW : W.IsSymm) (θ : ι → ℝ) (hdiag : ∀ i, 0 ≤ W i i) :
    ∃ x, W.IsStableState θ x :=
  (Finite.exists_min (W.hopfieldEnergy θ)).imp fun _ ↦
    hW.isStableState_of_forall_hopfieldEnergy_le θ hdiag

/-- For symmetric weights with nonnegative self-coupling at every scheduled unit, the energy is
antitone along the asynchronous trajectory. -/
theorem IsSymm.antitone_hopfieldEnergy_asyncTraj (hW : W.IsSymm) (θ : ι → ℝ) (u : ℕ → ι)
    (hdiag : ∀ t, 0 ≤ W (u t) (u t)) (x : ι → Bool) :
    Antitone fun t ↦ W.hopfieldEnergy θ (W.asyncTraj θ u x t) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [asyncTraj_succ]
    exact hW.hopfieldEnergy_asyncUpdate_le θ (u t) (hdiag t) _

/-- The energy just after a change time is below the energy at every earlier time. -/
private theorem IsSymm.hopfieldEnergy_asyncTraj_succ_lt (hW : W.IsSymm) (θ : ι → ℝ)
    (u : ℕ → ι) (hdiag : ∀ t, 0 ≤ W (u t) (u t)) (x : ι → Bool) {s t : ℕ} (hst : s ≤ t)
    (ht : W.asyncTraj θ u x (t + 1) ≠ W.asyncTraj θ u x t) :
    W.hopfieldEnergy θ (W.asyncTraj θ u x (t + 1)) <
      W.hopfieldEnergy θ (W.asyncTraj θ u x s) := by
  rw [asyncTraj_succ] at ht ⊢
  exact (hW.hopfieldEnergy_asyncUpdate_lt θ (u t) (hdiag t) _ ht).trans_le
    (hW.antitone_hopfieldEnergy_asyncTraj θ u hdiag x hst)

/-- Sending each change time `t` to the configuration at time `t + 1` is injective, and misses
the initial configuration. -/
private theorem IsSymm.injOn_mapsTo_asyncTraj_succ (hW : W.IsSymm) (θ : ι → ℝ) (u : ℕ → ι)
    (hdiag : ∀ t, 0 ≤ W (u t) (u t)) (x : ι → Bool) :
    Set.InjOn (fun t ↦ W.asyncTraj θ u x (t + 1))
        {t | W.asyncTraj θ u x (t + 1) ≠ W.asyncTraj θ u x t} ∧
      Set.MapsTo (fun t ↦ W.asyncTraj θ u x (t + 1))
        {t | W.asyncTraj θ u x (t + 1) ≠ W.asyncTraj θ u x t} {x}ᶜ := by
  refine ⟨Set.InjOn.of_comp (g := W.hopfieldEnergy θ) (StrictAntiOn.injOn ?_), fun t ht ↦ ?_⟩
  · exact fun s _ t ht hst ↦ hW.hopfieldEnergy_asyncTraj_succ_lt θ u hdiag x hst ht
  · have h := hW.hopfieldEnergy_asyncTraj_succ_lt θ u hdiag x (Nat.zero_le t) ht
    rw [asyncTraj_zero] at h
    exact Set.mem_compl_singleton_iff.mpr fun h' ↦ h.ne (congrArg _ h')

/-- For symmetric weights with nonnegative self-coupling at every scheduled unit, the
asynchronous trajectory changes at only finitely many times. -/
theorem IsSymm.finite_setOf_asyncTraj_succ_ne (hW : W.IsSymm) (θ : ι → ℝ) (u : ℕ → ι)
    (hdiag : ∀ t, 0 ≤ W (u t) (u t)) (x : ι → Bool) :
    {t | W.asyncTraj θ u x (t + 1) ≠ W.asyncTraj θ u x t}.Finite :=
  have h := hW.injOn_mapsTo_asyncTraj_succ θ u hdiag x
  .of_injOn h.2 h.1 (Set.toFinite _)

/-- For symmetric weights with nonnegative self-coupling at every scheduled unit, the
asynchronous trajectory changes at most `2 ^ n - 1` times, where `n` is the number of units. -/
theorem IsSymm.ncard_setOf_asyncTraj_succ_ne_le (hW : W.IsSymm) (θ : ι → ℝ) (u : ℕ → ι)
    (hdiag : ∀ t, 0 ≤ W (u t) (u t)) (x : ι → Bool) :
    {t | W.asyncTraj θ u x (t + 1) ≠ W.asyncTraj θ u x t}.ncard ≤ 2 ^ Fintype.card ι - 1 := by
  have h := hW.injOn_mapsTo_asyncTraj_succ θ u hdiag x
  refine (Set.ncard_le_ncard_of_injOn _ h.2 h.1).trans_eq ?_
  simp

/-- For symmetric weights with nonnegative self-coupling at every scheduled unit, the
asynchronous trajectory is eventually constant. -/
theorem IsSymm.exists_forall_ge_asyncTraj_eq (hW : W.IsSymm) (θ : ι → ℝ) (u : ℕ → ι)
    (hdiag : ∀ t, 0 ≤ W (u t) (u t)) (x : ι → Bool) :
    ∃ T, ∀ t ≥ T, W.asyncTraj θ u x t = W.asyncTraj θ u x T := by
  obtain ⟨T, hT⟩ := (hW.finite_setOf_asyncTraj_succ_ne θ u hdiag x).bddAbove
  refine ⟨T + 1, fun t ht ↦ ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih]
    by_contra h
    have := hT h
    omega

/-- **Convergence of the asynchronous dynamics.** For symmetric weights with nonnegative
diagonal and a schedule that updates every unit infinitely often, the asynchronous trajectory
is eventually constant at a stable configuration. -/
theorem IsSymm.exists_isStableState_asyncTraj (hW : W.IsSymm) (θ : ι → ℝ)
    (hdiag : ∀ i, 0 ≤ W i i) {u : ℕ → ι} (hu : ∀ i, ∃ᶠ t in atTop, u t = i) (x : ι → Bool) :
    ∃ T, W.IsStableState θ (W.asyncTraj θ u x T) ∧
      ∀ t ≥ T, W.asyncTraj θ u x t = W.asyncTraj θ u x T := by
  obtain ⟨T, hT⟩ := hW.exists_forall_ge_asyncTraj_eq θ u (fun t ↦ hdiag (u t)) x
  refine ⟨T, fun i ↦ ?_, hT⟩
  obtain ⟨t, htT, rfl⟩ := frequently_atTop.mp (hu i) T
  have h := hT (t + 1) (by omega)
  rwa [asyncTraj_succ, hT t htT] at h

end Matrix
