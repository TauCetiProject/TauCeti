/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Dynamics.Billiard.Configuration.Basic
public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
import TauCeti.Algebra.AddCircle

/-!
# Periodic configurations and periodic billiard orbits

Let `γ` be a convex table of perimeter `ℓ` with unit tangent `τ`. A *periodic configuration* of
type `(p, q)` (`TauCeti.ConvexTable.IsPeriodicConfiguration`) is a configuration `s ∈ D_{p,q}`
(`TauCeti.birkhoffConfigurations`) satisfying the reflection law `⟨u_{j-1}, τ(s_j)⟩ = ⟨u_j, τ(s_j)⟩`
at every vertex, where `u_j` is the unit vector along the chord from `γ(s_j)` to `γ(s_{j+1})`
(`TauCeti.ConvexTable.isPeriodicConfiguration_iff`). Shifts of the index and translations by
multiples of `ℓ` preserve periodic configurations
(`TauCeti.ConvexTable.IsPeriodicConfiguration.configurationShift`). On every sequence with
`s (j + q) = s j + p ℓ`, the length, the direction and the angle of the chord from `γ(s_i)` to
`γ(s_j)` do not change when both indices increase by `q`
(`TauCeti.ConvexTable.chordLength_add_natCast_of_mem_quasiPeriodicSequences` and its companions).

Let `F` be the billiard lift of `γ` (`TauCeti.ConvexTable.billiardLift`), which descends to the
billiard map on the phase cylinder (`TauCeti.ConvexTable.billiardMap`). A sequence of parameters
`s` gives the states `x_j = (s_j, δ_j)`, where `δ_j ∈ (0, π)` is the angle from the tangent at
`γ(s_j)` to the chord from `γ(s_j)` to `γ(s_{j+1})` (`TauCeti.ConvexTable.chordAngle`,
`TauCeti.ConvexTable.configurationState`). For a periodic configuration of type `(p, q)`:

* `F(x_j) = x_{j+1}`
  (`TauCeti.ConvexTable.IsPeriodicConfiguration.billiardLift_configurationState`) and
  `F^q(x_j) = x_j + (p ℓ, 0)`
  (`TauCeti.ConvexTable.IsPeriodicConfiguration.iterate_billiardLift_configurationState_period`);
* for coprime `p` and `q`, every state `x_j` has least period `q` on the phase cylinder
  (`TauCeti.ConvexTable.IsPeriodicConfiguration.minimalPeriod_billiardMap`);
* two periodic configurations of type `(p, q)` give the same orbit on the phase cylinder exactly
  when they differ by a shift of the index and a translation by a multiple of `ℓ`
  (`TauCeti.ConvexTable.IsPeriodicConfiguration.exists_iterate_billiardMap_eq_iff`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {p q : ℕ} {s s' : ℤ → ℝ}

/-! ### Moving a chord forward by one period

On a sequence with `s (j + q) = s j + p ℓ`, the data of the chord from `γ(s_i)` to `γ(s_j)` do not
change when both indices increase by `q`. -/

section QuasiPeriodic

variable (hs : s ∈ quasiPeriodicSequences ℓ p q)
include hs

/-- The unit tangent at `γ(s_j)` is `q`-periodic in `j`. -/
theorem deriv_add_natCast_of_mem_quasiPeriodicSequences (j : ℤ) :
    deriv T (s (j + q)) = deriv T (s j) := by
  rw [mem_quasiPeriodicSequences.1 hs]
  exact T.periodic_deriv.nat_mul p (s j)

/-- The length of the chord from `γ(s_i)` to `γ(s_j)` does not change when both indices increase by
`q`. -/
theorem chordLength_add_natCast_of_mem_quasiPeriodicSequences (i j : ℤ) :
    T.chordLength (s (i + q)) (s (j + q)) = T.chordLength (s i) (s j) := by
  rw [mem_quasiPeriodicSequences.1 hs, mem_quasiPeriodicSequences.1 hs]
  exact_mod_cast T.chordLength_add_int_mul (s i) (s j) p p

/-- The direction of the chord from `γ(s_i)` to `γ(s_j)` does not change when both indices increase
by `q`. -/
theorem chordDir_add_natCast_of_mem_quasiPeriodicSequences (i j : ℤ) :
    T.chordDir (s (i + q)) (s (j + q)) = T.chordDir (s i) (s j) := by
  rw [mem_quasiPeriodicSequences.1 hs, mem_quasiPeriodicSequences.1 hs]
  exact_mod_cast T.chordDir_add_int_mul (s i) (s j) p p

/-- The angle of the chord from `γ(s_i)` to `γ(s_j)` does not change when both indices increase by
`q`. -/
theorem chordAngle_add_natCast_of_mem_quasiPeriodicSequences (i j : ℤ) :
    T.chordAngle (s (i + q)) (s (j + q)) = T.chordAngle (s i) (s j) := by
  rw [mem_quasiPeriodicSequences.1 hs, mem_quasiPeriodicSequences.1 hs]
  exact_mod_cast T.chordAngle_add_int_mul (s i) (s j) p p

end QuasiPeriodic

/-! ### Periodic configurations -/

/-- A **periodic configuration** of type `(p, q)` of a convex table: for `q ≥ 1`, a sequence of
parameters `s : ℤ → ℝ` with `s (j + q) = s j + p ℓ` and `s j < s (j + 1) < s j + ℓ` (which force
`0 < p < q`), satisfying the reflection law at every vertex: the unit chords `u (j - 1)` and `u j`,
where `u j` points from `γ (s j)` to `γ (s (j + 1))`, have equal components along the tangent
`γ' (s j)`. -/
def IsPeriodicConfiguration (p q : ℕ) (s : ℤ → ℝ) : Prop :=
  let u : ℤ → ℂ := fun j => ‖T (s (j + 1)) - T (s j)‖⁻¹ • (T (s (j + 1)) - T (s j))
  0 < q ∧ (∀ j : ℤ, s (j + q) = s j + p * ℓ) ∧
    (∀ j : ℤ, s j < s (j + 1) ∧ s (j + 1) < s j + ℓ) ∧
    ∀ j : ℤ, ⟪u (j - 1), deriv T (s j)⟫ = ⟪u j, deriv T (s j)⟫

variable {T}

/-- A periodic configuration of type `(p, q)` is a point of `D_{p,q}` at which the reflection law
holds at every vertex. -/
theorem isPeriodicConfiguration_iff :
    T.IsPeriodicConfiguration p q s ↔ 0 < q ∧ s ∈ birkhoffConfigurations ℓ p q ∧
      ∀ j : ℤ, ⟪deriv T (s j), T.chordDir (s (j - 1)) (s j)⟫ =
        ⟪deriv T (s j), T.chordDir (s j) (s (j + 1))⟫ := by
  simp only [IsPeriodicConfiguration, mem_birkhoffConfigurations, mem_quasiPeriodicSequences,
    chordDir_eq_inv_norm_smul, sub_add_cancel, real_inner_comm (deriv T _), mem_Ioo, and_assoc]

namespace IsPeriodicConfiguration

variable (h : T.IsPeriodicConfiguration p q s)
include h

/-- The number `q` of sides of a periodic configuration of type `(p, q)` is positive. -/
theorem q_pos : 0 < q := (isPeriodicConfiguration_iff.1 h).1

theorem mem_birkhoffConfigurations : s ∈ birkhoffConfigurations ℓ p q :=
  (isPeriodicConfiguration_iff.1 h).2.1

/-- A periodic configuration satisfies `s (j + q) = s j + p ℓ`. -/
theorem mem_quasiPeriodicSequences : s ∈ quasiPeriodicSequences ℓ p q :=
  (TauCeti.mem_birkhoffConfigurations.1 h.mem_birkhoffConfigurations).1

/-- The vertices of a periodic configuration advance by `p ℓ` after `q` steps. -/
theorem apply_add_natCast (j : ℤ) : s (j + q) = s j + p * ℓ :=
  TauCeti.mem_quasiPeriodicSequences.1 h.mem_quasiPeriodicSequences j

/-- Consecutive vertices of a periodic configuration are the ends of a nondegenerate chord. -/
theorem apply_add_one_mem_Ioo (j : ℤ) : s (j + 1) ∈ Ioo (s j) (s j + ℓ) :=
  (TauCeti.mem_birkhoffConfigurations.1 h.mem_birkhoffConfigurations).2 j

/-- The reflection law of a periodic configuration at its `j`-th vertex. -/
theorem inner_deriv_chordDir_eq (j : ℤ) : ⟪deriv T (s j), T.chordDir (s (j - 1)) (s j)⟫ =
    ⟪deriv T (s j), T.chordDir (s j) (s (j + 1))⟫ :=
  (isPeriodicConfiguration_iff.1 h).2.2 j

/-- The type of a periodic configuration satisfies `0 < p < q`. -/
theorem pos_and_lt : 0 < p ∧ p < q :=
  pos_and_lt_of_mem_birkhoffConfigurations h.q_pos h.mem_birkhoffConfigurations

/-- **Shifts and translations of a periodic configuration** are periodic configurations of the same
type. -/
theorem configurationShift (m n : ℤ) :
    T.IsPeriodicConfiguration p q (configurationShift ℓ m n s) := by
  refine isPeriodicConfiguration_iff.2 ⟨h.q_pos,
    configurationShift_mem_birkhoffConfigurations m n h.mem_birkhoffConfigurations, fun j => ?_⟩
  have := h.inner_deriv_chordDir_eq (j + m)
  simp only [configurationShift_apply, chordDir_add_int_mul, T.periodic_deriv.int_mul n _]
  rwa [sub_add_eq_add_sub, add_right_comm j 1 m]

/-- A periodic configuration of type `(p, q)` traversed `d` times is one of type `(d p, d q)`. -/
theorem mul {d : ℕ} (hd : 0 < d) : T.IsPeriodicConfiguration (d * p) (d * q) s := by
  refine isPeriodicConfiguration_iff.2 ⟨Nat.mul_pos hd h.q_pos,
    TauCeti.mem_birkhoffConfigurations.2 ⟨TauCeti.mem_quasiPeriodicSequences.2 fun j => ?_,
      h.apply_add_one_mem_Ioo⟩, h.inner_deriv_chordDir_eq⟩
  have := apply_add_mul_of_mem_quasiPeriodicSequences h.mem_quasiPeriodicSequences j d
  push_cast at this ⊢
  rw [this]
  ring

end IsPeriodicConfiguration

variable (T)

/-! ### The states of a configuration -/

/-- The state `x_j = (s_j, δ_j)` of a sequence of parameters `s`: the point `γ(s_j)` and the angle
`δ_j` of the chord from `γ(s_j)` to `γ(s_{j+1})`. -/
def configurationState (s : ℤ → ℝ) (j : ℤ) : ℝ × ℝ := (s j, T.chordAngle (s j) (s (j + 1)))

theorem configurationState_def (s : ℤ → ℝ) (j : ℤ) :
    T.configurationState s j = (s j, T.chordAngle (s j) (s (j + 1))) :=
  (rfl)

/-- The state `x_j` of a sequence of parameters on the phase cylinder. -/
def configurationPhase (s : ℤ → ℝ) (j : ℤ) : AddCircle ℓ × ℝ :=
  ((s j : AddCircle ℓ), T.chordAngle (s j) (s (j + 1)))

theorem configurationPhase_def (s : ℤ → ℝ) (j : ℤ) :
    T.configurationPhase s j = ((s j : AddCircle ℓ), T.chordAngle (s j) (s (j + 1))) :=
  (rfl)

theorem configurationPhase_mem (s : ℤ → ℝ) (j : ℤ) :
    T.configurationPhase s j ∈ (univ : Set (AddCircle ℓ)) ×ˢ Ioo 0 Real.pi := by
  rw [configurationPhase_def]
  exact ⟨mem_univ _, T.chordAngle_mem_Ioo _ _⟩

/-- Shifts and translations of a configuration only relabel its states on the phase cylinder. -/
theorem configurationPhase_configurationShift (m n : ℤ) (s : ℤ → ℝ) (j : ℤ) :
    T.configurationPhase (configurationShift ℓ m n s) j = T.configurationPhase s (j + m) := by
  simp only [configurationPhase_def, configurationShift_apply, chordAngle_add_int_mul,
    AddCircle.coe_add_int_mul_period, add_right_comm j 1 m]

/-- On the phase cylinder the states of a configuration of type `(p, q)` are `q`-periodic. -/
theorem configurationPhase_add_mul (hs : s ∈ quasiPeriodicSequences ℓ p q) (j a : ℤ) :
    T.configurationPhase s (j + a * q) = T.configurationPhase s j := by
  have h : configurationShift ℓ (a * q) (-(a * p)) s = s := by
    ext i
    rw [configurationShift_apply, apply_add_mul_of_mem_quasiPeriodicSequences hs]
    push_cast
    ring
  rw [← configurationPhase_configurationShift T (a * q) (-(a * p)), h]

namespace IsPeriodicConfiguration

variable {T}

/-- **The states of a periodic configuration are a billiard orbit**: `F(x_j) = x_{j+1}`. -/
theorem billiardLift_configurationState (h : T.IsPeriodicConfiguration p q s) (j : ℤ) :
    T.billiardLift (T.configurationState s j) = T.configurationState s (j + 1) := by
  have h' := h.inner_deriv_chordDir_eq (j + 1)
  rw [add_sub_cancel_right] at h'
  rw [configurationState_def, T.billiardLift_chordAngle (h.apply_add_one_mem_Ioo j), h',
    configurationState_def, chordAngle_def]

theorem iterate_billiardLift_configurationState (h : T.IsPeriodicConfiguration p q s) (j : ℤ)
    (n : ℕ) : T.billiardLift^[n] (T.configurationState s j) = T.configurationState s (j + n) := by
  have hu : Semiconj (T.configurationState s) (· + 1) T.billiardLift :=
    fun i => (h.billiardLift_configurationState i).symm
  simpa using (hu.iterate_right n j).symm

/-- **A periodic configuration of type `(p, q)` gives a periodic orbit of type `(p, q)`**:
`F^q(x_j) = x_j + (p ℓ, 0)` for every `j`. -/
theorem iterate_billiardLift_configurationState_period (h : T.IsPeriodicConfiguration p q s)
    (j : ℤ) :
    T.billiardLift^[q] (T.configurationState s j) = T.configurationState s j + (p * ℓ, 0) := by
  rw [h.iterate_billiardLift_configurationState, configurationState_def, configurationState_def,
    add_right_comm j q 1,
    T.chordAngle_add_natCast_of_mem_quasiPeriodicSequences h.mem_quasiPeriodicSequences,
    h.apply_add_natCast, Prod.mk_add_mk, add_zero]

theorem billiardMap_configurationPhase (h : T.IsPeriodicConfiguration p q s) (j : ℤ) :
    T.billiardMap (T.configurationPhase s j) = T.configurationPhase s (j + 1) := by
  have h' := h.billiardLift_configurationState j
  rw [configurationState_def] at h'
  rw [configurationPhase_def, T.billiardMap_mk _ (T.chordAngle_mem_Ioo _ _), h',
    configurationState_def, configurationPhase_def]

theorem iterate_billiardMap_configurationPhase (h : T.IsPeriodicConfiguration p q s) (j : ℤ)
    (n : ℕ) : T.billiardMap^[n] (T.configurationPhase s j) = T.configurationPhase s (j + n) := by
  have hu : Semiconj (T.configurationPhase s) (· + 1) T.billiardMap :=
    fun i => (h.billiardMap_configurationPhase i).symm
  simpa using (hu.iterate_right n j).symm

theorem isPeriodicPt_billiardMap (h : T.IsPeriodicConfiguration p q s) (j : ℤ) :
    IsPeriodicPt T.billiardMap q (T.configurationPhase s j) := by
  have := T.configurationPhase_add_mul h.mem_quasiPeriodicSequences j 1
  rw [one_mul] at this
  rw [IsPeriodicPt, IsFixedPt, h.iterate_billiardMap_configurationPhase, this]

/-- A periodic configuration is determined by its type and its first state. -/
theorem eq_of_configurationState_zero_eq (h : T.IsPeriodicConfiguration p q s)
    (h' : T.IsPeriodicConfiguration p q s')
    (h₀ : T.configurationState s 0 = T.configurationState s' 0) : s = s' := by
  have hn (n : ℕ) : s n = s' n := by
    have := congrArg (T.billiardLift^[n]) h₀
    rw [h.iterate_billiardLift_configurationState, h'.iterate_billiardLift_configurationState,
      zero_add] at this
    simpa only [configurationState_def] using congrArg Prod.fst this
  have : NeZero q := ⟨h.q_pos.ne'⟩
  rw [← quasiPeriodicExtend_restrict h.mem_quasiPeriodicSequences,
    ← quasiPeriodicExtend_restrict h'.mem_quasiPeriodicSequences]
  exact congrArg _ (funext fun i => hn i)

/-- If the `m`-th state of `s` is the first state of `s'` on the phase cylinder, then `s'` is the
shift of `s` by `m` followed by a translation. -/
theorem exists_configurationShift_eq (h : T.IsPeriodicConfiguration p q s)
    (h' : T.IsPeriodicConfiguration p q s') {m : ℤ}
    (hm : T.configurationPhase s m = T.configurationPhase s' 0) :
    ∃ n : ℤ, TauCeti.configurationShift ℓ m n s = s' := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hm
  simp only [configurationPhase_def] at h₁ h₂
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_coe_iff_exists_zsmul.1 h₁.symm
  refine ⟨n, (h.configurationShift m n).eq_of_configurationState_zero_eq h' ?_⟩
  rw [zsmul_eq_mul] at hn
  simp only [configurationState_def, configurationShift_apply, chordAngle_add_int_mul]
  rw [zero_add, zero_add, add_comm 1 m, h₂]
  exact Prod.ext (by simp only; linarith) (by simp only [zero_add])

/-- **The least period.** For coprime `p` and `q`, every state of a periodic configuration of type
`(p, q)` has least period `q` on the phase cylinder. -/
theorem minimalPeriod_billiardMap (h : T.IsPeriodicConfiguration p q s) (hpq : p.Coprime q)
    (j : ℤ) : minimalPeriod T.billiardMap (T.configurationPhase s j) = q := by
  -- The state `x_j` of `s` is the state `x_0` of the shift of `s` by `j`.
  have ht := h.configurationShift j 0
  rw [← zero_add j, ← T.configurationPhase_configurationShift j 0 s]
  generalize TauCeti.configurationShift ℓ j 0 s = t at ht ⊢
  refine Nat.dvd_antisymm (ht.isPeriodicPt_billiardMap 0).minimalPeriod_dvd ?_
  have hm := iterate_minimalPeriod (f := T.billiardMap) (x := T.configurationPhase t 0)
  rw [ht.iterate_billiardMap_configurationPhase, zero_add] at hm
  obtain ⟨n, hn⟩ := ht.exists_configurationShift_eq ht hm
  obtain ⟨a, ha, -⟩ := (configurationShift_eq_self_iff (Fact.out : 0 < ℓ).ne' ht.q_pos hpq
    ht.mem_quasiPeriodicSequences).1 hn
  exact Int.natCast_dvd_natCast.1 ⟨a, by rw [ha, mul_comm]⟩

/-- **Two periodic configurations of type `(p, q)` give the same orbit** on the phase cylinder
exactly when they differ by a shift of the index and a translation by a multiple of `ℓ`. -/
theorem exists_iterate_billiardMap_eq_iff (h : T.IsPeriodicConfiguration p q s)
    (h' : T.IsPeriodicConfiguration p q s') :
    (∃ n : ℕ, T.billiardMap^[n] (T.configurationPhase s 0) = T.configurationPhase s' 0) ↔
      ∃ m n : ℤ, ∀ j : ℤ, s' j = s (j + m) + n * ℓ := by
  constructor
  · rintro ⟨m, hm⟩
    rw [h.iterate_billiardMap_configurationPhase, zero_add] at hm
    obtain ⟨n, rfl⟩ := h.exists_configurationShift_eq h' hm
    exact ⟨m, n, configurationShift_apply _ _ _⟩
  · rintro ⟨m, n, hs'⟩
    obtain rfl : s' = TauCeti.configurationShift ℓ m n s :=
      funext fun j => (hs' j).trans (configurationShift_apply m n s j).symm
    have hq : (1 : ℤ) ≤ q := by exact_mod_cast h.q_pos
    have hnonneg : 0 ≤ m + |m| * q := by
      nlinarith [neg_abs_le m, abs_nonneg m]
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnonneg
    refine ⟨a, ?_⟩
    rw [h.iterate_billiardMap_configurationPhase, zero_add, ← ha,
      T.configurationPhase_add_mul h.mem_quasiPeriodicSequences,
      configurationPhase_configurationShift, zero_add]

end IsPeriodicConfiguration

end ConvexTable

end TauCeti
