/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Dynamics.Billiard.ConvexTable.Perimeter

/-!
# Periodic configurations and periodic billiard orbits

Let `γ` be a convex table of perimeter `ℓ` with billiard lift `F`
(`TauCeti.ConvexTable.billiardLift`) and billiard map on the phase cylinder
(`TauCeti.ConvexTable.billiardMap`). A sequence of parameters `s` gives the states
`x_j = (s_j, δ_j)`, where `δ_j ∈ (0, π)` is the angle from the tangent at `γ(s_j)` to the chord from
`γ(s_j)` to `γ(s_{j+1})` (`TauCeti.ConvexTable.chordAngle`,
`TauCeti.ConvexTable.configurationState`). For a periodic configuration of type `(p, q)`
(`TauCeti.ConvexTable.IsPeriodicConfiguration`):

* `F(x_j) = x_{j+1}`
  (`TauCeti.ConvexTable.IsPeriodicConfiguration.billiardLift_configurationState`) and
  `F^q(x_0) = x_0 + (p ℓ, 0)`
  (`TauCeti.ConvexTable.IsPeriodicConfiguration.iterate_billiardLift_configurationState_zero`);
* for coprime `p` and `q`, the state `x_0` has least period `q` on the phase cylinder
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

/-! ### The angle of a chord -/

/-- The angle in `(0, π)` from the unit tangent at `γ(s)` to the chord from `γ(s)` to `γ(t)`. -/
def chordAngle (s t : ℝ) : ℝ := Real.arccos ⟪deriv T s, T.chordDir s t⟫

theorem chordAngle_def (s t : ℝ) :
    T.chordAngle s t = Real.arccos ⟪deriv T s, T.chordDir s t⟫ :=
  (rfl)

theorem cos_chordAngle (s t : ℝ) :
    Real.cos (T.chordAngle s t) = ⟪deriv T s, T.chordDir s t⟫ :=
  have h := T.inner_deriv_chordDir_left_mem_Ioo s t
  Real.cos_arccos h.1.le h.2.le

theorem chordAngle_mem_Ioo (s t : ℝ) : T.chordAngle s t ∈ Ioo 0 Real.pi :=
  have h := T.inner_deriv_chordDir_left_mem_Ioo s t
  ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

theorem chordAngle_add_int_mul (s t : ℝ) (m n : ℤ) :
    T.chordAngle (s + m * ℓ) (t + n * ℓ) = T.chordAngle s t := by
  rw [chordAngle_def, chordAngle_def, chordDir_add_int_mul, T.periodic_deriv.int_mul m s]

/-- The chord leaving `γ(s)` towards `γ(t)` exits at `γ(t)`. -/
theorem exitParam_chordAngle {s t : ℝ} (ht : t ∈ Ioo s (s + ℓ)) :
    T.exitParam s (T.chordAngle s t) = t := by
  rw [exitParam_eq_nextParam T (T.chordAngle_mem_Ioo s t), cos_chordAngle]
  rw [← T.toStrictConvexBilliardTable_period] at ht
  rw [T.toStrictConvexBilliardTable.nextParam_eq_iff_deriv_generatingFunction_left_eq
    (T.inner_deriv_chordDir_left_mem_Ioo s t) ht, ← chordDir_toStrictConvexBilliardTable]
  exact (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_left
    (T.toStrictConvexBilliardTable.apply_ne_of_mem_Ioo ht)).deriv

/-- **The billiard lift along a chord**: the state at `γ(s)` pointing to `γ(t)` is sent to the state
at `γ(t)` whose tangential component is that of the incoming chord. -/
theorem billiardLift_chordAngle {s t : ℝ} (ht : t ∈ Ioo s (s + ℓ)) :
    T.billiardLift (s, T.chordAngle s t) = (t, Real.arccos ⟪deriv T t, T.chordDir s t⟫) := by
  have hδ := T.chordAngle_mem_Ioo s t
  have h₁ : (T.billiardLift (s, T.chordAngle s t)).1 = t := by
    rw [T.billiardLift_fst hδ, T.exitParam_chordAngle ht]
  have h₂ := T.hasDerivAt_chordLength_right (s := s) hδ
  rw [h₁] at h₂
  have hmem := T.billiardLift_snd_mem_Ioo (s := s) hδ
  refine Prod.ext h₁ ?_
  rw [← h₂.unique (T.hasDerivAt_chordLength_snd ht), Real.arccos_cos hmem.1.le hmem.2.le]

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
    T.configurationPhase s j ∈ (univ : Set (AddCircle ℓ)) ×ˢ Ioo 0 Real.pi :=
  ⟨mem_univ _, T.chordAngle_mem_Ioo _ _⟩

/-- Shifts and translations of a configuration only relabel its states on the phase cylinder. -/
theorem configurationPhase_configurationShift (m n : ℤ) (s : ℤ → ℝ) (j : ℤ) :
    T.configurationPhase (configurationShift ℓ m n s) j = T.configurationPhase s (j + m) := by
  have h : ((s (j + m) + n * ℓ : ℝ) : AddCircle ℓ) = s (j + m) := by
    rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  simp only [configurationPhase_def, configurationShift_apply, chordAngle_add_int_mul, h,
    add_right_comm j 1 m]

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
  rw [configurationState_def, T.billiardLift_chordAngle (h.mem_birkhoffConfigurations.2 j), h',
    configurationState_def, chordAngle_def]

theorem iterate_billiardLift_configurationState (h : T.IsPeriodicConfiguration p q s) (j : ℤ)
    (n : ℕ) : T.billiardLift^[n] (T.configurationState s j) = T.configurationState s (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, h.billiardLift_configurationState, Nat.cast_succ, add_assoc]

/-- **A periodic configuration of type `(p, q)` gives a periodic orbit of type `(p, q)`**:
`F^q(x_0) = x_0 + (p ℓ, 0)`. -/
theorem iterate_billiardLift_configurationState_zero (h : T.IsPeriodicConfiguration p q s) :
    T.billiardLift^[q] (T.configurationState s 0) = T.configurationState s 0 + (p * ℓ, 0) := by
  have h₀ := h.mem_birkhoffConfigurations.1 0
  have h₁ := h.mem_birkhoffConfigurations.1 1
  have ha := T.chordAngle_add_int_mul (s 0) (s 1) p p
  rw [Int.cast_natCast, ← h₀, ← h₁, zero_add] at ha
  rw [h.iterate_billiardLift_configurationState, configurationState_def, configurationState_def,
    zero_add, zero_add, add_comm (q : ℤ) 1, ha, Prod.mk_add_mk, add_zero, ← h₀, zero_add]

theorem billiardMap_configurationPhase (h : T.IsPeriodicConfiguration p q s) (j : ℤ) :
    T.billiardMap (T.configurationPhase s j) = T.configurationPhase s (j + 1) := by
  have h' := h.billiardLift_configurationState j
  rw [configurationState_def] at h'
  rw [configurationPhase_def, T.billiardMap_mk _ (T.chordAngle_mem_Ioo _ _), h',
    configurationState_def, configurationPhase_def]

theorem iterate_billiardMap_configurationPhase (h : T.IsPeriodicConfiguration p q s) (j : ℤ)
    (n : ℕ) : T.billiardMap^[n] (T.configurationPhase s j) = T.configurationPhase s (j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, h.billiardMap_configurationPhase, Nat.cast_succ, add_assoc]

theorem isPeriodicPt_billiardMap (h : T.IsPeriodicConfiguration p q s) (j : ℤ) :
    IsPeriodicPt T.billiardMap q (T.configurationPhase s j) := by
  have := T.configurationPhase_add_mul h.mem_birkhoffConfigurations.1 j 1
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
    exact congrArg Prod.fst this
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.pos.ne'
  ext j
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hq)
  have hj : j = i + j / q * q := by rw [← hi, Int.emod_add_ediv_mul]
  rw [hj, apply_add_mul_of_mem_quasiPeriodicSequences h.mem_birkhoffConfigurations.1,
    apply_add_mul_of_mem_quasiPeriodicSequences h'.mem_birkhoffConfigurations.1, hn]

/-- If the `m`-th state of `s` is the first state of `s'` on the phase cylinder, then `s'` is the
shift of `s` by `m` followed by a translation. -/
theorem exists_configurationShift_eq (h : T.IsPeriodicConfiguration p q s)
    (h' : T.IsPeriodicConfiguration p q s') {m : ℤ}
    (hm : T.configurationPhase s m = T.configurationPhase s' 0) :
    ∃ n : ℤ, TauCeti.configurationShift ℓ m n s = s' := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hm
  simp only [configurationPhase_def] at h₁ h₂
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff ℓ).1
    (show ((s' 0 - s m : ℝ) : AddCircle ℓ) = 0 by rw [AddCircle.coe_sub, h₁, sub_self])
  refine ⟨n, (h.configurationShift m n).eq_of_configurationState_zero_eq h' ?_⟩
  rw [zsmul_eq_mul] at hn
  simp only [configurationState_def, configurationShift_apply, chordAngle_add_int_mul]
  rw [zero_add, zero_add, add_comm 1 m, h₂]
  exact Prod.ext (by simp only; linarith) (by simp only [zero_add])

/-- **The least period.** For coprime `p` and `q`, the orbit of a periodic configuration of type
`(p, q)` has least period `q` on the phase cylinder. -/
theorem minimalPeriod_billiardMap (h : T.IsPeriodicConfiguration p q s) (hpq : p.Coprime q) :
    minimalPeriod T.billiardMap (T.configurationPhase s 0) = q := by
  refine Nat.dvd_antisymm (h.isPeriodicPt_billiardMap 0).minimalPeriod_dvd ?_
  have hm := iterate_minimalPeriod (f := T.billiardMap) (x := T.configurationPhase s 0)
  rw [h.iterate_billiardMap_configurationPhase, zero_add] at hm
  obtain ⟨n, hn⟩ := h.exists_configurationShift_eq h hm
  obtain ⟨a, ha, -⟩ := (configurationShift_eq_self_iff (Fact.out : 0 < ℓ).ne' h.pos hpq
    h.mem_birkhoffConfigurations.1).1 hn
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
    have hq : (1 : ℤ) ≤ q := by exact_mod_cast h.pos
    have hnonneg : 0 ≤ m + |m| * q := by
      nlinarith [neg_abs_le m, abs_nonneg m]
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnonneg
    refine ⟨a, ?_⟩
    rw [h.iterate_billiardMap_configurationPhase, zero_add, ← ha,
      T.configurationPhase_add_mul h.mem_birkhoffConfigurations.1,
      configurationPhase_configurationShift, zero_add]

end IsPeriodicConfiguration

end ConvexTable

end TauCeti
