/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Group.Units.Basic

/-!
# Intertwining two cocycles on a single orbit

Suppose the forward orbit of a point under an injective map covers the base. An
intertwiner of the two first-return products extends uniquely to a family intertwining
the generators, provided the source factors are units. In particular a change of basis
at one vertex of a cycle determines a compatible change of basis at every vertex.

The order of the factors matters. In the absence of a positive return the minimal
period is zero and there is no condition on the initial value.
-/

public section

namespace TauCeti

open Function

variable {Ω M : Type*} [Monoid M] {T : Ω → Ω} {A B : Ω → M} {x : Ω}

/-- An intertwining identity for the generators persists for ordered products. -/
theorem cocycle_intertwine {u : Ω → M} (hu : ∀ y, u (T y) * A y = B y * u y)
    (n : ℕ) (x : Ω) : u (T^[n] x) * cocycle A T n x = cocycle B T n x * u x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycle_succ, cocycle_succ, iterate_succ_apply', ← mul_assoc, hu, mul_assoc, ih,
      mul_assoc]

private theorem intertwine_return {c : M}
    (hc : c * cocycle A T (minimalPeriod T x) x = cocycle B T (minimalPeriod T x) x * c)
    {n : ℕ} (hn : IsPeriodicPt T n x) :
    c * cocycle A T n x = cocycle B T n x * c := by
  obtain ⟨k, rfl⟩ := hn.minimalPeriod_dvd
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, cocycle_add, cocycle_add, iterate_minimalPeriod,
      ← mul_assoc, ih, mul_assoc, hc, mul_assoc]

/-- On a single forward orbit with injective dynamics, a prescribed initial value
extends uniquely if and only if it intertwines the first-return products. -/
theorem existsUnique_intertwiner_iff (hT : Injective T)
    (hx : ∀ y, ∃ n : ℕ, T^[n] x = y) (hA : ∀ y, IsUnit (A y)) (c : M) :
    (∃! u : Ω → M, u x = c ∧ ∀ y, u (T y) * A y = B y * u y) ↔
      c * cocycle A T (minimalPeriod T x) x = cocycle B T (minimalPeriod T x) x * c := by
  constructor
  · rintro ⟨u, ⟨rfl, hu⟩, _⟩
    simpa only [iterate_minimalPeriod] using cocycle_intertwine hu (minimalPeriod T x) x
  intro hc
  have ha (n : ℕ) : IsUnit (cocycle A T n x) := isUnit_cocycle fun _ _ ↦ hA _
  let v (n : ℕ) := cocycle B T n x * c * ↑(ha n).unit⁻¹
  have hv (n : ℕ) : v n * cocycle A T n x = cocycle B T n x * c := by
    simp [v, mul_assoc]
  have same (i j : ℕ) (h : T^[i] x = T^[j] x) : v i = v j := by
    wlog hij : i ≤ j generalizing i j
    · exact (this j i h.symm (le_of_not_ge hij)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [iterate_add_apply] at h
    have hk : IsPeriodicPt T k x := (hT.iterate i) h.symm
    apply (ha (i + k)).mul_left_inj.mp
    rw [hv, Nat.add_comm, cocycle_add, cocycle_add, hk.eq, ← mul_assoc, hv, mul_assoc,
      intertwine_return hc hk, mul_assoc]
  choose t ht using fun y ↦ hx y
  let u y := v (t y)
  have he (n : ℕ) : u (T^[n] x) = v n := same _ _ (ht _)
  have h0 : u x = c := (he 0).trans (by simpa using hv 0)
  refine ⟨u, ⟨h0, ?_⟩, ?_⟩
  · intro y
    obtain ⟨n, rfl⟩ := hx y
    apply (ha n).mul_left_inj.mp
    rw [← iterate_succ_apply' T n x, he, he, mul_assoc, ← cocycle_succ, hv, cocycle_succ, mul_assoc,
      mul_assoc, hv]
  · rintro w ⟨hw, hw'⟩
    funext y
    obtain ⟨n, rfl⟩ := hx y
    apply (ha n).mul_left_inj.mp
    rw [he, hv, cocycle_intertwine hw', hw]

section Finite

variable [Fintype Ω]

/-- For commuting factors a full turn around a finite orbit is the product over
all vertices of the orbit. -/
theorem cocycle_minimalPeriod_eq_prod {N : Type*} [CommMonoid N] (a : Ω → N)
    (hT : Injective T) (hx : ∀ y, ∃ n : ℕ, T^[n] x = y) :
    cocycle a T (minimalPeriod T x) x = ∏ y, a y := by
  have he (n : ℕ) : cocycle a T n x = ∏ i ∈ Finset.range n, a (T^[i] x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [cocycle_succ, ih, Finset.prod_range_succ, mul_comm]
  rw [he]
  refine Finset.prod_bij (fun i _ ↦ T^[i] x) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi j hj
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj)).mp
  · intro y _
    obtain ⟨n, rfl⟩ := hx y
    have hp := minimalPeriod_pos_of_mem_periodicPts (hT.mem_periodicPts x)
    exact ⟨_, Finset.mem_range.mpr (Nat.mod_lt n hp), iterate_mod_minimalPeriod_eq⟩

/-- With commuting coefficients the initial value need not be cancellable. The two
products must agree after multiplication by that value. -/
theorem existsUnique_intertwiner_iff_mul_prod {N : Type*} [CommMonoid N] (a b : Ω → N)
    (hT : Injective T) (hx : ∀ y, ∃ n : ℕ, T^[n] x = y) (ha : ∀ y, IsUnit (a y)) (c : N) :
    (∃! u : Ω → N, u x = c ∧ ∀ y, u (T y) * a y = b y * u y) ↔
      c * ∏ y, a y = c * ∏ y, b y := by
  rw [existsUnique_intertwiner_iff hT hx ha, cocycle_minimalPeriod_eq_prod a hT hx,
    cocycle_minimalPeriod_eq_prod b hT hx, mul_comm _ c]

/-- Two systems of commuting invertible weights on one finite cycle differ by a
unique change of frame with prescribed initial value precisely when their products agree. -/
theorem existsUnique_intertwiner_iff_prod {N : Type*} [CommGroup N] (a b : Ω → N)
    (hT : Injective T) (hx : ∀ y, ∃ n : ℕ, T^[n] x = y) (c : N) :
    (∃! u : Ω → N, u x = c ∧ ∀ y, u (T y) * a y = b y * u y) ↔
      ∏ y, a y = ∏ y, b y := by
  rw [existsUnique_intertwiner_iff_mul_prod a b hT hx (fun _ ↦ Group.isUnit _), mul_right_inj]

end Finite

end TauCeti
