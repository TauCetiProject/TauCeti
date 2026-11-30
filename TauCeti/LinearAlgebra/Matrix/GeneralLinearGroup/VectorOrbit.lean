/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Orbits and stabilizers of vectors under `GL n R`

This file studies the standard action of `GL n R` on `n → R` by matrix-vector multiplication:

* `Matrix.GeneralLinearGroup.exists_smul_single`: over a ring `R`, any vector `v : n → R` with a
  unit entry is `g • Pi.single i 1` for some `g : GL n R`.
* `Matrix.GeneralLinearGroup.orbit_eq_compl_zero`: over a division ring `D`, the `GL n D`-orbit of
  any nonzero vector `u : n → D` is `{0}ᶜ`.
* `Matrix.GeneralLinearGroup.index_stabilizer_eq`: over a division ring `D`, the stabilizer in
  `GL n D` of a nonzero vector `u : n → D` has index `Nat.card D ^ Fintype.card n - 1` (which is
  `0` when `D` is infinite).
-/

public section

namespace Matrix.GeneralLinearGroup

open Matrix MulAction

private lemma updateCol_one_mul_eq_one {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (j : n) {a b : n → R} (hj : a j * b j = 1) (h : ∀ r ≠ j, a r * b j + b r = 0) :
    updateCol (1 : Matrix n n R) j a * updateCol 1 j b = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases eq_or_ne c j with rfl | hc
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hsum : ∑ x ∈ Finset.univ.erase c,
        updateCol (1 : Matrix n n R) c a r x * updateCol (1 : Matrix n n R) c b x c =
        if r = c then 0 else b r := by
      split_ifs with hr
      · subst hr
        exact Finset.sum_eq_zero fun x hx ↦ by
          simp [Finset.ne_of_mem_erase hx, (Finset.ne_of_mem_erase hx).symm]
      · rw [Finset.sum_eq_single r]
        · simp [hr]
        · intro x hx hxr
          simp [Finset.ne_of_mem_erase hx, Ne.symm hxr]
        · simp [hr]
    rw [hsum]
    split_ifs with hr
    · subst hr; simpa [updateCol_apply] using hj
    · simpa [updateCol_apply] using h r hr
  · rw [Finset.sum_eq_single c]
    · simp [hc, Matrix.one_apply]
    · intro x _ hxc
      simp [updateCol_apply, hc, Matrix.one_apply, hxc]
    · simp

/-- Over a ring, a vector with a unit entry is, for any `i`, the `i`-th column `g • Pi.single i 1`
of an invertible matrix `g : GL n R`. -/
theorem exists_smul_single {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    {v : n → R} (hv : ∃ j : n, IsUnit (v j)) (i : n) :
    ∃ g : GL n R, g • Pi.single i 1 = v := by
  obtain ⟨j, u, hu⟩ := hv
  let w : n → R := fun k ↦ if k = j then (↑u⁻¹ : R) else -v k * (↑u⁻¹ : R)
  have hAB : updateCol (1 : Matrix n n R) j v * updateCol 1 j w = 1 :=
    updateCol_one_mul_eq_one j (by simp [w, ← hu]) (fun r hr ↦ by simp [w, hr])
  have hBA : updateCol (1 : Matrix n n R) j w * updateCol 1 j v = 1 :=
    updateCol_one_mul_eq_one j (by simp [w, ← hu]) (fun r hr ↦ by simp [w, hr, ← hu, mul_assoc])
  let s : GL n R := ⟨Matrix.swap R j i, Matrix.swap R j i, swap_mul_self j i, swap_mul_self j i⟩
  refine ⟨⟨_, _, hAB, hBA⟩ * s, funext fun k ↦ ?_⟩
  simp [s, Units.smul_def]

/-- Over a division ring, the `GL n D`-orbit of any nonzero vector `u : n → D` is the set of all
nonzero vectors `{0}ᶜ`. -/
theorem orbit_eq_compl_zero {D n : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]
    {u : n → D} (hu : u ≠ 0) :
    orbit (GL n D) u = {0}ᶜ := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hu
  have h_mem (v : n → D) (hv : v ≠ 0) : v ∈ orbit (GL n D) (Pi.single j 1 : n → D) :=
    exists_smul_single (by simpa [Function.ne_iff] using hv) j
  rw [orbit_eq_iff.2 (h_mem u hu)]
  exact subset_antisymm (by simp [mem_orbit_iff, smul_eq_zero_iff_eq]) h_mem

/-- Over a division ring `D`, the stabilizer in `GL n D` of a nonzero vector `u : n → D` has index
`Nat.card D ^ Fintype.card n - 1`, the number of nonzero vectors in `n → D` (and `0` when `D` is
infinite). -/
theorem index_stabilizer_eq {D n : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]
    {u : n → D} (hu : u ≠ 0) :
    (stabilizer (GL n D) u).index = Nat.card D ^ Fintype.card n - 1 := by
  rw [index_stabilizer, orbit_eq_compl_zero hu]
  by_cases hD : Finite D
  · rw [Set.ncard_compl]
    simp [Nat.card_fun]
  · have : Infinite D := not_finite_iff_infinite.mp hD
    obtain ⟨j, -⟩ := Function.ne_iff.1 hu
    have : Nonempty n := ⟨j⟩
    have hinf : ({0}ᶜ : Set (n → D)).Infinite := (Set.finite_singleton 0).infinite_compl
    rw [hinf.ncard, Nat.card_eq_zero_of_infinite, zero_pow Fintype.card_ne_zero]
    rfl

end Matrix.GeneralLinearGroup
