/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# The values of a root and of its coroot

For a root pairing over `ℤ`, the values of a root on the coweight lattice and the values of its
coroot on the weight lattice cannot all be even. Either family may be even on its own: the root of
`SL₂` and the coroot of `PGL₂` are divisible by two.

## Main results

* `RootPairing.eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero`: an element of
  an additive group annihilated by all values of a root and of its coroot is zero.
-/

public section

open Module

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y)

/-- An element of an additive group is zero if it is annihilated by all values of a root and all
values of its coroot. These values cannot all be even, since the root and its coroot pair to
two. -/
theorem eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero
    {G : Type*} [AddGroup G] {a : G} (i : ι)
    (hroot : ∀ y, P.root' i y • a = 0) (hcoroot : ∀ x, P.coroot' i x • a = 0) : a = 0 := by
  by_cases h : ∀ y, 2 ∣ P.root' i y
  · choose f hf using h
    let g : Dual ℤ Y :=
      { toFun := f
        map_add' := fun y z ↦ by
          have := (P.root' i).map_add y z
          rw [hf, hf y, hf z] at this
          omega
        map_smul' := fun n y ↦ by
          have := (P.root' i).map_smul n y
          rw [hf, hf y, smul_eq_mul, mul_left_comm] at this
          exact mul_left_cancel₀ two_ne_zero this }
    obtain ⟨x, hx⟩ := P.toPerfPair.surjective g
    have hone : P.coroot' i x = 1 := by
      have h₁ : P.coroot' i x = f (P.coroot i) := by
        simpa only [LinearMap.toPerfPair_apply, LinearMap.flip_apply, LinearMap.coe_mk,
          AddHom.coe_mk, g] using LinearMap.congr_fun hx (P.coroot i)
      have h₂ := hf (P.coroot i)
      rw [P.root'_coroot_eq_pairing, P.pairing_same] at h₂
      omega
    simpa [hone] using hcoroot x
  · push Not at h
    obtain ⟨y, hy⟩ := h
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hy)
    have htwo : (2 : ℤ) • a = 0 := by simpa using hroot (P.coroot i)
    simpa [hk, add_zsmul, mul_comm (2 : ℤ) k, mul_zsmul, htwo] using hroot y

end RootPairing
