/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Indivisible
public import TauCeti.LinearAlgebra.RootSystem.Restrict

/-!
# The roots that vanish on a vector

Let `P` be a root pairing with coweight space `N`, and let `v ∈ N`. The reflections in the roots
that vanish on `v` fix `v`, so they permute these roots, which therefore form a root pairing
`P.leviPairing v` on the same weight and coweight spaces. For the roots of a reductive group, it is
the root pairing of the Levi subgroup which centralizes `v`. The root pairing of a standard Levi
subgroup, for a subset of a base, is `RootPairing.Base.leviPairing`.

## Main definitions

* `RootPairing.leviPairing`: the root pairing of the roots that vanish on `v`.

## Main results

* `RootPairing.root'_reflectionPerm_apply_of_root'_eq_zero`: if `a` vanishes on `v`, then `s_a b`
  and `b` have the same value at `v`.
* `RootPairing.root'_eq_zero_of_root_eq_smul_add_smul`: a root that is a linear combination of two
  roots that vanish on `v` vanishes on `v`.
* `RootPairing.isIndivisible_leviPairing_iff`: a root that vanishes on `v` is indivisible among
  these roots if and only if it is indivisible.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (v : N)

variable {P v} in
/-- If the root `a` vanishes on `v`, then `s_a b` and `b` have the same value at `v`. -/
theorem root'_reflectionPerm_apply_of_root'_eq_zero {i : ι} (hi : P.root' i v = 0) (j : ι) :
    P.root' (P.reflectionPerm i j) v = P.root' j v := by
  simp only [root', root_reflectionPerm, reflection_apply] at hi ⊢
  simp [hi]

variable {P v} in
/-- A root that is a linear combination of two roots that vanish on `v` vanishes on `v`. -/
theorem root'_eq_zero_of_root_eq_smul_add_smul {i j k : ι} (hi : P.root' i v = 0)
    (hj : P.root' j v = 0) {p q : R} (h : P.root k = p • P.root i + q • P.root j) :
    P.root' k v = 0 := by
  simp only [root'] at hi hj ⊢
  simp [h, hi, hj]

/-- The root pairing of the roots that vanish on the vector `v` of the coweight space. -/
abbrev leviPairing : RootPairing {i // P.root' i v = 0} R M N :=
  P.restrictIdx (fun i ↦ P.root' i v = 0) fun _ hi j ↦ by
    rw [root'_reflectionPerm_apply_of_root'_eq_zero hi j]

variable {P v} in
/-- A root that vanishes on `v` is indivisible among the roots that vanish on `v` if and only if it
is indivisible. -/
@[simp]
theorem isIndivisible_leviPairing_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {i : {i // P.root' i v = 0}} :
    (P.leviPairing v).IsIndivisible i ↔ P.IsIndivisible i := by
  rw [isIndivisible_iff, isIndivisible_iff]
  refine ⟨fun hi j hj ↦ hi ⟨j, ?_⟩ (by simpa using hj), fun hi j hj ↦ hi j (by simpa using hj)⟩
  simpa [root', hj, NeZero.ne (2 : R)] using i.property

end RootPairing
