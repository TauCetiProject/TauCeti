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

/-- The root pairing of the roots that vanish on the vector `v` of the coweight space: the root
pairing on the same weight and coweight spaces, with the same pairing, whose roots are the roots
that vanish on `v` and whose coroots are their coroots. -/
def leviPairing : RootPairing {i // P.root' i v = 0} R M N :=
  P.restrictIdx (fun i ↦ P.root' i v = 0) fun _ hi j ↦ by
    rw [root'_reflectionPerm_apply_of_root'_eq_zero hi j]

/-- The root pairing of the roots that vanish on `v` is the restriction of `P` to these roots. -/
theorem leviPairing_def : P.leviPairing v =
    P.restrictIdx (fun i ↦ P.root' i v = 0) fun _ hi j ↦ by
      rw [root'_reflectionPerm_apply_of_root'_eq_zero hi j] :=
  (rfl)

@[simp]
theorem leviPairing_toLinearMap : (P.leviPairing v).toLinearMap = P.toLinearMap :=
  P.restrictIdx_toLinearMap _ _

@[simp]
theorem leviPairing_root (i : {i // P.root' i v = 0}) : (P.leviPairing v).root i = P.root i :=
  P.restrictIdx_root _ _ i

@[simp]
theorem leviPairing_coroot (i : {i // P.root' i v = 0}) :
    (P.leviPairing v).coroot i = P.coroot i :=
  P.restrictIdx_coroot _ _ i

@[simp]
theorem coe_leviPairing_reflectionPerm (i j : {i // P.root' i v = 0}) :
    ((P.leviPairing v).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  P.coe_restrictIdx_reflectionPerm _ _ i j

@[simp]
theorem leviPairing_pairing (i j : {i // P.root' i v = 0}) :
    (P.leviPairing v).pairing i j = P.pairing i j :=
  P.restrictIdx_pairing _ _ i j

@[simp]
theorem leviPairing_root' (i : {i // P.root' i v = 0}) :
    (P.leviPairing v).root' i = P.root' i :=
  P.restrictIdx_root' _ _ i

@[simp]
theorem leviPairing_coroot' (i : {i // P.root' i v = 0}) :
    (P.leviPairing v).coroot' i = P.coroot' i :=
  P.restrictIdx_coroot' _ _ i

@[simp]
theorem leviPairing_reflection (i : {i // P.root' i v = 0}) :
    (P.leviPairing v).reflection i = P.reflection i :=
  P.restrictIdx_reflection _ _ i

@[simp]
theorem leviPairing_coreflection (i : {i // P.root' i v = 0}) :
    (P.leviPairing v).coreflection i = P.coreflection i :=
  P.restrictIdx_coreflection _ _ i

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.leviPairing v).IsValuedIn S :=
  inferInstanceAs ((P.restrictIdx _ _).IsValuedIn S)

@[simp]
theorem leviPairing_pairingIn {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S]
    (i j : {i // P.root' i v = 0}) : (P.leviPairing v).pairingIn S i j = P.pairingIn S i j :=
  P.restrictIdx_pairingIn _ _ i j

instance [P.IsReduced] : (P.leviPairing v).IsReduced :=
  inferInstanceAs (P.restrictIdx _ _).IsReduced

instance [P.flip.IsReduced] : (P.leviPairing v).flip.IsReduced :=
  inferInstanceAs (P.restrictIdx _ _).flip.IsReduced

variable {P v} in
/-- A root that vanishes on `v` is indivisible among the roots that vanish on `v` if and only if it
is indivisible. -/
@[simp]
theorem isIndivisible_leviPairing_iff [NoZeroDivisors R] {i : {i // P.root' i v = 0}} :
    (P.leviPairing v).IsIndivisible i ↔ P.IsIndivisible i := by
  rw [isIndivisible_iff, isIndivisible_iff]
  refine ⟨fun hi j hj ↦ ?_, fun hi j hj ↦ hi j (by simpa using hj)⟩
  by_cases h2 : (2 : R) = 0
  · -- Here the root is zero, hence twice itself.
    exact hi i (by simpa [h2] using hj)
  · exact hi ⟨j, by simpa [root', hj, h2] using i.property⟩ (by simpa using hj)

end RootPairing
