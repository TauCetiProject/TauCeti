/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.Restrict
public import Mathlib.LinearAlgebra.RootSystem.Chain

/-!
# Root relations inside an irreducible component

Root strings stay in a single irreducible component.
`RootPairing.ambientComponentPairing` restricts root indices while retaining the ambient modules
and pairing. For roots in the component, membership in integer root strings and both ascending
and descending root-string lengths agree with those in the original root pairing.
These comparisons do not require an integral splitting of the ambient weight or coweight lattice.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The roots and coroots of one component, retaining the full ambient modules and pairing.
Unlike `RootPairing.componentPairing`, this construction needs no field or integral splitting. -/
noncomputable def ambientComponentPairing (P : RootPairing ι R M N) (C : P.Component) :
    RootPairing C.supp R M N :=
  P.restrictIdx (· ∈ C.supp) fun i _ j ↦ by
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, componentOf_reflectionPerm]

variable (P : RootPairing ι R M N) (C : P.Component)

/-- The root pairing of a component on the ambient spaces is the restriction of `P` to the roots of
this component. -/
theorem ambientComponentPairing_def : P.ambientComponentPairing C =
    P.restrictIdx (· ∈ C.supp) fun i _ j ↦ by
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, componentOf_reflectionPerm] :=
  (rfl)

@[simp] theorem ambientComponentPairing_root (i : C.supp) :
    (P.ambientComponentPairing C).root i = P.root i := P.restrictIdx_root _ _ i

@[simp] theorem ambientComponentPairing_coroot (i : C.supp) :
    (P.ambientComponentPairing C).coroot i = P.coroot i := P.restrictIdx_coroot _ _ i

@[simp] theorem ambientComponentPairing_toLinearMap :
    (P.ambientComponentPairing C).toLinearMap = P.toLinearMap := P.restrictIdx_toLinearMap _ _

@[simp] theorem ambientComponentPairing_pairing (i j : C.supp) :
    (P.ambientComponentPairing C).pairing i j = P.pairing i j := P.restrictIdx_pairing _ _ i j

@[simp] theorem coe_ambientComponentPairing_reflectionPerm (i j : C.supp) :
    ((P.ambientComponentPairing C).reflectionPerm i j : ι) = P.reflectionPerm i j :=
  P.coe_restrictIdx_reflectionPerm _ _ i j

instance {S : Type*} [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.ambientComponentPairing C).IsValuedIn S :=
  inferInstanceAs ((P.restrictIdx _ _).IsValuedIn S)

@[simp] theorem ambientComponentPairing_pairingIn {S : Type*} [CommRing S] [Algebra S R]
    [P.IsValuedIn S] (i j : C.supp) :
    (P.ambientComponentPairing C).pairingIn S i j = P.pairingIn S i j :=
  P.restrictIdx_pairingIn _ _ i j

section Components

variable [NeZero (2 : R)]

/-- Restricting root indices to a component preserves membership in its integer root strings. -/
theorem ambientComponentPairing_root_add_zsmul_mem_range_iff
    (i j : C.supp) (z : ℤ) :
    (P.ambientComponentPairing C).root j + z • (P.ambientComponentPairing C).root i ∈
        range (P.ambientComponentPairing C).root ↔
      P.root j + z • P.root i ∈ range P.root := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [ambientComponentPairing_root] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨k, (componentOf_eq_of_root_eq_add_zsmul hk).trans j.property⟩,
      by simpa only [ambientComponentPairing_root] using hk⟩

/-- Restricting root indices to a component preserves membership of root sums. -/
theorem ambientComponentPairing_root_add_mem_range_iff (i j : C.supp) :
    (P.ambientComponentPairing C).root i + (P.ambientComponentPairing C).root j ∈
        range (P.ambientComponentPairing C).root ↔ P.root i + P.root j ∈ range P.root := by
  simpa using P.ambientComponentPairing_root_add_zsmul_mem_range_iff C j i 1

end Components

section Crystallographic

variable [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic]

/-- Restricting root indices to a component preserves ascending string lengths. -/
@[simp] theorem ambientComponentPairing_chainTopCoeff (i j : C.supp) :
    (P.ambientComponentPairing C).chainTopCoeff i j = P.chainTopCoeff i j := by
  by_cases h : LinearIndependent R ![P.root i, P.root j]
  · rw [(P.ambientComponentPairing C).chainTopCoeff_eq_sSup
        (by simpa only [ambientComponentPairing_root] using h), P.chainTopCoeff_eq_sSup h]
    congr 1
    ext n
    simpa only [mem_ofPred_eq, ← natCast_zsmul] using
      P.ambientComponentPairing_root_add_zsmul_mem_range_iff C i j n
  · rw [(P.ambientComponentPairing C).chainTopCoeff_of_not_linearIndependent
        (by simpa only [ambientComponentPairing_root] using h),
      P.chainTopCoeff_of_not_linearIndependent h]

/-- Restricting root indices to a component preserves descending string lengths. -/
@[simp] theorem ambientComponentPairing_chainBotCoeff (i j : C.supp) :
    (P.ambientComponentPairing C).chainBotCoeff i j = P.chainBotCoeff i j := by
  rw [← (P.ambientComponentPairing C).chainTopCoeff_reflectionPerm_left,
    ambientComponentPairing_chainTopCoeff, coe_ambientComponentPairing_reflectionPerm,
    P.chainTopCoeff_reflectionPerm_left]

end Crystallographic

end RootPairing
