/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# Root strings between roots in one orbit of a based automorphism

Let `b` be a base of a root pairing `P` and let `σ : P.Aut` be an automorphism permuting the simple
roots of `b`. Then `σ` preserves the height relative to `b`, so two roots `α` and `β` on one cycle
of `σ` have the same height. This file draws the consequences for the root string through such a
pair:

* `α - β` is never a root and `α + β` is never zero, because either would have height zero or
  force the common height to vanish;
* consequently the `α`-string through `β` starts at `β`, its length is `-⟨β, α^∨⟩`, and the
  Cartan integers of two distinct roots of one orbit are nonpositive;
* for `α ≠ β` the sum `α + β` is a root exactly when `α` and `β` are not orthogonal.

The last statement is the dichotomy behind the twisted root groups of the graph-twisted groups of
Lie type. When the roots of an orbit are pairwise orthogonal, no sum of two of them is a root, the
corresponding root subgroups commute, and the orbit is one class of the twisted root system. This
is the case for every based automorphism of a simply laced root system whose simple orbits are
pairwise orthogonal (Stembridge's Claim 4, `RootPairing.pairwise_isOrthogonal_orbitIndices`), which
gives `RootPairing.root_add_root_notMem_range_root_of_sameCycle_of_isSimplyLaced`. Otherwise an
orbit `{α, σ α}` with `α + σ α` a root occurs, which happens only for the chain reversal of type
`A₂ₙ` (`RootPairing.simpleOrbit_pairing_eq_zero_or_typeA_even`).

## Main results

* `RootPairing.Base.height_eq_of_sameCycle`: roots on one cycle have the same height.
* `RootPairing.root_sub_root_notMem_range_root_of_sameCycle`,
  `RootPairing.root_add_root_ne_zero_of_sameCycle`: the difference of two roots on one cycle is not
  a root and their sum is not zero.
* `RootPairing.chainBotCoeff_eq_zero_of_sameCycle`,
  `RootPairing.chainTopCoeff_eq_neg_pairingIn_of_sameCycle`: the root string through two roots on
  one cycle.
* `RootPairing.root_add_root_mem_range_root_iff_of_sameCycle`: the sum of two distinct roots on one
  cycle is a root exactly when their pairing is nonzero.
* `RootPairing.root_add_root_notMem_range_root_of_sameCycle_of_isSimplyLaced`: under the
  hypotheses of Stembridge's Claim 4, no sum of two roots on one cycle is a root.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 13.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claim 4.
-/

public section

namespace RootPairing

open Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

section Height

variable [CharZero R] {b : P.Base} {σ : P.Aut} {i j : ι}

variable (b) in
/-- **Roots on one cycle of a based automorphism have the same height.** -/
theorem Base.height_eq_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : b.height i = b.height j :=
  h.apply_eq_of_apply_eq (σ.toHom.height_indexEquiv hσ)

variable (b) in
/-- Roots on one cycle of a based automorphism are both positive or both negative. -/
theorem Base.isPos_iff_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : b.IsPos i ↔ b.IsPos j := by
  rw [Base.isPos_iff, Base.isPos_iff, b.height_eq_of_sameCycle hσ h]

/-- **The difference of two roots on one cycle of a based automorphism is not a root**: it would
have height zero. -/
theorem root_sub_root_notMem_range_root_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j) :
    P.root i - P.root j ∉ range P.root := by
  rintro ⟨k, hk⟩
  apply b.height_ne_zero k
  rw [b.height_sub hk, b.height_eq_of_sameCycle hσ h, sub_self]

/-- **Two roots on one cycle of a based automorphism are not opposite**: opposite roots have
opposite nonzero heights. -/
theorem root_add_root_ne_zero_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j) :
    P.root i + P.root j ≠ 0 := by
  intro h0
  have hj : P.root j = P.root i + (-2 : ℤ) • P.root i := by
    rw [neg_smul, two_smul, eq_neg_of_add_eq_zero_right h0]
    abel
  have hheight := b.height_add_zsmul hj
  have hne := b.height_ne_zero i
  rw [← b.height_eq_of_sameCycle hσ h, smul_eq_mul] at hheight
  lia

/-- Two distinct roots on one cycle of a based automorphism of a reduced root pairing are linearly
independent, since they are not opposite. -/
theorem linearIndependent_root_of_sameCycle [P.IsReduced]
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) (hij : i ≠ j) :
    LinearIndependent R ![P.root i, P.root j] :=
  IsReduced.linearIndependent P hij fun hneg ↦
    root_add_root_ne_zero_of_sameCycle hσ h (by rw [hneg, neg_add_cancel])

end Height

section Chain

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] {b : P.Base} {σ : P.Aut}
  {i j : ι}

/-- The root string through two roots on one cycle of a based automorphism starts at the given
root, since their difference is not a root. -/
theorem chainBotCoeff_eq_zero_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : P.chainBotCoeff i j = 0 :=
  chainBotCoeff_eq_zero_iff.mpr <| .inr <|
    root_sub_root_notMem_range_root_of_sameCycle hσ h.symm

/-- The Cartan integer of two distinct roots on one cycle of a based automorphism is nonpositive:
otherwise their difference would be a root. -/
theorem pairingIn_nonpos_of_sameCycle (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) (hij : i ≠ j) : P.pairingIn ℤ i j ≤ 0 :=
  not_lt.mp fun hpos ↦ root_sub_root_notMem_range_root_of_sameCycle hσ h <|
    P.root_sub_root_mem_of_pairingIn_pos hpos hij

variable [P.IsReduced]

/-- **The root string through two distinct roots on one cycle of a based automorphism.** The
`α`-string through `β` starts at `β`, so its length is the negative of the Cartan integer
`⟨β, α^∨⟩`. -/
theorem chainTopCoeff_eq_neg_pairingIn_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j)
    (hij : i ≠ j) : (P.chainTopCoeff i j : ℤ) = -P.pairingIn ℤ j i := by
  have hsub := chainBotCoeff_sub_chainTopCoeff (linearIndependent_root_of_sameCycle hσ h hij)
  rw [chainBotCoeff_eq_zero_of_sameCycle hσ h] at hsub
  lia

/-- **The sum of two distinct roots on one cycle of a based automorphism is a root exactly when
the two roots are not orthogonal.** This separates the orbits whose root subgroups commute from
the orbits `{α, σ α}` with `α + σ α` a root, which occur for the chain reversal of type `A₂ₙ`. -/
theorem root_add_root_mem_range_root_iff_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j)
    (hij : i ≠ j) : P.root i + P.root j ∈ range P.root ↔ P.pairing i j ≠ 0 := by
  have hli := linearIndependent_root_of_sameCycle hσ h.symm hij.symm
  have htop := chainTopCoeff_eq_neg_pairingIn_of_sameCycle hσ h.symm hij.symm
  have hzero : P.chainTopCoeff j i = 0 ↔ P.root i + P.root j ∉ range P.root := by
    rw [chainTopCoeff_eq_zero_iff]
    tauto
  rw [← P.algebraMap_pairingIn ℤ, Ne, FaithfulSMul.algebraMap_eq_zero_iff, ← not_iff_not, not_not,
    ← hzero]
  lia

/-- No sum of two roots on one cycle of a based automorphism of a reduced root pairing is a root,
provided the two roots are orthogonal when they are distinct. -/
theorem root_add_root_notMem_range_root_of_sameCycle
    (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support) (h : Equiv.Perm.SameCycle σ.indexEquiv i j)
    (hpair : i ≠ j → P.pairing i j = 0) : P.root i + P.root j ∉ range P.root := by
  intro hmem
  have hij : i ≠ j :=
    ((IsReduced.linearIndependent_iff P).mp (P.linearIndependent_of_add_mem_range_root' hmem)).1
  exact (root_add_root_mem_range_root_iff_of_sameCycle hσ h hij).mp hmem (hpair hij)

end Chain

section Ordered

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
  {b : P.Base} {σ : P.Aut}

/-- **No sum of two roots in one orbit of a folding automorphism is a root.** Let `σ` be a based
automorphism of a simply laced root system whose simple orbits are pairwise orthogonal. By
Stembridge's Claim 4 every `σ`-orbit of roots is pairwise orthogonal, so the sum of two roots of
one orbit is not a root. -/
theorem root_add_root_notMem_range_root_of_sameCycle_of_isSimplyLaced
    (hsl : b.cartanMatrix.IsSimplyLaced) (hσ : ∀ k ∈ b.support, σ.indexEquiv k ∈ b.support)
    (horth : ∀ i ∈ b.support, ∀ j ∈ P.orbitIndices σ i, i ≠ j → P.pairing i j = 0) {i j : ι}
    (h : Equiv.Perm.SameCycle σ.indexEquiv i j) : P.root i + P.root j ∉ range P.root :=
  root_add_root_notMem_range_root_of_sameCycle hσ h fun hij ↦
    P.pairing_eq_zero_of_mem_orbitIndices b σ hsl hσ horth (P.self_mem_orbitIndices σ i)
      (mem_orbitIndices.mpr h) hij

end Ordered

end RootPairing
