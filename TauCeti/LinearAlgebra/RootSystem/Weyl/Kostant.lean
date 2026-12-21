/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.RightCoset
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep

/-!
# Kostant's cone criterion and the cone of weights dominant for a Levi subgroup

Let `b` be a base of a finite reduced crystallographic root pairing over a linearly ordered ring,
and `J` a set of simple roots, with Levi subgroup `M` and Weyl group
`W_M = (weylCoxeterSystem P b).parabolic J`. Kostant's representatives `^MW` are the minimal
elements of the cosets `W_M w`, the `w` with `(weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹`,
that is with `w⁻¹ αⱼ > 0` for every simple root `αⱼ` of `M`
(`TauCeti.isMinimalCosetRep_iff_forall_mem_isPos`). The Weyl group acts on weights on the left,
and the chamber of `w` is `w C = TauCeti.weylChamber P b w`, for `C` the dominant chamber.

* **Kostant's cone criterion**: the chamber `w C` lies in the cone `X^{+,M}` of weights dominant
  for `M` (`RootPairing.leviDominantChamber`) exactly when `w ∈ ^MW`
  (`TauCeti.weylChamber_subset_leviDominantChamber_iff`).
* **The cone `X^{+,M}` is the union of the chambers of `^MW`**, boundary weights included
  (`TauCeti.biUnion_weylChamber_eq_leviDominantChamber`). These chambers overlap on their walls.
* For the Levi subgroup of a single simple root `αᵢ`, the reflection `sⱼ` in a simple root `αⱼ`
  with `⟨αᵢ, αⱼ^∨⟩ = -1` passes the criterion, since `sⱼ⁻¹ αᵢ = αᵢ + αⱼ > 0`
  (`TauCeti.kostantCriterion_ofIdx_of_pairing_eq_neg_one`), and `sᵢ` fails it, since
  `sᵢ⁻¹ αᵢ = -αᵢ`; a dominant weight `ϖ` with `⟨ϖ, αᵢ^∨⟩ = 1` witnesses the failure
  (`TauCeti.kostantCriterion_ofIdx_self`). These two checks hold for a base of any root pairing
  over a linearly ordered ring, finite or not.

For `J = ∅`, the torus `M = T`, every element is a representative
(`CoxeterSystem.isMinimalCosetRep_empty`) and `X^{+,T}` is the whole space
(`RootPairing.leviDominantChamber_empty`), so both sides of the criterion hold for every `w`, and
the decomposition says that every weight is conjugate to a dominant one. For `J` the set of all
simple roots, `P = G`, only `1` is a representative (`CoxeterSystem.isMinimalCosetRep_univ_iff`)
and `X^{+,G}` is the dominant chamber (`RootPairing.leviDominantChamber_univ`).

## Main results

* `TauCeti.weylChamber_subset_leviDominantChamber_iff`: Kostant's cone criterion.
* `TauCeti.biUnion_weylChamber_eq_leviDominantChamber`: `X^{+,M} = ⋃_{w ∈ ^MW} w C`.
* `TauCeti.kostantCriterion_ofIdx_of_pairing_eq_neg_one` and `TauCeti.kostantCriterion_ofIdx_self`:
  a simple reflection passing, and one failing, the criterion for the Levi subgroup of a single
  simple root.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 1.3.1,
  §1.3.3 and §3.1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
-/

public section

namespace TauCeti

open RootPairing Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {b : P.Base} [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Kostant's cone criterion and the decomposition of the Levi dominant cone -/

section Criterion

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] {J : Set b.support}

/-- **Kostant's cone criterion.** The Weyl chamber `w C` lies in the cone of weights dominant for
the Levi subgroup exactly when `w` is the minimal element of its coset `W_J w`, that is when
`w⁻¹ Φ_J⁺ ⊆ Φ⁺` (`TauCeti.isMinimalCosetRep_iff_forall_isPos`). If `w⁻¹ αⱼ < 0` for a simple root
`αⱼ` of `J`, the strictly dominant weight `2ρ` witnesses the failure: `⟨w (2ρ), αⱼ^∨⟩ < 0`. -/
theorem weylChamber_subset_leviDominantChamber_iff {w : P.weylGroup} :
    weylChamber P b w ⊆ P.leviDominantChamber b J ↔
      (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ := by
  rw [CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent]
  refine ⟨fun h j hj hdesc ↦ ?_, fun h x hx ↦ mem_leviDominantChamber.mpr fun j hj ↦ ?_⟩
  · -- `⟨w (2ρ), αⱼ^∨⟩` is `≤ 0` by the descent, `≥ 0` by hypothesis, and nonzero by regularity.
    have hρ := openDominantChamber_subset_dominantChamber P b
      (twoWeylVector_mem_openDominantChamber P b)
    have hmem : w • twoWeylVector P b ∈ weylChamber P b w := by
      rwa [mem_weylChamber, inv_smul_smul]
    exact (isRegularWeight_iff P _).mp
      ((isRegularWeight_smul P w _).mpr (isRegularWeight_twoWeylVector P b)) j
      (le_antisymm (coroot'_smul_nonpos_of_isLeftDescent hρ hdesc)
        (mem_leviDominantChamber.mp (h hmem) j hj))
  · rw [mem_weylChamber] at hx
    simpa only [smul_inv_smul] using coroot'_smul_nonneg_of_not_isLeftDescent hx (h j hj)

/-- **The cone of weights dominant for the Levi subgroup is the union of the Weyl chambers of
Kostant's representatives**, `X^{+,M} = ⋃_{w ∈ ^MW} w C`, boundary weights included. A weight `x`
dominant for the Levi subgroup is `w λ` for a dominant weight `λ` and the minimal representative
`w` of a coset of the stabilizer of `λ`. The inversions of `w⁻¹` are then the positive roots
pairing negatively with `x`, so `w⁻¹` keeps the simple roots of `J` positive: `w` is a Kostant
representative. -/
theorem biUnion_weylChamber_eq_leviDominantChamber :
    ⋃ w ∈ {w : P.weylGroup | (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹},
      weylChamber P b w = P.leviDominantChamber b J := by
  refine subset_antisymm
    (iUnion₂_subset fun w hw ↦ weylChamber_subset_leviDominantChamber_iff.mpr hw) fun x hx ↦ ?_
  have := P.finite_weylGroup_of_base b
  have := P.flip_isReduced
  obtain ⟨v, hv⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b x
  -- `x = w λ` for the dominant weight `λ = v x`, with `w` the minimal element of `v⁻¹ W_λ`.
  obtain ⟨w, ⟨hw, hwx⟩, -⟩ := existsUnique_isMinimalCosetRep_smul_eq hv v⁻¹
  rw [inv_smul_smul] at hwx
  have hinv := setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv hv hw
  rw [hwx] at hinv
  refine mem_iUnion₂.mpr ⟨w, isMinimalCosetRep_iff_forall_mem_isPos.mpr fun j hj ↦ ?_, ?_⟩
  · -- A simple root of `J` pairs nonnegatively with `x`, so it is not an inversion of `w⁻¹`.
    by_contra hneg
    have hmem : (j : ι) ∈ inversions P b w⁻¹ :=
      (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support j.property, hneg⟩
    rw [← hinv, mem_ofPred_eq] at hmem
    exact (mem_leviDominantChamber.mp hx j hj).not_gt hmem.2
  · rw [mem_weylChamber, ← hwx, inv_smul_smul]
    exact hv

end Criterion

/-- **A simple reflection passing Kostant's cone criterion.** For simple roots `αᵢ` and `αⱼ` with
`⟨αᵢ, αⱼ^∨⟩ = -1`, `sⱼ⁻¹ αᵢ = αᵢ + αⱼ` is a positive root, and `sⱼ` maps the dominant chamber
into the half-space `⟨λ, αᵢ^∨⟩ ≥ 0` of weights dominant for the Levi subgroup of `αᵢ`, since
`⟨αⱼ, αᵢ^∨⟩ ≤ 0` (`RootPairing.Base.pairing_le_zero_of_ne`). -/
theorem kostantCriterion_ofIdx_of_pairing_eq_neg_one {i j : b.support}
    (hij : P.pairing i j = -1) :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ i) = P.root i + P.root j ∧
      b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ i) ∧
      weylChamber P b (weylGroup.ofIdx P (j : ι)) ⊆ P.leviDominantChamber b {i} := by
  -- `⟨αᵢ, αᵢ^∨⟩ = 2`, so `i ≠ j`.
  have hne : (i : ι) ≠ j := fun h ↦ by
    rw [h, pairing_same] at hij
    norm_num at hij
  have hroot : P.root (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ i) =
      P.root i + P.root j := by
    rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply, root_reflectionPerm,
      reflection_apply_root, hij, neg_smul, one_smul, sub_neg_eq_add]
  refine ⟨hroot, (b.isPos_of_mem_support i.property).add (b.isPos_of_mem_support j.property)
    hroot, fun x hx ↦ mem_leviDominantChamber.mpr fun k hk ↦ ?_⟩
  -- `x = sⱼ y` for a dominant `y`, and `⟨sⱼ y, αᵢ^∨⟩ = ⟨y, αᵢ^∨⟩ - ⟨y, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩ ≥ 0`.
  rw [mem_weylChamber, weylGroup.ofIdx_inv_eq, weylGroup.ofIdx_smul, Equiv.reflection_smul,
    mem_dominantChamber] at hx
  rw [mem_singleton_iff.mp hk, ← P.reflection_same j x, P.reflection_apply j (P.reflection j x),
    map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul, sub_nonneg]
  exact (mul_nonpos_of_nonneg_of_nonpos (hx j j.property)
    (b.pairing_le_zero_of_ne hne.symm j.property i.property)).trans (hx i i.property)

/-- **A simple reflection failing Kostant's cone criterion.** For the Levi subgroup of a simple root
`αⱼ`, `sⱼ⁻¹ αⱼ = -αⱼ` is a negative root; and for a dominant weight `ϖ` with `⟨ϖ, αⱼ^∨⟩ = 1`, such
as the fundamental weight of `αⱼ`, the weight `sⱼ ϖ = ϖ - αⱼ` of the chamber `sⱼ C` has
`⟨sⱼ ϖ, αⱼ^∨⟩ = -1`, so `sⱼ C` leaves the half-space `⟨λ, αⱼ^∨⟩ ≥ 0`. -/
theorem kostantCriterion_ofIdx_self {j : b.support} {x : M} (hx : x ∈ dominantChamber P b)
    (hxj : P.coroot' j x = 1) :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ j) = -P.root j ∧
      ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ j) ∧
      weylGroup.ofIdx P (j : ι) • x = x - P.root j ∧
      P.coroot' j (weylGroup.ofIdx P (j : ι) • x) = -1 ∧
      weylGroup.ofIdx P (j : ι) • x ∈ weylChamber P b (weylGroup.ofIdx P (j : ι)) ∧
      ¬ weylChamber P b (weylGroup.ofIdx P (j : ι)) ⊆ P.leviDominantChamber b {j} := by
  have hc : P.coroot' j (weylGroup.ofIdx P (j : ι) • x) = -1 := by
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, coroot'_reflection_self, hxj]
  have hmem : weylGroup.ofIdx P (j : ι) • x ∈ weylChamber P b (weylGroup.ofIdx P (j : ι)) := by
    rwa [mem_weylChamber, inv_smul_smul]
  refine ⟨?_, ?_, ?_, hc, hmem, fun h ↦ ?_⟩
  · rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply, root_reflectionPerm,
      reflection_apply_self]
  · rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply,
      isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots, not_not]
    exact b.isPos_of_mem_support j.property
  · rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, hxj, one_smul]
  · have h0 := mem_leviDominantChamber.mp (h hmem) j (mem_singleton j)
    rw [hc] at h0
    exact not_le.mpr neg_one_lt_zero h0

end TauCeti
