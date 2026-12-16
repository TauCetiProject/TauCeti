/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.RightCoset
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain

/-!
# Kostant's representatives and the cone of weights dominant for a Levi subgroup

Let `b` be a base of a finite reduced crystallographic root pairing and `J` a set of simple
roots, with Levi subgroup `M` and Weyl group `W_M = (weylCoxeterSystem P b).parabolic J`. Kostant's
representatives `^MW` are the minimal elements of the cosets `W_M w`, the `w` with
`(weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹`. The Weyl group acts on weights on the left, and
the chamber of `w` is `w C = TauCeti.weylChamber P b w`, for `C` the dominant chamber.

* `w ∈ ^MW` exactly when `w⁻¹ αⱼ > 0` for every simple root `αⱼ` of `M`
  (`TauCeti.isMinimalCosetRep_iff_forall_mem_isPos`), and exactly when `w⁻¹ Φ_M⁺ ⊆ Φ⁺`
  (`TauCeti.isMinimalCosetRep_iff_forall_isPos`).
* **Kostant's cone criterion**: the chamber `w C` lies in the cone `X^{+,M}` of weights dominant
  for `M` (`TauCeti.leviDominantChamber`) exactly when `w ∈ ^MW`
  (`TauCeti.weylChamber_subset_leviDominantChamber_iff`).
* **The cone `X^{+,M}` is the union of the chambers of `^MW`**, boundary weights included
  (`TauCeti.iUnion_weylChamber_eq_leviDominantChamber`). These chambers overlap on their walls.

For `J = ∅`, the torus `M = T`, every element is a representative
(`CoxeterSystem.isMinimalCosetRep_empty`) and `X^{+,T}` is the whole space
(`TauCeti.leviDominantChamber_empty`), so both sides of the criterion hold for every `w`, and the
decomposition says that every weight is conjugate to a dominant one. For `J` the set of all simple
roots, `P = G`, only `1` is a representative (`CoxeterSystem.isMinimalCosetRep_univ_iff`) and
`X^{+,G}` is the dominant chamber (`TauCeti.leviDominantChamber_univ`).

## Main definitions

* `TauCeti.leviDominantChamber`: the weights dominant for the Levi subgroup of `J`.

## Main results

* `TauCeti.isMinimalCosetRep_iff_forall_mem_isPos`: `w ∈ ^MW` iff `w⁻¹ αⱼ > 0` for `j ∈ J`.
* `TauCeti.weylChamber_subset_leviDominantChamber_iff`: Kostant's cone criterion.
* `TauCeti.iUnion_weylChamber_eq_leviDominantChamber`: `X^{+,M} = ⋃_{w ∈ ^MW} w C`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 1.3.1,
  §1.3.3 and §3.1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
-/

public section

namespace TauCeti

open RootPairing Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (b : P.Base) (J : Set b.support)

/-! ### Kostant's representatives -/

section Representatives

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {P b J}

/-- **Kostant's representatives through the simple roots of the Levi subgroup.** `u` is the
minimal representative of its coset `u W_J` exactly when it sends every simple root of `J` to a
positive root. Read at `u = w⁻¹`: `w` is the minimal element of its coset `W_J w`, Kostant's
representative, exactly when `w⁻¹ αⱼ > 0` for every simple root `αⱼ` of the Levi subgroup.
`TauCeti.isMinimalCosetRep_iff_forall_isPos` is the same condition on all positive roots of the
Levi subgroup, `w⁻¹ Φ_J⁺ ⊆ Φ⁺`. -/
theorem isMinimalCosetRep_iff_forall_mem_isPos {u : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep J u ↔
      ∀ j ∈ J, b.IsPos (P.weylGroupToPerm u j) := by
  simp only [CoxeterSystem.isMinimalCosetRep_iff, isRightDescent_weylCoxeterSystem_iff, not_not]

end Representatives

/-! ### The cone of weights dominant for the Levi subgroup -/

section Cone

variable [Preorder R]

/-- The cone of weights **dominant for the Levi subgroup** of the standard parabolic subgroup of a
set `J` of simple roots: the weights on which every simple coroot of `J` is nonnegative. -/
def leviDominantChamber : Set M := {x | ∀ j ∈ J, 0 ≤ P.coroot' j x}

variable {P b J} in
/-- Membership in the cone of weights dominant for the Levi subgroup. -/
@[simp]
theorem mem_leviDominantChamber {x : M} :
    x ∈ leviDominantChamber P b J ↔ ∀ j ∈ J, 0 ≤ P.coroot' j x :=
  Iff.rfl

/-- A dominant weight is dominant for every Levi subgroup. -/
theorem dominantChamber_subset_leviDominantChamber :
    dominantChamber P b ⊆ leviDominantChamber P b J :=
  fun x hx j _ ↦ (mem_dominantChamber P b x).mp hx j j.property

/-- **The torus**: for the empty set of simple roots every weight is dominant for the Levi
subgroup. -/
@[simp]
theorem leviDominantChamber_empty : leviDominantChamber P b ∅ = univ :=
  eq_univ_of_forall fun _ _ h ↦ (notMem_empty _ h).elim

/-- **The whole group**: for the set of all simple roots, dominance for the Levi subgroup is
dominance. -/
@[simp]
theorem leviDominantChamber_univ : leviDominantChamber P b univ = dominantChamber P b :=
  ext fun x ↦ ⟨fun hx ↦ (mem_dominantChamber P b x).mpr fun i hi ↦ hx ⟨i, hi⟩ (mem_univ _),
    fun hx j _ ↦ (mem_dominantChamber P b x).mp hx j j.property⟩

end Cone

/-! ### Kostant's cone criterion and the decomposition of the Levi dominant cone -/

section Criterion

variable [Finite ι] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]
  {P b J}

/-- **Kostant's cone criterion.** The Weyl chamber `w C` lies in the cone of weights dominant for
the Levi subgroup exactly when `w` is the minimal element of its coset `W_J w`, that is when
`w⁻¹ Φ_J⁺ ⊆ Φ⁺` (`TauCeti.isMinimalCosetRep_iff_forall_isPos`). If `w⁻¹ αⱼ < 0` for a simple root
`αⱼ` of `J`, the strictly dominant weight `2ρ` witnesses the failure: `⟨w (2ρ), αⱼ^∨⟩ < 0`. -/
theorem weylChamber_subset_leviDominantChamber_iff {w : P.weylGroup} :
    weylChamber P b w ⊆ leviDominantChamber P b J ↔
      (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ := by
  rw [CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent]
  refine ⟨fun h j hj hdesc ↦ ?_, fun h x hx j hj ↦ ?_⟩
  · -- `⟨w (2ρ), αⱼ^∨⟩` is `≤ 0` by the descent, `≥ 0` by hypothesis, and nonzero by regularity.
    have hρ := openDominantChamber_subset_dominantChamber P b
      (twoWeylVector_mem_openDominantChamber P b)
    have hmem : w • twoWeylVector P b ∈ weylChamber P b w := by
      rwa [mem_weylChamber, inv_smul_smul]
    exact (isRegularWeight_iff P _).mp
      ((isRegularWeight_smul P w _).mpr (isRegularWeight_twoWeylVector P b)) j
      (le_antisymm (coroot'_smul_nonpos_of_isLeftDescent hρ hdesc) (h hmem j hj))
  · rw [mem_weylChamber] at hx
    simpa only [smul_inv_smul] using coroot'_smul_nonneg_of_not_isLeftDescent hx (h j hj)

/-- **The cone of weights dominant for the Levi subgroup is the union of the Weyl chambers of
Kostant's representatives**, `X^{+,M} = ⋃_{w ∈ ^MW} w C`, boundary weights included. A weight `x`
dominant for the Levi subgroup lies in the chamber of an element `w` of minimal length with
`w⁻¹ x` dominant, and this `w` is a Kostant representative: a left descent `sⱼ` of `w` with
`j ∈ J` would fix `x`, so `sⱼ w` would be shorter. -/
theorem iUnion_weylChamber_eq_leviDominantChamber :
    ⋃ (w : P.weylGroup) (_ : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹),
      weylChamber P b w = leviDominantChamber P b J := by
  refine subset_antisymm
    (iUnion₂_subset fun w hw ↦ weylChamber_subset_leviDominantChamber_iff.mpr hw) fun x hx ↦ ?_
  have := P.finite_weylGroup_of_base b
  obtain ⟨v, hv⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b x
  obtain ⟨w, hw, hmin⟩ := exists_min_image {w : P.weylGroup | w⁻¹ • x ∈ dominantChamber P b}
    (weylCoxeterSystem P b).length (toFinite _) ⟨v⁻¹, show v⁻¹⁻¹ • x ∈ _ by rwa [inv_inv]⟩
  refine mem_iUnion₂.mpr ⟨w, ?_, (mem_weylChamber P b w x).mpr hw⟩
  refine (CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent _).mpr
    fun j hj hdesc ↦ ?_
  -- The descent pairs `x` nonpositively with `αⱼ^∨`, hence to `0`, so `sⱼ` fixes `x` ...
  have hzero : P.coroot' j x = 0 := le_antisymm
    (by simpa only [smul_inv_smul] using coroot'_smul_nonpos_of_isLeftDescent hw hdesc) (hx j hj)
  -- ... and `sⱼ w` is shorter than `w` and carries `x` into the dominant chamber as well.
  have hmem : ((weylCoxeterSystem P b).simple j * w)⁻¹ • x ∈ dominantChamber P b := by
    rwa [mul_inv_rev, mul_smul, CoxeterSystem.inv_simple, weylCoxeterSystem_simple,
      ofIdx_smul_eq_self_of_coroot'_eq_zero hzero]
  have := hmin _ hmem
  have := (weylCoxeterSystem P b).isLeftDescent_iff.mp hdesc
  omega

end Criterion

end TauCeti
