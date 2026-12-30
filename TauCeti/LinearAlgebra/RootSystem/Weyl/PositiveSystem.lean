/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Indivisible
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Weyl group acts simply transitively on positive systems

Let `P` be a finite crystallographic root system over a linearly ordered field, possibly
nonreduced, such as the restricted roots `{±λ, ±2λ}` of `𝔰𝔲(n, 1)`. A *positive system* is the set
of roots on which a linear form `f` of the weight space, vanishing on no root, is positive. This
file proves that the Weyl group `W` acts simply transitively on the positive systems: for two such
forms `f` and `g` there is exactly one `w ∈ W` carrying the roots positive for `f` onto the roots
positive for `g` (`RootPairing.existsUnique_weylGroup_forall_pos_iff`). In particular only the
identity of `W` preserves a positive system (`RootPairing.eq_one_of_forall_pos_apply_smul_root`).
The last statement holds for every finite crystallographic root pairing, whose roots need not span
the weight space: the Weyl group is unchanged by restricting to the span of the roots
(`RootPairing.weylGroupRestrictScalars'Equiv`), where the roots form a root system.

For a reduced root system this is the simple transitivity of `W` on the bases
(`RootPairing.Base.existsUnique_map_eq`). The general case reduces to the indivisible subsystem
`P.indivisible`, which is reduced and has the same Weyl group acting on the weight space
(`RootPairing.range_weylGroup_weightHom_indivisible`): its elements correspond to those of `W`
(`RootPairing.exists_weylGroup_indivisible_smul_eq`,
`RootPairing.exists_weylGroup_smul_eq_indivisible`). Each positive system is cut out by a base of
`P.indivisible` (`RootPairing.exists_base_indivisible_forall_pos_iff`), and every root is an
indivisible root or twice one, so an automorphism of `P` carries the positive system of `f` onto
that of `g` as soon as it does so on the indivisible roots
(`RootPairing.pos_apply_smul_root_iff_of_forall_isIndivisible`).

## Main results

* `RootPairing.eq_one_of_forall_pos_apply_smul_root`: a Weyl-group element preserving a positive
  system is the identity, for any finite crystallographic root pairing.
* `RootPairing.existsUnique_weylGroup_forall_pos_iff`: **the Weyl group acts simply transitively
  on the positive systems.**
* `RootPairing.two_mul_ncard_setOf_pos_add_ncard_setOf_eq_zero`: a positive system contains half of
  the roots, and an additive map vanishing on some root is positive on fewer.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.5.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter II, §6.
-/

public section

open Module Set

namespace RootPairing

/-! ### Positive systems -/

section IsRootSystem

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]
  [P.IsCrystallographic] [P.IsRootSystem]

/-- The indivisible roots positive for a linear form `f`, vanishing on no root, are the positive
roots of a base of the indivisible subsystem. -/
private theorem exists_base_indivisible_mem_posRoots_iff (f : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.indivisible.Base, ∀ j, j ∈ TauCeti.posRoots P.indivisible b ↔ 0 < f (P.root j) := by
  obtain ⟨b, hb⟩ := P.exists_base_indivisible_forall_pos_iff f hf
  exact ⟨b, fun j ↦ by
    rw [TauCeti.mem_posRoots, b.isPos_iff_root_mem_closure, hb, indivisible_root]⟩

/-- The root-system case of `RootPairing.eq_one_of_forall_pos_apply_smul_root`. -/
private theorem eq_one_of_forall_pos_apply_smul_root_of_isRootSystem (f : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0)
    {w : P.weylGroup} (h : ∀ i, 0 < f (P.root i) → 0 < f (w • P.root i)) : w = 1 := by
  obtain ⟨b, hb⟩ := P.exists_base_indivisible_mem_posRoots_iff f hf
  obtain ⟨w', hw'⟩ := P.exists_weylGroup_indivisible_smul_eq w
  -- The corresponding element of the Weyl group of the reduced indivisible subsystem keeps the
  -- positive roots of `b` positive, so it is the identity.
  have h1 : w' = 1 := TauCeti.eq_one_of_mapsTo_posRoots (b := b) fun j hj ↦ by
    rw [hb, root_indivisible_weylGroupToPerm, hw']
    exact h j ((hb j).mp hj)
  exact weylGroup.eq_one_of_smul_eq_self fun x ↦ by rw [← hw' x, h1, one_smul]

/-- **The Weyl group acts simply transitively on the positive systems.** For linear forms `f` and
`g` of the weight space vanishing on no root, exactly one element `w` of the Weyl group carries
the roots positive for `f` onto the roots positive for `g`: `g (w α) > 0` exactly when `f α > 0`,
for every root `α`. -/
theorem existsUnique_weylGroup_forall_pos_iff (f g : Dual K M) (hf : ∀ i, f (P.root i) ≠ 0)
    (hg : ∀ i, g (P.root i) ≠ 0) :
    ∃! w : P.weylGroup, ∀ i, 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
  obtain ⟨bf, hbf⟩ := P.exists_base_indivisible_mem_posRoots_iff f hf
  obtain ⟨bg, hbg⟩ := P.exists_base_indivisible_mem_posRoots_iff g hg
  -- An element of the Weyl group of the indivisible subsystem carrying the positive roots of `bf`
  -- to those of `bg`, and the element of the Weyl group acting in the same way.
  obtain ⟨w', hw'⟩ := bf.exists_mapsTo_posRoots bg
  obtain ⟨w, hw⟩ := P.exists_weylGroup_smul_eq_indivisible w'
  have hwf (i : ι) : 0 < g (w • P.root i) ↔ 0 < f (P.root i) :=
    pos_apply_smul_root_iff_of_forall_isIndivisible hf
      (fun j hj hfj ↦ by
        have := (hbg _).mp (hw' ((hbf ⟨j, hj⟩).mpr hfj))
        rwa [root_indivisible_weylGroupToPerm, ← hw] at this) i
  refine ⟨w, hwf, fun v hv ↦ ?_⟩
  -- If `v` also does, then `w⁻¹ v` preserves the positive system of `f`.
  refine (inv_mul_eq_one.mp
    (P.eq_one_of_forall_pos_apply_smul_root_of_isRootSystem f hf fun i hi ↦ ?_)).symm
  have := (hwf (P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm v i))).mp
  simp only [← weylGroup_apply_root, smul_inv_smul, mul_smul] at this ⊢
  exact this ((hv i).mpr hi)

end IsRootSystem

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]
  [P.IsCrystallographic]

/-- **A Weyl-group element preserving a positive system is the identity.** If a linear form `f`
vanishes on no root and `w ∈ W` keeps every root positive for `f` positive, then `w = 1`. The roots
need not span the weight space. -/
theorem eq_one_of_forall_pos_apply_smul_root (f : Dual K M) (hf : ∀ i, f (P.root i) ≠ 0)
    {w : P.weylGroup} (h : ∀ i, 0 < f (P.root i) → 0 < f (w • P.root i)) : w = 1 := by
  -- Restrict to the span of the roots, where the roots form a root system with the same Weyl
  -- group acting in the same way on root indices.
  let Q := P.restrictScalars' K
  let g : Dual K (Submodule.span K (range P.root)) := f ∘ₗ (Submodule.span K (range P.root)).subtype
  have hg (i : ι) : g (Q.root i) = f (P.root i) := by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, restrictScalars_coe_root]
  set w' := P.weylGroupRestrictScalars'Equiv K w
  have hw' (i : ι) : w' • Q.root i = Q.root (P.weylGroupToPerm w i) := by
    rw [weylGroup_apply_root, weylGroupToPerm_weylGroupRestrictScalars'Equiv]
  have h1 : w' = 1 := Q.eq_one_of_forall_pos_apply_smul_root_of_isRootSystem g
    (fun i ↦ by rw [hg]; exact hf i) fun i hi ↦ by
      rw [hw', hg, ← weylGroup_apply_root]
      exact h i (by rwa [← hg])
  exact (map_eq_one_iff _ (P.weylGroupRestrictScalars'Equiv K).injective).mp h1

/-- **Half of the roots on which an additive map does not vanish are positive for it.** For an
additive map `f` from the weight space of a finite root pairing to a linearly ordered group, twice
the number of roots positive for `f`, plus the number of roots on which `f` vanishes, is the number
of roots. In particular all positive systems have the same number of roots. -/
theorem two_mul_ncard_setOf_pos_add_ncard_setOf_eq_zero {ι R M N A : Type*} [Finite ι]
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (f : M →+ A) :
    2 * {i | 0 < f (P.root i)}.ncard + {i | f (P.root i) = 0}.ncard = Nat.card ι := by
  have hinv := TauCeti.reflectionPerm_self_involutive P
  have hneg : {i | f (P.root i) < 0}.ncard = {i | 0 < f (P.root i)}.ncard := by
    rw [← ncard_image_of_injective _ hinv.injective, hinv.image_eq_preimage_symm]
    congr 1
    ext i
    simp
  have hunion : {i | 0 < f (P.root i)} ∪ {i | f (P.root i) < 0} ∪ {i | f (P.root i) = 0} =
      univ := eq_univ_of_forall fun i ↦ by
    rcases lt_trichotomy (f (P.root i)) 0 with h | h | h <;> simp [h]
  rw [← ncard_univ, ← hunion, ncard_union_eq, ncard_union_eq, hneg, two_mul]
  · exact disjoint_left.mpr fun i hi hi' ↦ lt_asymm hi hi'
  · exact disjoint_left.mpr fun i hi hi' ↦ hi.elim (fun h ↦ h.ne' hi') fun h ↦ h.ne hi'

end RootPairing
