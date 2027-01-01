/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Indivisible
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The Weyl group acts simply transitively on positive systems

Let `P` be a finite crystallographic root pairing over a linearly ordered field, possibly
nonreduced, such as the restricted roots `{±λ, ±2λ}` of `𝔰𝔲(n, 1)`. A *positive system* is the set
of roots on which a linear form `f` of the weight space, vanishing on no root, is positive. This
file proves that the Weyl group `W` acts simply transitively on the positive systems: for two such
forms `f` and `g` there is exactly one `w ∈ W` carrying the roots positive for `f` onto the roots
positive for `g` (`RootPairing.existsUnique_weylGroup_forall_pos_iff`). In particular only the
identity of `W` preserves a positive system (`RootPairing.eq_one_of_forall_pos_apply_smul_root`).
The roots need not span the weight space: the Weyl group is unchanged by restricting to the span of
the roots (`RootPairing.weylGroupRestrictScalars'Equiv`), where the roots form a root system.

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

Over a linearly ordered commutative ring, such as `ℤ` for a root datum, the same holds for a root
pairing with a base `b` and the positive system of a coweight on which no root vanishes: some
element of `W` carries it onto the positive roots of `b`. Hence the automorphisms of `P` preserving
the positive system are conjugate to those preserving `b`.

## Main results

* `RootPairing.eq_one_of_forall_pos_apply_smul_root`: a Weyl-group element preserving a positive
  system is the identity.
* `RootPairing.existsUnique_weylGroup_forall_pos_iff`: **the Weyl group acts simply transitively
  on the positive systems.**
* `RootPairing.exists_regular_forall_root'_pos_and_neg`: every vector of the coroot space can be
  moved to a regular one without changing the sign of a root that is nonzero on it.
* `RootPairing.Base.exists_weylGroup_forall_isPos_indexEquiv_iff`: for a root pairing with a base
  over a linearly ordered commutative ring, the Weyl group carries the roots positive at a
  regular coweight onto the positive roots of the base.
* `RootPairing.Base.exists_weylGroup_forall_conj_mem_basedAut`: the automorphisms permuting the
  roots positive at a regular coweight are conjugate to those preserving the base.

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

/-- The existence part of `RootPairing.existsUnique_weylGroup_forall_pos_iff` for a root system. -/
private theorem exists_weylGroup_forall_pos_iff_of_isRootSystem (f g : Dual K M)
    (hf : ∀ i, f (P.root i) ≠ 0) (hg : ∀ i, g (P.root i) ≠ 0) :
    ∃ w : P.weylGroup, ∀ i, 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
  obtain ⟨bf, hbf⟩ := P.exists_base_indivisible_mem_posRoots_iff f hf
  obtain ⟨bg, hbg⟩ := P.exists_base_indivisible_mem_posRoots_iff g hg
  -- An element of the Weyl group of the indivisible subsystem carrying the positive roots of `bf`
  -- to those of `bg`, and the element of the Weyl group acting in the same way.
  obtain ⟨w', hw'⟩ := bf.exists_mapsTo_posRoots bg
  obtain ⟨w, hw⟩ := P.exists_weylGroup_smul_eq_indivisible w'
  exact ⟨w, pos_apply_smul_root_iff_of_forall_isIndivisible hf fun j hj hfj ↦ by
    have := (hbg _).mp (hw' ((hbf ⟨j, hj⟩).mpr hfj))
    rwa [root_indivisible_weylGroupToPerm, ← hw] at this⟩

end IsRootSystem

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]

/-- A vector `v` of the coroot space can be moved to a regular vector `w`, one on which no root
vanishes, without changing the sign of a root that is nonzero on `v`. -/
theorem exists_regular_forall_root'_pos_and_neg (v : N) :
    ∃ w : N, (∀ i, P.root' i w ≠ 0) ∧ (∀ i, 0 < P.root' i v → 0 < P.root' i w) ∧
      ∀ i, P.root' i v < 0 → P.root' i w < 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨w, hpos, hw⟩ := TauCeti.exists_forall_pos_and_forall_notMem v
    ((Finset.univ.filter fun i ↦ 0 < P.root' i v).image P.root') (by simp)
    (Finset.univ.image fun i ↦ LinearMap.ker (P.root' i)) (by
      simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, ne_eq,
        LinearMap.ker_eq_top]
      exact fun i h ↦ by simpa using LinearMap.congr_fun h (P.coroot i))
  have hpos (i : ι) (hi : 0 < P.root' i v) : 0 < P.root' i w :=
    hpos _ (Finset.mem_image_of_mem _ (by simpa using hi))
  refine ⟨w, fun i ↦ by simpa using hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hpos,
    fun i hi ↦ ?_⟩
  -- Apply the positive case to the opposite root.
  simpa [root'_reflectionPerm_self] using
    hpos (P.reflectionPerm i i) (by simpa [root'_reflectionPerm_self] using hi)

/-- A linear form of the weight space and its restriction to the span of the roots have the same
values on the roots. -/
private theorem domRestrict_restrictScalars'_root (f : Dual K M) (i : ι) :
    f.domRestrict (.span K (range P.root)) ((P.restrictScalars' K).root i) = f (P.root i) := by
  rw [LinearMap.domRestrict_apply, restrictScalars_coe_root]

/-- A linear form of the weight space and its restriction to the span of the roots have the same
values on the images of the roots under corresponding elements of the two Weyl groups. -/
private theorem domRestrict_weylGroupRestrictScalars'Equiv_smul_root (f : Dual K M)
    (w : P.weylGroup) (i : ι) :
    f.domRestrict (.span K (range P.root))
      (P.weylGroupRestrictScalars'Equiv K w • (P.restrictScalars' K).root i) =
        f (w • P.root i) := by
  rw [LinearMap.domRestrict_apply, coe_weylGroupRestrictScalars'Equiv_smul,
    restrictScalars_coe_root]

variable [P.IsCrystallographic]

/-- **A Weyl-group element preserving a positive system is the identity.** If a linear form `f`
vanishes on no root and `w ∈ W` keeps every root positive for `f` positive, then `w = 1`. The roots
need not span the weight space. -/
theorem eq_one_of_forall_pos_apply_smul_root (f : Dual K M) (hf : ∀ i, f (P.root i) ≠ 0)
    {w : P.weylGroup} (h : ∀ i, 0 < f (P.root i) → 0 < f (w • P.root i)) : w = 1 := by
  -- Restrict to the span of the roots, where the roots form a root system with the same Weyl group
  -- acting in the same way on the roots.
  refine (map_eq_one_iff _ (P.weylGroupRestrictScalars'Equiv K).injective).mp <|
    (P.restrictScalars' K).eq_one_of_forall_pos_apply_smul_root_of_isRootSystem
      (f.domRestrict (.span K (range P.root))) (fun i ↦ ?_) fun i ↦ ?_
  · rw [domRestrict_restrictScalars'_root]
    exact hf i
  · rw [domRestrict_restrictScalars'_root, domRestrict_weylGroupRestrictScalars'Equiv_smul_root]
    exact h i

/-- **The Weyl group acts simply transitively on the positive systems.** For linear forms `f` and
`g` of the weight space vanishing on no root, exactly one element `w` of the Weyl group carries
the roots positive for `f` onto the roots positive for `g`: `g (w α) > 0` exactly when `f α > 0`,
for every root `α`. The roots need not span the weight space. -/
theorem existsUnique_weylGroup_forall_pos_iff (f g : Dual K M) (hf : ∀ i, f (P.root i) ≠ 0)
    (hg : ∀ i, g (P.root i) ≠ 0) :
    ∃! w : P.weylGroup, ∀ i, 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
  obtain ⟨w', hw'⟩ := (P.restrictScalars' K).exists_weylGroup_forall_pos_iff_of_isRootSystem _ _
    (fun i ↦ (P.domRestrict_restrictScalars'_root f i).trans_ne (hf i))
    (fun i ↦ (P.domRestrict_restrictScalars'_root g i).trans_ne (hg i))
  obtain ⟨w, rfl⟩ := (P.weylGroupRestrictScalars'Equiv K).surjective w'
  have hw (i : ι) : 0 < g (w • P.root i) ↔ 0 < f (P.root i) := by
    rw [← domRestrict_weylGroupRestrictScalars'Equiv_smul_root, hw',
      domRestrict_restrictScalars'_root]
  refine ⟨w, hw, fun v hv ↦ ?_⟩
  -- If `v` also does, then `w⁻¹ v` preserves the positive system of `f`.
  refine (inv_mul_eq_one.mp (P.eq_one_of_forall_pos_apply_smul_root f hf fun i hi ↦ ?_)).symm
  have := (hw (P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm v i))).mp
  simp only [← weylGroup_apply_root, smul_inv_smul, mul_smul] at this ⊢
  exact this ((hv i).mpr hi)

/-! ### Regular coweights -/

section RegularCoweight

open TauCeti

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι]

/-- **The Weyl group carries the positive system of a regular coweight onto the positive roots of a
base.** Let `y` be a coweight on which no root vanishes. Then some `w` in the Weyl group carries the
roots which are positive at `y` onto the positive roots of `b`. The coefficients form any linearly
ordered commutative ring, such as `ℤ` for a root datum. -/
theorem Base.exists_weylGroup_forall_isPos_indexEquiv_iff (b : P.Base) {y : N}
    (hy : ∀ i, P.root' i y ≠ 0) :
    ∃ w ∈ P.weylGroup, ∀ i, b.IsPos (w.indexEquiv i) ↔ 0 < P.root' i y := by
  have := b.isCrystallographic
  have := b.isReduced
  have := P.flip_isReduced
  have : Finite P.flip.weylGroup := P.flip.finite_weylGroup_of_base b.flip
  obtain ⟨⟨v, hv⟩, hvy⟩ := exists_mem_dominantChamber_of_finite_weylGroup P.flip b.flip y
  obtain ⟨w, rfl⟩ := (Equiv.autFlip P).surjective v
  have hroot (i : ι) : P.root' (w.indexEquiv i) (Equiv.autFlip P w • y) = P.root' i y := by
    rw [Equiv.autFlip_smul_coweight]
    exact w.root'_coweightEquiv i y
  have hpos : ∀ i ∈ b.support, 0 < P.root' i (Equiv.autFlip P w • y) := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := w.indexEquiv.surjective i
    refine lt_of_le_of_ne ((mem_dominantChamber_flip_iff P b _).mp hvy _ hi) ?_
    rw [hroot]
    exact (hy j).symm
  refine ⟨w, Equiv.autFlip_mem_weylGroup_iff.mp hv, fun i ↦ ?_⟩
  rw [← hroot]
  exact ⟨root'_pos_of_isPos hpos,
    fun h ↦ by_contra fun hi ↦ (root'_neg_of_not_isPos hpos hi).not_gt h⟩

/-- **The automorphisms preserving the positive system of a regular coweight are conjugate to the
based automorphisms**, by one element of the Weyl group: if no root vanishes at the coweight `y`,
then there is `w` in the Weyl group such that an automorphism `g` permutes the roots which are
positive at `y` exactly when `w g w⁻¹` preserves the base `b`. -/
theorem Base.exists_weylGroup_forall_conj_mem_basedAut (b : P.Base) {y : N}
    (hy : ∀ i, P.root' i y ≠ 0) :
    ∃ w ∈ P.weylGroup, ∀ g : P.Aut,
      w * g * w⁻¹ ∈ b.basedAut ↔ ∀ i, 0 < P.root' (g.indexEquiv i) y ↔ 0 < P.root' i y := by
  have := b.isCrystallographic
  obtain ⟨w, hw, h⟩ := b.exists_weylGroup_forall_isPos_indexEquiv_iff hy
  refine ⟨w, hw, fun g ↦ ?_⟩
  have hconj (i : ι) :
      (w * g * w⁻¹).indexEquiv (w.indexEquiv i) = w.indexEquiv (g.indexEquiv i) := by
    simp [Equiv.mul_eq_comp]
  rw [Base.mem_basedAut_iff_image_posRoots, eq_comm,
    ← Set.preimage_eq_iff_eq_image (w * g * w⁻¹).indexEquiv.bijective, Set.ext_iff,
    w.indexEquiv.surjective.forall]
  simp only [Set.mem_preimage, mem_posRoots, hconj, h]

end RegularCoweight

end RootPairing
