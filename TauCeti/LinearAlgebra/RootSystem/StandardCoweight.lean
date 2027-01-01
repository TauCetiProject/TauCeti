/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing
import TauCeti.LinearAlgebra.Dual.LinearIndependent
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Coweights of standard parabolic subgroups

Let `b` be a base of a root pairing and `J` a set of simple roots. We call a coweight *standard*
for `J` if it vanishes on the simple roots in `J` and is negative on the others. The roots on which
it vanishes are then those in the span of `J`, and the roots on which it is negative are the other
positive roots. So the roots on which it is nonnegative depend only on `J`: they are the roots of
the standard parabolic subgroup of type `J` that contains the negative Borel subgroup.

Over a partially ordered ring this says that the negative of the coweight is dominant and `J`
consists of the simple roots that vanish on it. So the standard coweights for `J` are the negatives
of the points of one open face of the closed dominant chamber, as in
`TauCeti.LinearAlgebra.RootSystem.Weyl.Face`.

Every set of simple roots has a standard coweight over any linearly ordered commutative ring. In
particular a root datum has integral ones, although its simple roots need not take arbitrary
integral values at a coweight.

## Main definitions

* `RootPairing.Base.IsStandardCoweight`: the coweight is standard for `J`.

## Main results

* `RootPairing.Base.isStandardCoweight_iff_neg_mem_dominantChamber_and_forall_root'_eq_zero_iff`:
  the description by the closed dominant chamber.
* `RootPairing.Base.IsStandardCoweight.toLinearMap_apply_neg_of_mem_posRootCone_of_notMem_span`:
  a standard coweight is negative on the positive root cone outside the span of `J`.
* `RootPairing.Base.IsStandardCoweight.root'_eq_zero_iff`,
  `RootPairing.Base.IsStandardCoweight.root'_neg_iff` and
  `RootPairing.Base.IsStandardCoweight.root'_nonneg_iff`: the signs at all roots.
* `RootPairing.Base.isStandardCoweight_coweightEquiv_iff`: based automorphisms carry standard
  coweights to standard coweights.
* `RootPairing.Base.exists_isStandardCoweight`: standard coweights exist.
* `RootPairing.Base.IsStandardCoweight.exists_weylGroup_leviPairing_smul_eq_iff`: the stabilizer of
  a standard coweight for `J` is the Weyl group of the standard Levi subgroup of `J`.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42--43, SMF (2014),
  Definition 1.4.5 and Exercise 4.4.8(ii).
* J. S. Milne, *Algebraic Groups*, CUP (2017), Corollary 21.92.

Both use the opposite sign and get the parabolic subgroup containing the positive Borel subgroup.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

section LT

variable [LT R]

/-- A coweight is *standard* for a set `J` of simple roots if it vanishes on the simple roots in `J`
and is negative on the others. With this sign it is nonnegative on the negative roots. -/
def IsStandardCoweight (b : P.Base) (J : Set b.support) (y : N) : Prop :=
  (∀ i ∈ J, P.root' i y = 0) ∧ ∀ i ∉ J, P.root' i y < 0

variable {b : P.Base} {J : Set b.support} {y : N}

theorem isStandardCoweight_iff :
    b.IsStandardCoweight J y ↔ (∀ i ∈ J, P.root' i y = 0) ∧ ∀ i ∉ J, P.root' i y < 0 :=
  Iff.rfl

/-- **Based automorphisms move standard coweights.** A based automorphism `δ` acts on the simple
roots by a permutation and on coweights by the transpose of its action on weights. The image of `y`
under this transpose is standard for `J` exactly when `y` is standard for `δ J`. -/
theorem isStandardCoweight_coweightEquiv_iff (δ : b.basedAut) :
    b.IsStandardCoweight J ((δ : P.Aut).coweightEquiv y) ↔
      b.IsStandardCoweight (b.basedAutSupportPerm δ '' J) y := by
  have h (i : b.support) : P.root' i ((δ : P.Aut).coweightEquiv y) =
      P.root' (b.basedAutSupportPerm δ i) y := by
    rw [coe_basedAutSupportPerm_apply, Equiv.root'_coweightEquiv_apply]
  simp_rw [isStandardCoweight_iff, h, Set.forall_mem_image]
  exact and_congr_right' <| (b.basedAutSupportPerm δ).forall_congr fun i ↦ by
    rw [(b.basedAutSupportPerm δ).injective.mem_set_image]

end LT

section Preorder

variable [Preorder R] {b : P.Base} {J : Set b.support} {y : N}

/-- The coweight `0` is standard for `J` exactly when `J` contains every simple root. -/
@[simp]
theorem isStandardCoweight_zero_iff : b.IsStandardCoweight J 0 ↔ J = Set.univ := by
  simp [isStandardCoweight_iff, Set.eq_univ_iff_forall]

variable [IsOrderedAddMonoid R]

/-- The negative of a standard coweight is dominant. -/
theorem IsStandardCoweight.neg_mem_dominantChamber (hy : b.IsStandardCoweight J y) :
    -y ∈ P.flip.dominantChamber b.flip := by
  rw [mem_dominantChamber_flip_iff]
  intro i hi
  rw [map_neg, neg_nonneg]
  by_cases hJ : (⟨i, hi⟩ : b.support) ∈ J
  · exact (hy.1 _ hJ).le
  · exact (hy.2 _ hJ).le

/-- A standard coweight is nonpositive on the positive root cone. -/
theorem IsStandardCoweight.toLinearMap_apply_nonpos_of_mem_posRootCone
    (hy : b.IsStandardCoweight J y) {v : M} (hv : v ∈ posRootCone P b) :
    P.toLinearMap v y ≤ 0 := by
  have h := toLinearMap_apply_nonneg_of_mem_posRootCone
    ((mem_dominantChamber_flip_iff P b (-y)).mp hy.neg_mem_dominantChamber) hv
  rwa [map_neg, neg_nonneg] at h

/-- A standard coweight for `J` is negative on the elements of the positive root cone outside the
span of `J`. -/
theorem IsStandardCoweight.toLinearMap_apply_neg_of_mem_posRootCone_of_notMem_span
    (hy : b.IsStandardCoweight J y) {v : M} (hv : v ∈ posRootCone P b)
    (hJ : v ∉ Submodule.span R (P.root '' (Subtype.val '' J))) : P.toLinearMap v y < 0 := by
  rw [posRootCone_def] at hv
  induction hv using AddSubmonoid.closure_induction with
  | mem _ hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    exact hy.2 ⟨i, hi⟩ fun h ↦ hJ (Submodule.subset_span ⟨i, ⟨_, h, rfl⟩, rfl⟩)
  | zero => exact absurd (zero_mem _) hJ
  | add v w hv hw ihv ihw =>
    rw [← posRootCone_def] at hv hw
    rw [map_add, LinearMap.add_apply]
    by_cases h : v ∈ Submodule.span R (P.root '' (Subtype.val '' J))
    · exact (add_le_of_nonpos_left (hy.toLinearMap_apply_nonpos_of_mem_posRootCone hv)).trans_lt
        (ihw fun h' ↦ hJ (add_mem h h'))
    · exact (add_le_of_nonpos_right (hy.toLinearMap_apply_nonpos_of_mem_posRootCone hw)).trans_lt
        (ihv h)

/-- A standard coweight for `J` vanishes exactly on the roots in the span of `J`. -/
theorem IsStandardCoweight.root'_eq_zero_iff (hy : b.IsStandardCoweight J y) {i : ι} :
    P.root' i y = 0 ↔ i ∈ leviRoots P b J := by
  rw [mem_leviRoots]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hJ
    have hmem := b.root_mem_or_neg_mem i
    rw [← posRootCone_def] at hmem
    rcases hmem with hi | hi
    · exact (hy.toLinearMap_apply_neg_of_mem_posRootCone_of_notMem_span hi hJ).ne h
    · have hlt := hy.toLinearMap_apply_neg_of_mem_posRootCone_of_notMem_span hi
        (neg_mem_iff.not.mpr hJ)
      rw [map_neg, LinearMap.neg_apply] at hlt
      exact hlt.ne (neg_eq_zero.mpr h)
  · have hzero : Set.EqOn (P.toLinearMap.flip y) (0 : M →ₗ[R] R)
        (P.root '' (Subtype.val '' J)) := by
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [LinearMap.flip_apply, LinearMap.zero_apply]
      exact hy.1 j hj
    have h0 := LinearMap.eqOn_span hzero h
    rwa [LinearMap.flip_apply, LinearMap.zero_apply] at h0

variable [CharZero R]

/-- A standard coweight is nonpositive on the positive roots. -/
theorem IsStandardCoweight.root'_nonpos_of_isPos (hy : b.IsStandardCoweight J y) {i : ι}
    (hi : b.IsPos i) : P.root' i y ≤ 0 :=
  hy.toLinearMap_apply_nonpos_of_mem_posRootCone
    (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b i).mpr hi))

/-- A standard coweight is nonnegative on the negative roots. -/
theorem IsStandardCoweight.root'_nonneg_of_not_isPos (hy : b.IsStandardCoweight J y) {i : ι}
    (hi : ¬ b.IsPos i) : 0 ≤ P.root' i y := by
  have h := hy.toLinearMap_apply_nonpos_of_mem_posRootCone (neg_root_mem_posRootCone_iff.mpr hi)
  rwa [map_neg, LinearMap.neg_apply, neg_nonpos] at h

/-- A standard coweight for `J` is negative exactly on the positive roots outside the span of
`J`. -/
theorem IsStandardCoweight.root'_neg_iff (hy : b.IsStandardCoweight J y) {i : ι} :
    P.root' i y < 0 ↔ i ∈ unipotentRoots P b J := by
  rw [mem_unipotentRoots]
  refine ⟨fun h ↦ ⟨?_, fun hJ ↦ h.ne (hy.root'_eq_zero_iff.mpr hJ)⟩, fun h ↦ ?_⟩
  · by_contra hi
    exact (hy.root'_nonneg_of_not_isPos hi).not_gt h
  · exact hy.toLinearMap_apply_neg_of_mem_posRootCone_of_notMem_span
      (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b i).mpr h.1))
      (mem_leviRoots.not.mp h.2)

/-- A standard coweight for `J` is nonnegative exactly on the negative roots and the roots in the
span of `J`. -/
theorem IsStandardCoweight.root'_nonneg_iff (hy : b.IsStandardCoweight J y) {i : ι} :
    0 ≤ P.root' i y ↔ i ∉ unipotentRoots P b J := by
  refine ⟨fun h hi ↦ h.not_gt (hy.root'_neg_iff.mpr hi), fun h ↦ ?_⟩
  by_cases hi : b.IsPos i
  · rw [mem_unipotentRoots, not_and_not_right] at h
    exact (hy.root'_eq_zero_iff.mpr (h hi)).ge
  · exact hy.root'_nonneg_of_not_isPos hi

end Preorder

/-- A coweight is standard for `J` exactly when its negative is dominant and `J` consists of the
simple roots that vanish on it. -/
theorem isStandardCoweight_iff_neg_mem_dominantChamber_and_forall_root'_eq_zero_iff
    [PartialOrder R] [IsOrderedAddMonoid R] {b : P.Base} {J : Set b.support} {y : N} :
    b.IsStandardCoweight J y ↔
      -y ∈ P.flip.dominantChamber b.flip ∧ ∀ i : b.support, P.root' i y = 0 ↔ i ∈ J := by
  refine ⟨fun h ↦ ⟨h.neg_mem_dominantChamber, fun i ↦ ⟨fun h0 ↦ ?_, h.1 i⟩⟩,
    fun ⟨hdom, hzero⟩ ↦ ⟨fun i ↦ (hzero i).mpr, fun i hi ↦ ?_⟩⟩
  · by_contra hJ
    exact (h.2 i hJ).ne h0
  · have hle := coroot'_nonpos_of_neg_mem_dominantChamber hdom i.property
    rw [flip_coroot'] at hle
    exact hle.lt_of_ne ((hzero i).not.mpr hi)

/-- **Every set of simple roots has a standard coweight** over a linearly ordered commutative
ring. -/
theorem exists_isStandardCoweight [LinearOrder R] [IsStrictOrderedRing R] (b : P.Base)
    (J : Set b.support) : ∃ y : N, b.IsStandardCoweight J y := by
  classical
  -- The simple roots are linearly independent functionals on the coweights, so they have a dual
  -- family `x` up to a common factor `a ≠ 0`.
  have hf : LinearIndependent R fun i : b.support ↦ P.root' i :=
    b.linearIndepOn_root.linearIndependent.map' P.toLinearMap
      (LinearMap.ker_eq_bot.mpr (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective)
  obtain ⟨a, ha, x, hx⟩ := hf.exists_forall_apply_eq_ite
  let y : N := -a • ∑ j with j ∉ J, x j
  have hval (i : b.support) : P.root' i y = if i ∈ J then 0 else -(a * a) := by
    by_cases hi : i ∈ J <;> simp [y, hx, hi]
  refine ⟨y, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hval, ite_eq_left hi]
  · rw [hval, ite_eq_right hi, neg_lt_zero]
    exact mul_self_pos.mpr ha

/-- **The stabilizer of a standard coweight is the Weyl group of the Levi subgroup.** Let `y` be
standard for `J`. An element `w` of the Weyl group of `P` fixes `y`, in the sense that
`⟨w x, y⟩ = ⟨x, y⟩` for all weights `x`, exactly when it acts on the weights as an element of the
Weyl group of the standard Levi subgroup of `J`. -/
theorem IsStandardCoweight.exists_weylGroup_leviPairing_smul_eq_iff [CharZero R] [IsDomain R]
    [PartialOrder R] [IsOrderedAddMonoid R] [Finite ι] [P.IsCrystallographic] {b : P.Base}
    {J : Set b.support} {y : N} (hy : b.IsStandardCoweight J y) (w : P.weylGroup) :
    (∃ v : (b.leviPairing J).weylGroup, ∀ x : M, v • x = w • x) ↔
      ∀ x, P.toLinearMap (w • x) y = P.toLinearMap x y := by
  have := b.isReduced
  have := P.flip_isReduced
  constructor
  · rintro ⟨v, hv⟩ x
    rw [← hv]
    have hroot (i : leviRoots P b J) : P.toLinearMap.flip y ((b.leviPairing J).root i) = 0 := by
      rw [leviPairing_root]
      exact hy.root'_eq_zero_iff.mpr i.property
    exact apply_weylGroup_smul_of_forall_apply_root_eq_zero _ hroot v x
  · intro h
    have hfix : weylGroupFlipEquiv P w • (-y) = -y := by
      rw [smul_neg, neg_inj]
      refine P.flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
      obtain ⟨x, rfl⟩ := MulAction.surjective w x
      simp only [LinearMap.toPerfPair_apply, flip_toLinearMap, LinearMap.flip_apply]
      exact (P.toLinearMap_smul_weylGroupFlipEquiv_smul w x y).trans (h x).symm
    have hmem : weylGroupFlipEquiv P w ∈ Subgroup.closure (wallReflections P.flip b.flip (-y)) :=
      stabilizer_eq_closure_wallReflections P.flip b.flip hy.neg_mem_dominantChamber ▸ hfix
    -- The simple reflections which fix `y` are those of `J`, and they lie in the Levi subgroup.
    have hle : Subgroup.closure (wallReflections P.flip b.flip (-y)) ≤
        ((Equiv.weightHom (b.leviPairing J)).domRestrict (b.leviPairing J).weylGroup).range.comap
          (((Equiv.weightHom P).domRestrict P.weylGroup).comp
            (weylGroupFlipEquiv P).symm.toMonoidHom) := by
      refine (Subgroup.closure_le _).mpr fun u hu ↦ ?_
      obtain ⟨i, _, hzero, rfl⟩ := mem_wallReflections.mp hu
      have hiJ : i ∈ leviRoots P b J := hy.root'_eq_zero_iff.mp (by simpa using hzero)
      have hs : (weylGroupFlipEquiv P).symm (weylGroup.ofIdx P.flip i) = weylGroup.ofIdx P i := by
        rw [MulEquiv.symm_apply_eq]
        exact Subtype.ext (by simp)
      refine ⟨weylGroup.ofIdx _ ⟨i, hiJ⟩, ?_⟩
      simp [hs]
    obtain ⟨v, hv⟩ := hle hmem
    refine ⟨v, fun x ↦ ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      MonoidHom.domRestrict_apply, MonoidHom.domRestrict_apply] at hv
    rw [Subgroup.smul_def, Subgroup.smul_def, ← Equiv.weightHom_apply_eq_smul, hv,
      Equiv.weightHom_apply_eq_smul]

end RootPairing.Base
