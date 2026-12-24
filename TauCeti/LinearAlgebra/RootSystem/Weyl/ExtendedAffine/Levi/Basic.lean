/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Conjugation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import TauCeti.LinearAlgebra.RootSystem.Coxeter.BasedAut
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length

/-!
# The extended affine Weyl group of a standard Levi subgroup

Let `b` be a base of a finite reduced crystallographic root pairing `P` with Weyl group `W`,
coweight space `N` and coweight lattice `P∨`. A set `J` of simple roots determines a standard Levi
subgroup with the same maximal torus, whose Weyl group is the standard parabolic subgroup `W_J` of
`W`. Its extended affine Weyl group is the subgroup

`W_{ext,J} = P∨ ⋊ W_J`

of `W_ext = P∨ ⋊ W` (`RootPairing.Base.leviExtendedAffineWeylGroup`): all translations are kept, and
the linear parts are restricted to `W_J`. The Weyl group acts on `N` through
`RootPairing.coweightAffineHom`.

## Main definitions

* `RootPairing.Base.leviExtendedAffineWeylGroup`: the group `W_{ext,J}`.

## Main results

* `RootPairing.Base.constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff`: the
  product of the translation by `x` and `w ∈ W` lies in `W_{ext,J}` exactly when `x ∈ P∨` and
  `w ∈ W_J`.
* `RootPairing.Base.leviExtendedAffineWeylGroup_univ`: for `J` the set of all simple roots,
  `W_{ext,J} = W_ext`.
* `RootPairing.Base.conj_mem_leviExtendedAffineWeylGroup_iff`: a based automorphism `δ`
  conjugates `W_{ext,J}` to `W_{ext,δ J}`.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3 (the Iwahori–Weyl group of a standard Levi
  subgroup).
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (J : Set b.support)

/-- The **extended affine Weyl group `P∨ ⋊ W_J` of the standard Levi subgroup** of a set `J` of
simple roots: the affine automorphisms of the coweight space whose linear part is the action of an
element of the standard parabolic subgroup `W_J` and whose translation part lies in the coweight
lattice. -/
noncomputable def leviExtendedAffineWeylGroup : Subgroup (N ≃ᵃ[R] N) :=
  AffineEquiv.semidirectSubgroup
    (((weylCoxeterSystem P b).parabolic J).map
      (AffineEquiv.linearHom.comp (P.coweightAffineHom.comp P.weylGroup.subtype)))
    P.coweightLattice.toAddSubgroup <| by
      rintro _ ⟨w, -, rfl⟩ v hv
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, AffineEquiv.linearHom_apply,
        Subgroup.coe_subtype, linear_coweightAffineHom]
      exact (w : P.Aut).coweightEquiv_symm_apply_mem_coweightLattice hv

variable {b J} {J' : Set b.support} {f : N ≃ᵃ[R] N} {x : N} {w : P.weylGroup}

/-- The elements of `P∨ ⋊ W_J` are the products of a translation by an element of `P∨` and an
element of `W_J`. -/
theorem mem_leviExtendedAffineWeylGroup_iff :
    f ∈ b.leviExtendedAffineWeylGroup J ↔ ∃ x ∈ P.coweightLattice,
      ∃ w ∈ (weylCoxeterSystem P b).parabolic J,
        AffineEquiv.constVAdd R N x * P.coweightAffineHom w = f := by
  rw [leviExtendedAffineWeylGroup, AffineEquiv.mem_semidirectSubgroup_iff]
  constructor
  · rintro ⟨⟨w, hw, h⟩, hx⟩
    refine ⟨f 0, hx, w, hw, AffineEquiv.ext fun y ↦ ?_⟩
    rw [f.apply_eq_linear_add y, ← h, add_comm]
    simp
  · rintro ⟨x, hx, w, hw, rfl⟩
    refine ⟨⟨w, hw, LinearEquiv.ext fun y ↦ ?_⟩, by simpa using hx⟩
    simp only [← AffineEquiv.linearHom_apply, map_mul, MonoidHom.comp_apply, Subgroup.coe_subtype]
    simp only [AffineEquiv.linearHom_apply, AffineEquiv.linear_constVAdd, mul_apply_eq_comp,
      LinearEquiv.refl_apply]

/-- **The product of the translation by `x` and an element `w` of the Weyl group lies in
`P∨ ⋊ W_J` exactly when `x ∈ P∨` and `w ∈ W_J`.** -/
@[simp]
theorem constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff :
    AffineEquiv.constVAdd R N x * P.coweightAffineHom w ∈ b.leviExtendedAffineWeylGroup J ↔
      x ∈ P.coweightLattice ∧ w ∈ (weylCoxeterSystem P b).parabolic J := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hw⟩ ↦ mem_leviExtendedAffineWeylGroup_iff.2 ⟨x, hx, w, hw, rfl⟩⟩
  obtain ⟨x', hx', w', hw', h⟩ := mem_leviExtendedAffineWeylGroup_iff.1 h
  -- The translation parts agree, and the Weyl group acts faithfully on the coweight space.
  obtain rfl : x' = x := by simpa using congr($h 0)
  have hlin := congr(AffineEquiv.linear $(mul_left_cancel h))
  rw [linear_coweightAffineHom, linear_coweightAffineHom] at hlin
  have hcoweight := LinearEquiv.symm_bijective.injective hlin
  rw [← Equiv.coweightHom_op, ← Equiv.coweightHom_op] at hcoweight
  obtain rfl : w' = w := Subtype.val_injective <| Equiv.coweightHom_injective P <|
    MulOpposite.unop_injective hcoweight
  exact ⟨hx', hw'⟩

@[simp]
theorem constVAdd_mem_leviExtendedAffineWeylGroup_iff :
    AffineEquiv.constVAdd R N x ∈ b.leviExtendedAffineWeylGroup J ↔ x ∈ P.coweightLattice := by
  have h := constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff (b := b) (J := J)
    (x := x) (w := 1)
  rwa [OneMemClass.coe_one, map_one, mul_one, and_iff_left (one_mem _)] at h

@[simp]
theorem coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff :
    P.coweightAffineHom w ∈ b.leviExtendedAffineWeylGroup J ↔
      w ∈ (weylCoxeterSystem P b).parabolic J := by
  have h := constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff (b := b) (J := J)
    (x := 0) (w := w)
  rwa [AffineEquiv.constVAdd_zero, ← AffineEquiv.one_def, one_mul,
    and_iff_right (zero_mem _)] at h

variable (b) in
/-- Enlarging `J` enlarges `P∨ ⋊ W_J`. -/
theorem leviExtendedAffineWeylGroup_mono (h : J ⊆ J') :
    b.leviExtendedAffineWeylGroup J ≤ b.leviExtendedAffineWeylGroup J' := fun f hf ↦ by
  obtain ⟨x, hx, w, hw, rfl⟩ := mem_leviExtendedAffineWeylGroup_iff.1 hf
  exact mem_leviExtendedAffineWeylGroup_iff.2
    ⟨x, hx, w, (weylCoxeterSystem P b).parabolic_mono h hw, rfl⟩

variable (b) in
/-- **The Levi subgroup of the set of all simple roots is the whole group.** -/
@[simp]
theorem leviExtendedAffineWeylGroup_univ :
    b.leviExtendedAffineWeylGroup univ = P.extendedAffineWeylGroup := by
  have h : ((weylCoxeterSystem P b).parabolic univ).map
      (AffineEquiv.linearHom.comp (P.coweightAffineHom.comp P.weylGroup.subtype)) =
        Subgroup.closure (range P.coreflection) := by
    rw [CoxeterSystem.parabolic_univ, ← MonoidHom.comp_assoc, ← Subgroup.map_map,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype, ← MonoidHom.domRestrict_range]
    exact range_domRestrict_weylGroup fun i ↦ by simp [LinearEquiv.toAffineEquiv]
  ext f
  rw [leviExtendedAffineWeylGroup, AffineEquiv.mem_semidirectSubgroup_iff, h,
    mem_extendedAffineWeylGroup_iff, Submodule.mem_toAddSubgroup]

/-- `P∨ ⋊ W_J` is a subgroup of the extended affine Weyl group. -/
theorem leviExtendedAffineWeylGroup_le :
    b.leviExtendedAffineWeylGroup J ≤ P.extendedAffineWeylGroup :=
  (b.leviExtendedAffineWeylGroup_mono (subset_univ J)).trans b.leviExtendedAffineWeylGroup_univ.le

/-- **A based automorphism `δ` conjugates `P∨ ⋊ W_J` to `P∨ ⋊ W_{δ J}`.** -/
@[simp]
theorem conj_mem_leviExtendedAffineWeylGroup_iff {δ : b.basedAut} :
    P.coweightAffineHom δ * f * (P.coweightAffineHom δ)⁻¹ ∈ b.leviExtendedAffineWeylGroup
        (b.supportPerm (mem_basedAut_iff_forall_mem_support.1 δ.property) '' J) ↔
      f ∈ b.leviExtendedAffineWeylGroup J := by
  have key {δ : b.basedAut} {J : Set b.support} {f : N ≃ᵃ[R] N}
      (hf : f ∈ b.leviExtendedAffineWeylGroup J) :
      P.coweightAffineHom δ * f * (P.coweightAffineHom δ)⁻¹ ∈ b.leviExtendedAffineWeylGroup
        (b.supportPerm (mem_basedAut_iff_forall_mem_support.1 δ.property) '' J) := by
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_leviExtendedAffineWeylGroup_iff.1 hf
    refine mem_leviExtendedAffineWeylGroup_iff.2
      ⟨_, (δ : P.Aut).coweightEquiv_symm_apply_mem_coweightLattice hx, b.conjWeylGroup δ w, ?_, ?_⟩
    · rwa [conjWeylGroup_eq_diagramAut, CoxeterSystem.diagramAut_mem_parabolic_image_iff]
    · rw [coe_conjWeylGroup_apply, map_mul, map_mul, map_inv, ← linear_coweightAffineHom,
        ← AffineEquiv.mul_constVAdd_mul_inv]
      group
  refine ⟨fun h ↦ ?_, key⟩
  have hsymm : b.supportPerm (mem_basedAut_iff_forall_mem_support.1 (δ⁻¹).property) =
      (b.supportPerm (mem_basedAut_iff_forall_mem_support.1 δ.property)).symm :=
    _root_.Equiv.ext fun i ↦ Subtype.ext (by simp)
  simpa [mul_assoc, hsymm, _root_.Equiv.symm_image_image] using key (δ := δ⁻¹) h

end RootPairing.Base
