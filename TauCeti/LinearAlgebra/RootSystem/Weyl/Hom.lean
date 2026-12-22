/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# The Weyl group along a morphism of root pairings

A morphism `f : P.Hom Q` of root pairings consists of transposed maps of weight and coweight spaces
matching roots with roots and coroots with coroots along a bijection of the index types. Its weight
map need be neither injective nor surjective: the restriction of the characters of a maximal torus
to that of the derived subgroup, and the inclusion of the character lattice of an adjoint group into
that of a cover, are both of this form. Since the Weyl group of a finite crystallographic root
pairing over a domain of characteristic zero acts faithfully on the roots, `f` induces an
isomorphism of Weyl groups. For equivalences of root pairings this is
`RootPairing.Equiv.weylGroupEquiv`, which needs none of these hypotheses.

## Main definitions

* `RootPairing.Hom.weylGroupEquiv`: the isomorphism `P.weylGroup ≃* Q.weylGroup` induced by a
  morphism of finite crystallographic root pairings over a domain of characteristic zero.

## Main results

* `RootPairing.weylGroupToPerm_injective_of_isCrystallographic`: the Weyl group of a finite
  crystallographic root pairing over a domain of characteristic zero acts faithfully on the root
  indices.
* `RootPairing.Hom.weylGroupEquiv_ofIdx`: the isomorphism matches the reflections in corresponding
  roots.
* `RootPairing.Hom.weylGroupEquiv_smul_weightMap`: the weight map is equivariant.
* `RootPairing.Hom.isPos_indexEquiv_iff`: a morphism sending simple roots to simple roots preserves
  and reflects positivity.
* `RootPairing.Hom.mem_inversions_weylGroupEquiv_iff` and
  `RootPairing.Hom.weylSign_weylGroupEquiv`: it preserves inversions and signs.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part II, §1.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1.
-/

public section

noncomputable section

namespace RootPairing

open TauCeti

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

/-- The Weyl group of a finite crystallographic root pairing over a domain of characteristic zero
acts faithfully on the root indices. The roots need not span the weight space. -/
theorem weylGroupToPerm_injective_of_isCrystallographic [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] :
    Function.Injective P.weylGroupToPerm := by
  have := Fintype.ofFinite ι
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦
    weylGroup.eq_one_of_forall_smul_root_eq fun i ↦ ?_
  rw [P.weylGroup_apply_root, hw, Equiv.Perm.one_apply]

namespace Hom

section WeylGroup

variable (f : P.Hom Q)

/-- The index bijection of a morphism conjugates the permutations of the roots induced by one Weyl
group into those induced by the other. -/
private lemma map_range_weylGroupToPerm :
    P.weylGroupToPerm.range.map (f.indexEquiv.permCongrHom : Equiv.Perm ι →* Equiv.Perm ι₂) =
      Q.weylGroupToPerm.range := by
  rw [range_weylGroupToPerm, range_weylGroupToPerm, MonoidHom.map_closure, ← Set.range_comp,
    ← f.indexEquiv.surjective.range_comp Q.reflectionPerm]
  congr 2
  ext i j
  simp [Equiv.permCongr_apply]

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

include f in
/-- The Weyl group of the target of a morphism from a finite crystallographic root pairing also acts
faithfully on the root indices, because the target is finite and crystallographic too. -/
private lemma weylGroupToPerm_target_injective : Function.Injective Q.weylGroupToPerm :=
  have := Finite.of_equiv ι f.indexEquiv
  have : Q.IsCrystallographic := f.isValuedIn ℤ
  weylGroupToPerm_injective_of_isCrystallographic

/-- **The isomorphism of Weyl groups induced by a morphism of root pairings**, for finite
crystallographic root pairings over a domain of characteristic zero. It sends the
reflection in a root to the reflection in the corresponding root
(`RootPairing.Hom.weylGroupEquiv_ofIdx`). The weight map of the morphism need be neither injective
nor surjective. -/
def weylGroupEquiv : P.weylGroup ≃* Q.weylGroup :=
  (MonoidHom.ofInjective weylGroupToPerm_injective_of_isCrystallographic).trans <|
    (f.indexEquiv.permCongrHom.subgroupMap _).trans <|
      (MulEquiv.subgroupCongr f.map_range_weylGroupToPerm).trans
        (MonoidHom.ofInjective f.weylGroupToPerm_target_injective).symm

/-- The isomorphism of Weyl groups is compatible with the actions on root indices. -/
theorem weylGroupToPerm_weylGroupEquiv (w : P.weylGroup) :
    Q.weylGroupToPerm (f.weylGroupEquiv w) = f.indexEquiv.permCongr (P.weylGroupToPerm w) := by
  simp only [weylGroupEquiv, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm,
    MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply, MonoidHom.ofInjective_apply,
    Equiv.permCongrHom_coe]

/-- The isomorphism of Weyl groups is compatible with the actions on root indices, pointwise. -/
theorem weylGroupToPerm_weylGroupEquiv_indexEquiv (w : P.weylGroup) (i : ι) :
    Q.weylGroupToPerm (f.weylGroupEquiv w) (f.indexEquiv i) =
      f.indexEquiv (P.weylGroupToPerm w i) := by
  rw [weylGroupToPerm_weylGroupEquiv, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- The isomorphism of Weyl groups sends the reflection in a root to the reflection in the
corresponding root. -/
@[simp]
theorem weylGroupEquiv_ofIdx (i : ι) :
    f.weylGroupEquiv (weylGroup.ofIdx P i) = weylGroup.ofIdx Q (f.indexEquiv i) := by
  refine f.weylGroupToPerm_target_injective (_root_.Equiv.ext fun j ↦ ?_)
  obtain ⟨j, rfl⟩ := f.indexEquiv.surjective j
  rw [weylGroupToPerm_weylGroupEquiv_indexEquiv, weylGroupToPerm_ofIdx_apply,
    weylGroupToPerm_ofIdx_apply, f.indexEquiv_reflectionPerm]

/-- The weight map of a morphism of root pairings is equivariant for the isomorphism of Weyl
groups. -/
theorem weylGroupEquiv_smul_weightMap (w : P.weylGroup) (x : M) :
    f.weylGroupEquiv w • f.weightMap x = f.weightMap (w • x) := by
  suffices ∀ (g : P.Aut) (hg : g ∈ P.weylGroup) (x : M),
      f.weylGroupEquiv ⟨g, hg⟩ • f.weightMap x = f.weightMap ((⟨g, hg⟩ : P.weylGroup) • x) from
    this w w.property x
  intro g hg
  induction hg using weylGroup.induction with
  | mem i =>
    intro x
    have h : (⟨Equiv.reflection P i, P.reflection_mem_weylGroup i⟩ : P.weylGroup) =
      weylGroup.ofIdx P i := rfl
    rw [h, weylGroupEquiv_ofIdx, weylGroup.ofIdx_smul, weylGroup.ofIdx_smul,
      Equiv.reflection_smul, Equiv.reflection_smul, f.weightMap_reflection]
  | one => intro x; simp [show (⟨1, one_mem _⟩ : P.weylGroup) = 1 from rfl]
  | mul a b ha hb iha ihb =>
    intro x
    rw [← Submonoid.mk_mul_mk _ _ _ ha hb, map_mul, mul_smul, mul_smul, ihb, iha]

end WeylGroup

section Base

variable [CharZero R] {b : P.Base} {b' : Q.Base} (f : P.Hom Q)
  (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support)

include hb

/-- **A morphism of root pairings sending simple roots to simple roots preserves and reflects
positivity.** -/
theorem isPos_indexEquiv_iff (i : ι) : b'.IsPos (f.indexEquiv i) ↔ b.IsPos i := by
  have hpos {i : ι} (hi : b.IsPos i) : b'.IsPos (f.indexEquiv i) := by
    rw [b.isPos_iff_root_mem_closure] at hi
    rw [b'.isPos_iff_root_mem_closure, ← f.root_weightMap_apply]
    refine (AddSubmonoid.closure_mono ?_) (AddMonoidHom.map_mclosure f.weightMap.toAddMonoidHom _ ▸
      AddSubmonoid.mem_map_of_mem f.weightMap.toAddMonoidHom hi)
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨f.indexEquiv j, hb j hj, (f.root_weightMap_apply P Q j).symm⟩
  refine ⟨fun h ↦ ?_, hpos⟩
  by_contra hi
  have hneg : b.IsPos (P.reflectionPerm i i) := by
    rwa [isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots]
  have := hpos hneg
  rw [f.indexEquiv_reflectionPerm, isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots] at this
  exact this h

variable [Finite ι] [IsDomain R] [P.IsCrystallographic]

/-- **A morphism of root pairings sending simple roots to simple roots preserves and reflects
inversions.** -/
theorem mem_inversions_weylGroupEquiv_iff (w : P.weylGroup) (i : ι) :
    f.indexEquiv i ∈ inversions Q b' (f.weylGroupEquiv w) ↔ i ∈ inversions P b w := by
  rw [mem_inversions, mem_inversions, weylGroupToPerm_weylGroupEquiv_indexEquiv,
    f.isPos_indexEquiv_iff hb, f.isPos_indexEquiv_iff hb]

end Base

/-- The isomorphism of Weyl groups induced by a morphism of root pairings preserves the sign
character, whatever the bases. -/
theorem weylSign_weylGroupEquiv [Finite ι] [Finite ι₂] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [Q.IsCrystallographic] [Q.IsReduced]
    (b : P.Base) (b' : Q.Base) (f : P.Hom Q) (w : P.weylGroup) :
    weylSign Q b' (f.weylGroupEquiv w) = weylSign P b w :=
  DFunLike.congr_fun (eq_weylSign_of_forall_ofIdx P b
    (f := (weylSign Q b').comp f.weylGroupEquiv.toMonoidHom) fun i ↦ by
      simp) w

end Hom

end RootPairing
