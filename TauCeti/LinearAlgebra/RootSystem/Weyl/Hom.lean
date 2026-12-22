/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.ReflectionPerm

/-!
# The Weyl group along a morphism of root pairings

A morphism `f : P.Hom Q` of root pairings consists of transposed maps of weight and coweight spaces
matching roots with roots and coroots with coroots along a bijection of the index types. Its weight
map need be neither injective nor surjective: the restriction of the characters of a maximal torus
to that of the derived subgroup, and the inclusion of the character lattice of an adjoint group into
that of a cover, are both of this form. Since the Weyl group of a finite anisotropic root
pairing over a domain acts faithfully on the roots, `f` induces an isomorphism of Weyl groups. This
covers finite crystallographic root pairings over a domain of characteristic zero. For equivalences
of root pairings the isomorphism is `RootPairing.Equiv.weylGroupEquiv`, which needs none of these
hypotheses.

## Main definitions

* `RootPairing.Hom.weylGroupEquiv`: the isomorphism `P.weylGroup ≃* Q.weylGroup` induced by a
  morphism from a finite anisotropic root pairing over a domain.

## Main results

* `RootPairing.weylGroupToPerm_injective_of_isAnisotropic`: the Weyl group of a finite anisotropic
  root pairing over a domain acts faithfully on the root indices.
* `RootPairing.Hom.isAnisotropic`: the target of a morphism from a finite anisotropic root pairing
  is anisotropic.
* `RootPairing.Hom.weylGroupEquiv_ofIdx`: the isomorphism matches the reflections in corresponding
  roots.
* `RootPairing.Hom.weylGroupEquiv_smul_weightMap`: the weight map is equivariant.
* `RootPairing.Equiv.weylGroupEquiv_toHom`: for an equivalence of root pairings the isomorphism is
  `RootPairing.Equiv.weylGroupEquiv`.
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

/-- The Weyl group of a finite anisotropic root pairing over a domain acts faithfully on the root
indices. The roots need not span the weight space. -/
theorem weylGroupToPerm_injective_of_isAnisotropic [Fintype ι] [IsDomain R] [P.IsAnisotropic] :
    Function.Injective P.weylGroupToPerm := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦
    weylGroup.eq_one_of_forall_smul_root_eq fun i ↦ ?_
  rw [P.weylGroup_apply_root, hw, Equiv.Perm.one_apply]

namespace Hom

/-- The target of a morphism from a finite anisotropic root pairing is anisotropic: a morphism
preserves the pairings of roots with coroots, and the values of the root form at a root and of the
coroot form at a coroot are sums of squares of these. -/
theorem isAnisotropic [Fintype ι] [Fintype ι₂] [P.IsAnisotropic] (f : P.Hom Q) :
    Q.IsAnisotropic where
  rootForm_root_ne_zero i := by
    obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
    have h := IsAnisotropic.rootForm_root_ne_zero (P := P) i
    rw [rootForm_apply_apply] at h ⊢
    rw [← f.indexEquiv.sum_comp]
    simpa only [root_coroot'_eq_pairing, f.pairing] using h
  corootForm_coroot_ne_zero i := by
    obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
    have h := IsAnisotropic.corootForm_coroot_ne_zero (P := P) i
    rw [corootForm_apply_apply] at h ⊢
    rw [← f.indexEquiv.sum_comp]
    simpa only [root'_coroot_eq_pairing, f.pairing] using h

section WeylGroup

variable [Fintype ι] [IsDomain R] [P.IsAnisotropic] (f : P.Hom Q)

include f in
/-- The Weyl group of the target of a morphism from a finite anisotropic root pairing also acts
faithfully on the root indices, because the target is finite and anisotropic too. -/
private lemma weylGroupToPerm_target_injective : Function.Injective Q.weylGroupToPerm :=
  let _ := Fintype.ofEquiv ι f.indexEquiv
  have := f.isAnisotropic
  weylGroupToPerm_injective_of_isAnisotropic

/-- **The isomorphism of Weyl groups induced by a morphism of root pairings**, for a finite
anisotropic source over a domain. It sends the reflection in a root to the reflection in the
corresponding root (`RootPairing.Hom.weylGroupEquiv_ofIdx`). The weight map of the morphism need be
neither injective nor surjective. -/
def weylGroupEquiv : P.weylGroup ≃* Q.weylGroup :=
  weylGroupEquivOfIndexEquiv P Q f.indexEquiv f.indexEquiv_reflectionPerm
    weylGroupToPerm_injective_of_isAnisotropic f.weylGroupToPerm_target_injective

/-- The isomorphism of Weyl groups is compatible with the actions on root indices. -/
theorem weylGroupToPerm_weylGroupEquiv (w : P.weylGroup) :
    Q.weylGroupToPerm (f.weylGroupEquiv w) = f.indexEquiv.permCongr (P.weylGroupToPerm w) :=
  weylGroupToPerm_weylGroupEquivOfIndexEquiv ..

/-- The isomorphism of Weyl groups is compatible with the actions on root indices, pointwise. -/
theorem weylGroupToPerm_weylGroupEquiv_indexEquiv (w : P.weylGroup) (i : ι) :
    Q.weylGroupToPerm (f.weylGroupEquiv w) (f.indexEquiv i) =
      f.indexEquiv (P.weylGroupToPerm w i) := by
  rw [weylGroupToPerm_weylGroupEquiv, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- The isomorphism of Weyl groups sends the reflection in a root to the reflection in the
corresponding root. -/
@[simp]
theorem weylGroupEquiv_ofIdx (i : ι) :
    f.weylGroupEquiv (weylGroup.ofIdx P i) = weylGroup.ofIdx Q (f.indexEquiv i) :=
  weylGroupEquivOfIndexEquiv_ofIdx ..

/-- For an equivalence of root pairings, the isomorphism of Weyl groups induced by the underlying
morphism is `RootPairing.Equiv.weylGroupEquiv`. -/
theorem _root_.RootPairing.Equiv.weylGroupEquiv_toHom (e : P.Equiv Q) :
    e.toHom.weylGroupEquiv = e.weylGroupEquiv :=
  MulEquiv.ext fun w ↦ e.toHom.weylGroupToPerm_target_injective <| by
    rw [weylGroupToPerm_weylGroupEquiv, Equiv.weylGroupToPerm_weylGroupEquiv]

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
    -- This element is the definition of `weylGroup.ofIdx P i`.
    have h : (⟨Equiv.reflection P i, P.reflection_mem_weylGroup i⟩ : P.weylGroup) =
      weylGroup.ofIdx P i := rfl
    rw [h, weylGroupEquiv_ofIdx, weylGroup.ofIdx_smul, weylGroup.ofIdx_smul,
      Equiv.reflection_smul, Equiv.reflection_smul, f.weightMap_reflection]
  | one =>
    intro x
    -- This element is the definition of the identity of the subgroup `P.weylGroup`.
    have h : (⟨1, one_mem _⟩ : P.weylGroup) = 1 := rfl
    simp [h]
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

variable [Fintype ι] [IsDomain R] [P.IsAnisotropic]

/-- **A morphism of root pairings sending simple roots to simple roots preserves and reflects
inversions.** -/
theorem mem_inversions_weylGroupEquiv_iff (w : P.weylGroup) (i : ι) :
    f.indexEquiv i ∈ inversions Q b' (f.weylGroupEquiv w) ↔ i ∈ inversions P b w := by
  rw [mem_inversions, mem_inversions, weylGroupToPerm_weylGroupEquiv_indexEquiv,
    f.isPos_indexEquiv_iff hb, f.isPos_indexEquiv_iff hb]

end Base

/-- The isomorphism of Weyl groups induced by a morphism of root pairings preserves the sign
character, whatever the bases. -/
theorem weylSign_weylGroupEquiv [Fintype ι] [Finite ι₂] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] [Q.IsCrystallographic] [Q.IsReduced]
    (b : P.Base) (b' : Q.Base) (f : P.Hom Q) (w : P.weylGroup) :
    weylSign Q b' (f.weylGroupEquiv w) = weylSign P b w :=
  DFunLike.congr_fun (eq_weylSign_of_forall_ofIdx P b
    (f := (weylSign Q b').comp f.weylGroupEquiv.toMonoidHom) fun i ↦ by
      simp) w

end Hom

end RootPairing
