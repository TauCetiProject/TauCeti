/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.Weyl.ReflectionPerm

/-!
# The Weyl group along a morphism of root pairings

A morphism `f : P.Hom Q` of root pairings consists of transposed maps of weight and coweight spaces
matching roots with roots and coroots with coroots along a bijection of the index types. Its weight
map need be neither injective nor surjective: the restriction of the characters of a maximal torus
to that of the derived subgroup, and the inclusion of the character lattice of an adjoint group into
that of a cover, are both of this form. Since the Weyl group of a finite anisotropic root
pairing over a domain acts faithfully on the roots
(`RootPairing.weylGroupToPerm_injective_of_isAnisotropic`) and the target of `f` is anisotropic if
the source is (`RootPairing.Hom.isAnisotropic`), `f` induces an isomorphism of Weyl groups. This
covers finite crystallographic root pairings over a domain of characteristic zero. For equivalences
of root pairings the isomorphism is `RootPairing.Equiv.weylGroupEquiv`, which needs none of these
hypotheses.

## Main definitions

* `RootPairing.Hom.weylGroupEquiv`: the isomorphism `P.weylGroup ≃* Q.weylGroup` induced by a
  morphism from a finite anisotropic root pairing over a domain.

## Main results

* `RootPairing.Hom.weylGroupEquiv_ofIdx` and `RootPairing.Hom.weylGroupEquiv_symm_ofIdx`: the
  isomorphism matches the reflections in corresponding roots.
* `RootPairing.Hom.weylGroupEquiv_id` and `RootPairing.Hom.weylGroupEquiv_comp`: the construction
  is functorial, for composites of morphisms whose sources are finite and anisotropic.
* `RootPairing.Hom.weylGroupEquiv_smul_weightMap`: the weight map is equivariant.
* `RootPairing.Equiv.weylGroupEquiv_toHom`: for an equivalence of root pairings the isomorphism is
  `RootPairing.Equiv.weylGroupEquiv`.

In characteristic zero the isomorphism preserves inversions if the morphism sends simple roots to
simple roots (`RootPairing.Hom.mem_inversions_weylGroupEquiv_iff`). For finite crystallographic
reduced root pairings over a domain of characteristic zero it preserves signs, whatever the bases
(`RootPairing.Hom.weylSign_weylGroupEquiv`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part II, §1.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1.
-/

public section

noncomputable section

namespace RootPairing

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

namespace Hom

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
    Q.weylGroupToPerm (f.weylGroupEquiv w) = f.indexEquiv.permCongr (P.weylGroupToPerm w) := by
  rw [weylGroupEquiv, weylGroupToPerm_weylGroupEquivOfIndexEquiv]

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
  rw [weylGroupEquiv, weylGroupEquivOfIndexEquiv_ofIdx]

/-- The inverse isomorphism of Weyl groups sends the reflection in a root of the target to the
reflection in the corresponding root of the source. -/
@[simp]
theorem weylGroupEquiv_symm_ofIdx (j : ι₂) :
    f.weylGroupEquiv.symm (weylGroup.ofIdx Q j) = weylGroup.ofIdx P (f.indexEquiv.symm j) := by
  rw [weylGroupEquiv, weylGroupEquivOfIndexEquiv_symm_ofIdx]

/-- The isomorphism of Weyl groups induced by the identity morphism is the identity. -/
@[simp]
theorem weylGroupEquiv_id : (Hom.id P).weylGroupEquiv = MulEquiv.refl P.weylGroup :=
  MulEquiv.ext fun w ↦ weylGroupToPerm_injective_of_isAnisotropic <| by
    rw [weylGroupToPerm_weylGroupEquiv, MulEquiv.refl_apply]
    ext
    simp only [Equiv.permCongr_apply, id_indexEquiv_apply, id_indexEquiv_symm_apply]

/-- The isomorphism of Weyl groups induced by a composite is the composite of the induced
isomorphisms, if the source and the middle root pairing are finite and anisotropic. -/
@[simp]
theorem weylGroupEquiv_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃]
    [Module R N₃] {S : RootPairing ι₃ R M₃ N₃} [Fintype ι₂] [Q.IsAnisotropic] (g : Q.Hom S)
    (f : P.Hom Q) : (g.comp f).weylGroupEquiv = f.weylGroupEquiv.trans g.weylGroupEquiv :=
  MulEquiv.ext fun w ↦ g.weylGroupToPerm_target_injective <| by
    rw [MulEquiv.trans_apply, weylGroupToPerm_weylGroupEquiv, weylGroupToPerm_weylGroupEquiv,
      weylGroupToPerm_weylGroupEquiv]
    ext
    simp [Equiv.permCongr_apply]

/-- For an equivalence of root pairings, the isomorphism of Weyl groups induced by the underlying
morphism is `RootPairing.Equiv.weylGroupEquiv`. -/
theorem _root_.RootPairing.Equiv.weylGroupEquiv_toHom (e : P.Equiv Q) :
    e.toHom.weylGroupEquiv = e.weylGroupEquiv :=
  MulEquiv.ext fun w ↦ e.toHom.weylGroupToPerm_target_injective <| by
    rw [weylGroupToPerm_weylGroupEquiv, Equiv.weylGroupToPerm_weylGroupEquiv]

/-- The weight map of a morphism of root pairings is equivariant for the isomorphism of Weyl
groups. -/
@[simp]
theorem weylGroupEquiv_smul_weightMap (w : P.weylGroup) (x : M) :
    f.weylGroupEquiv w • f.weightMap x = f.weightMap (w • x) := by
  obtain ⟨g, hg⟩ := w
  induction hg using weylGroup.induction generalizing x with
  | mem i =>
    rw [weylGroup.mk_reflection_eq_ofIdx, weylGroupEquiv_ofIdx, weylGroup.ofIdx_smul,
      weylGroup.ofIdx_smul, Equiv.reflection_smul, Equiv.reflection_smul, f.weightMap_reflection]
  | one =>
    -- This element is the definition of the identity of the subgroup `P.weylGroup`.
    have h : (⟨1, one_mem _⟩ : P.weylGroup) = 1 := rfl
    simp [h]
  | mul a b ha hb iha ihb =>
    rw [← Submonoid.mk_mul_mk _ _ _ ha hb, map_mul, mul_smul, mul_smul, ihb, iha]

end Hom

end RootPairing
