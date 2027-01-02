/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty
public import TauCeti.AlgebraicGeometry.Stack.Substack.Descent
import TauCeti.AlgebraicGeometry.Stack.Immersion.Smooth
import TauCeti.AlgebraicGeometry.Stack.Monomorphism.Rigidity
import TauCeti.AlgebraicGeometry.Stack.Substack.SmoothLocalProperty

/-!
# Substacks of equivalent stacks

An equivalence of stacks in groupoids `f : Y ⟶ X` identifies the substacks of `X` with those of
`Y`, by taking inverse images. This is the case of descent along `f` in which there is no condition:
every substack of the source of a fiberwise fully faithful morphism is invariant. Corresponding
substacks are open, closed or locally closed simultaneously by
`TauCeti.AlgebraicGeometry.Substack.isOpen_comap_iff` and its variants, and have the same
smooth-local properties.

## Main definitions

* `TauCeti.AlgebraicGeometry.Substack.comapOrderIso`: the substacks of equivalent stacks.

## Main results

* `TauCeti.AlgebraicGeometry.Substack.isInvariant_of_isFiberwiseFullyFaithful`: substacks of the
  source of a fiberwise fully faithful morphism are invariant.
* `TauCeti.AlgebraicGeometry.Substack.hasSmoothLocalProperty_toStack_comap_iff_of_isFiberwiseEquiv`:
  invariance of smooth-local properties of substacks.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry (Scheme)
open StackInGroupoids

universe u

variable {X Y : StackInGroupoids.{u}} {f : Y.Hom X}

/-- A fiberwise equivalence of stacks in groupoids is locally essentially surjective. -/
theorem StackInGroupoids.Hom.IsFiberwiseEquiv.isLocallyEssSurj (hf : f.IsFiberwiseEquiv) :
    f.IsLocallyEssSurj Scheme.fppfTopology :=
  ((Hom.isFiberwiseEquiv_iff_isFiberwiseFullyFaithful_and_isLocallyEssSurj f).1 hf).2

namespace Substack

/-- Every substack of the source of a fiberwise fully faithful morphism is invariant. -/
theorem isInvariant_of_isFiberwiseFullyFaithful (hf : f.IsFiberwiseFullyFaithful)
    (W : Substack Y) : W.IsInvariant f :=
  (isInvariant_iff f W).2 fun T _ _ e ↦
    have := ((Hom.isFiberwiseFullyFaithful_iff f).1 hf T).1
    have := ((Hom.isFiberwiseFullyFaithful_iff f).1 hf T).2
    (W.prop _).prop_iff_of_iso ((f.app _).toFunctor.preimageIso e)

/-- **Substacks of equivalent stacks.** Taking inverse images under a fiberwise equivalence
`f : Y ⟶ X` is an isomorphism from the ordered set of substacks of `X` to that of `Y`. -/
def comapOrderIso (hf : f.IsFiberwiseEquiv) : Substack X ≃o Substack Y where
  toFun := comap f
  invFun := kernMap f
  left_inv := have := hf.isLocallyEssSurj; kernMap_comap f
  right_inv W := (comap_kernMap_eq_iff f W).2
    (isInvariant_of_isFiberwiseFullyFaithful hf.isFiberwiseFullyFaithful W)
  map_rel_iff' := have := hf.isLocallyEssSurj; comap_le_comap_iff f

@[simp]
theorem comapOrderIso_apply (hf : f.IsFiberwiseEquiv) (Z : Substack X) :
    comapOrderIso hf Z = Z.comap f := (rfl)

@[simp]
theorem comapOrderIso_symm_apply (hf : f.IsFiberwiseEquiv) (W : Substack Y) :
    (comapOrderIso hf).symm W = W.kernMap f := (rfl)

/-- Corresponding substacks of equivalent stacks have the same smooth-local properties. -/
theorem hasSmoothLocalProperty_toStack_comap_iff_of_isFiberwiseEquiv
    {P : ObjectProperty Scheme.{u}} [IsSmoothLocal P] (hf : f.IsFiberwiseEquiv) (Z : Substack X) :
    HasSmoothLocalProperty P (Z.comap f).toStack.toSchPseudofunctor ↔
      HasSmoothLocalProperty P Z.toStack.toSchPseudofunctor :=
  hasSmoothLocalProperty_toStack_comap_iff Z (representableProperty_inf_iff.2
    ⟨hf.isOpenImmersion.smoothSpace,
      hf.representableProperty (MorphismProperty.isomorphisms_le_of_containsIdentities _)⟩)

end Substack

end TauCeti.AlgebraicGeometry
