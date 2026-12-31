/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.SmoothLocalProperty
public import TauCeti.AlgebraicGeometry.Stack.Substack.Lattice
import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme

/-!
# Smooth-local properties of substacks

Let `P` be a smooth-local property of schemes, for instance being reduced or locally Noetherian. For
a smooth morphism `f : Y ⟶ X` representable by algebraic spaces and a substack `Z` of `X`, the
projection `Y ×_X Z ⟶ Z` is smooth, so the inverse image of `Z` in `Y` has `P` if `Z` has, and the
converse holds if `f` is also surjective. In particular `Z` has `P` exactly when its inverse image
in a smooth atlas `U` of `X` has `P`, and if this inverse image is given by a monomorphism of
schemes `V ⟶ U`, this means that the scheme `V` has `P`.

Locally closed substacks of a locally Noetherian stack are locally Noetherian, since an immersion is
locally of finite type (Stacks, Lemmas 101.17.4 and 101.17.5).

## Main results

* `TauCeti.AlgebraicGeometry.Substack.hasSmoothLocalProperty_toStack_comap_iff`: a substack has `P`
  exactly when its inverse image under a smooth surjective morphism has `P`.
* `TauCeti.AlgebraicGeometry.Substack.hasSmoothLocalProperty_toStack_ofMono_iff`: the substack given
  by a monomorphism of schemes `V ⟶ S` has `P` exactly when `V` has `P`.
* `TauCeti.AlgebraicGeometry.IsLocallyNoetherianStack.toStack_of_isLocallyClosed`: locally closed
  substacks of locally Noetherian stacks.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry StackInGroupoids

universe u

variable {P : ObjectProperty Scheme.{u}} {X Y : StackInGroupoids.{u}}

namespace Substack

/-- The range of a morphism fully faithful on fibres has the property `P` exactly when the source of
the morphism does. -/
theorem hasSmoothLocalProperty_toStack_range_iff (f : Y.Hom X) (hf : f.IsFiberwiseFullyFaithful) :
    HasSmoothLocalProperty P (range f hf).toStack.toSchPseudofunctor ↔
      HasSmoothLocalProperty P Y.toSchPseudofunctor :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((toRange f hf).app S).toFunctor.IsEquivalence :=
    (Hom.isFiberwiseEquiv_iff _).1 (isFiberwiseEquiv_toRange f hf) S.as.unop
  (hasSmoothLocalProperty_iff_of_isEquivalence (toRange f hf)).symm

/-- The largest substack of `X` has the property `P` exactly when `X` does. -/
theorem hasSmoothLocalProperty_toStack_top_iff :
    HasSmoothLocalProperty P (⊤ : Substack X).toStack.toSchPseudofunctor ↔
      HasSmoothLocalProperty P X.toSchPseudofunctor := by
  rw [← range_id]
  exact hasSmoothLocalProperty_toStack_range_iff _ _

/-- The substack given by a monomorphism of schemes `j : V ⟶ S` has the smooth-local property `P`
exactly when the scheme `V` does. -/
theorem hasSmoothLocalProperty_toStack_ofMono_iff [IsSmoothLocal P] {V S : Scheme.{u}} (j : V ⟶ S)
    [Mono j] : HasSmoothLocalProperty P (ofMono j).toStack.toSchPseudofunctor ↔ P V := by
  rw [ofMono_eq_range]
  exact (hasSmoothLocalProperty_toStack_range_iff _ _).trans hasSmoothLocalProperty_ofScheme_iff

/-- A substack `Z` has the smooth-local property `P` exactly when its inverse image under a morphism
`f` does, if `f` is representable by algebraic spaces, smooth and surjective, for instance a smooth
atlas. -/
theorem hasSmoothLocalProperty_toStack_comap_iff [IsSmoothLocal P] (Z : Substack X) {f : Y.Hom X}
    (hf : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) f) :
    HasSmoothLocalProperty P (Z.comap f).toStack.toSchPseudofunctor ↔
      HasSmoothLocalProperty P Z.toStack.toSchPseudofunctor := by
  rw [← range_twoFiberProduct_fst]
  exact (hasSmoothLocalProperty_toStack_range_iff (Y := twoFiberProduct f Z.ι) _ _).trans
    (hasSmoothLocalProperty_iff_of_smooth_surjective (hf.baseChange_snd Z.ι))

end Substack

/-- If a substack `Z` has the smooth-local property `P`, then so does its inverse image under a
smooth morphism representable by algebraic spaces. -/
theorem HasSmoothLocalProperty.toStack_comap [IsSmoothLocal P] {Z : Substack X}
    (hZ : HasSmoothLocalProperty P Z.toStack.toSchPseudofunctor) {f : Y.Hom X}
    (hf : RepresentableProperty Spaces.SmoothSpace f) :
    HasSmoothLocalProperty P (Z.comap f).toStack.toSchPseudofunctor := by
  rw [← Substack.range_twoFiberProduct_fst]
  exact (Substack.hasSmoothLocalProperty_toStack_range_iff (Y := twoFiberProduct f Z.ι) _ _).2
    (hZ.of_smoothSpace (hf.baseChange_snd Z.ι))

/-- If a substack `Z` has the smooth-local property `P`, then so does its intersection with an open
substack. -/
theorem HasSmoothLocalProperty.toStack_inf_of_isOpen [IsSmoothLocal P] {Z W : Substack X}
    (hZ : HasSmoothLocalProperty P Z.toStack.toSchPseudofunctor) (hW : W.IsOpen) :
    HasSmoothLocalProperty P (Z ⊓ W).toStack.toSchPseudofunctor := by
  rw [← Substack.range_comap_ι_comp_ι]
  exact (Substack.hasSmoothLocalProperty_toStack_range_iff _ _).2 (hZ.of_isOpen (hW.comap Z.ι))

/-- **Locally closed substacks of a locally Noetherian stack are locally Noetherian** (Stacks,
Lemmas 101.17.4 and 101.17.5). This applies to closed substacks by
`Substack.IsClosed.isLocallyClosed`. -/
theorem IsLocallyNoetherianStack.toStack_of_isLocallyClosed
    (hX : IsLocallyNoetherianStack X.toSchPseudofunctor) {Z : Substack X}
    (hZ : Z.IsLocallyClosed) : IsLocallyNoetherianStack Z.toStack.toSchPseudofunctor := by
  obtain ⟨U, a, ha, hU⟩ := hasSmoothLocalProperty_iff.1 hX
  -- The inverse image of `Z` in the atlas `U` is an immersed subscheme `P` of `U`.
  obtain ⟨P, hP, h⟩ := Substack.isLocallyClosed_iff_exists_subobject.1 (hZ.comap a)
  refine (Z.hasSmoothLocalProperty_toStack_comap_iff
    (smoothAtlas_iff_representableProperty.1 ha)).1 ?_
  rw [← h]
  exact (Substack.hasSmoothLocalProperty_toStack_ofMono_iff _).2
    (LocallyOfFiniteType.isLocallyNoetherian P.arrow)

end TauCeti.AlgebraicGeometry
