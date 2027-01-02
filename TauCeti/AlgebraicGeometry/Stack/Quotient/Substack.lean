/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Quotient.Action
public import TauCeti.AlgebraicGeometry.Stack.Substack.Descent
public import TauCeti.AlgebraicGeometry.Stack.Substack.Integral
import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Stack.Quotient.Iso
import TauCeti.AlgebraicGeometry.Stack.Substack.SmoothLocalProperty

/-!
# Substacks of quotient stacks

Let `G` be a group scheme over `S` acting on schemes `W` and `X` over `S`, and let `j : W ⟶ X` be a
`G`-equivariant monomorphism. Then the substack of `X` given by `j` is invariant, so it descends to
a substack `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.substack G j` of `[X/G]`, the
unique one whose inverse image in `X` is `W`. This is the substack usually written
`[W/G] ⊆ [X/G]`; the equivalence of its stack with the quotient stack `[W/G]` is not proved here.

The substack is open, closed or locally closed exactly when `j` is an immersion of this kind. If `G`
is smooth and affine over `S`, the substack has a smooth-local property, for instance being reduced,
exactly when the scheme `W` has, and it is an integral closed substack if `W` is an integral closed
subscheme of `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.substack G j`: the substack of `[X/G]`
  given by an equivariant monomorphism `j : W ⟶ X`.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.isInvariant_ofMono`: invariance.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.comap_π_eq_ofMono_iff`: the substack
  is determined by its inverse image in `X`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.support_substack_eq_iff`: comparison of
  supports.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient.isIntegralClosed_substack`: integral
  closed substacks from integral closed subschemes.
-/

public section

open CategoryTheory Bicategory Limits Opposite MonoidalCategory
open scoped Pseudofunctor.StrongTrans MonObj

universe u

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient

open _root_.AlgebraicGeometry SchPseudofunctor Substack

variable {S : Scheme.{u}} (G : Grp (Over S)) {W W' X : Over S} [ModObj G.X X]

section Definition

variable (j : W ⟶ X) [Mono j.left]

/-- The substack `[W/G]` of `[X/G]` given by an equivariant monomorphism `j : W ⟶ X`: the unique
substack whose inverse image in `X` is the substack given by `j` (`comap_π_substack`,
`comap_π_eq_ofMono_iff`). If `j` is not equivariant, this is the largest substack whose inverse
image in `X` is contained in the substack given by `j`. -/
noncomputable def substack : Substack (actionQuotient G X) :=
  (ofMono j.left).kernMap (X := actionQuotient G X) (Y := ofScheme X.left) (π G X)

/-- The definition of `substack`. -/
theorem substack_def : substack G j =
    (ofMono j.left).kernMap (X := actionQuotient G X) (Y := ofScheme X.left) (π G X) :=
  (rfl)

end Definition

variable [ModObj G.X W] [ModObj G.X W'] (j : W ⟶ X) [IsModHom G.X j] [Mono j.left]
  (j' : W' ⟶ X) [IsModHom G.X j'] [Mono j'.left]

/-- The substack of `X` given by an equivariant monomorphism `j : W ⟶ X` is invariant under the
relation of the projection `X ⟶ [X/G]`. -/
theorem isInvariant_ofMono :
    (ofMono j.left).IsInvariant (X := actionQuotient G X) (U := ofScheme X.left) (π G X) := by
  have key {T : Scheme.{u}} {y z : (ofScheme X.left).toSchPseudofunctor.obj (.mk (op T))}
      (e : ((π G X).app _).toFunctor.obj y ≅ ((π G X).app _).toFunctor.obj z)
      (hy : (ofMono j.left).prop _ y) : (ofMono j.left).prop _ z := by
    obtain ⟨y, rfl⟩ := (ofScheme.objEquiv X.left T).symm.surjective y
    obtain ⟨z, rfl⟩ := (ofScheme.objEquiv X.left T).symm.surjective z
    obtain ⟨g, rfl⟩ := (nonempty_π_obj_iso_iff G X y z).1 ⟨e⟩
    obtain ⟨t, ht⟩ := (ofMono_prop_iff _ _).1 hy
    rw [Equiv.apply_symm_apply] at ht
    -- The point `y` of `X` is the image of the point `t` of `W`, so `g • y` is that of `g • t`.
    have hw : t ≫ W.hom = y ≫ X.hom := by rw [← ht, Category.assoc, Over.w j]
    let t' : Over.mk (y ≫ X.hom) ⟶ W := Over.homMk t hw
    have hy' : (Over.homMk y : Over.mk (y ≫ X.hom) ⟶ X) = t' ≫ j :=
      Over.OverMorphism.ext ht.symm
    refine (ofMono_prop_iff _ _).2 ⟨(g • t').left, ?_⟩
    rw [Equiv.apply_symm_apply, hy', ← IsModHom.map_smul, Over.comp_left]
  exact (isInvariant_iff (X := actionQuotient G X) (U := ofScheme X.left) _ _).2
    fun _ _ _ e ↦ ⟨key e, key e.symm⟩

/-- The inverse image in `X` of the substack `[W/G]` of `[X/G]` is `W`. -/
@[simp]
theorem comap_π_substack :
    (substack G j).comap (Y := ofScheme X.left) (π G X) = ofMono j.left :=
  (comap_kernMap_eq_iff (X := actionQuotient G X) (U := ofScheme X.left) _ _).2
    (isInvariant_ofMono G j)

/-- The substack `[W/G]` is the only substack of `[X/G]` whose inverse image in `X` is `W`. -/
theorem comap_π_eq_ofMono_iff {Z : Substack (actionQuotient G X)} :
    Z.comap (Y := ofScheme X.left) (π G X) = ofMono j.left ↔ Z = substack G j := by
  rw [← comap_π_substack G j]
  exact comap_inj (U := ofScheme X.left) _

/-- Inclusions of substacks `[W/G]` of `[X/G]` are inclusions of the subobjects `W` of `X`. -/
@[simp]
theorem substack_le_substack_iff :
    substack G j ≤ substack G j' ↔ ofMono j.left ≤ ofMono j'.left := by
  rw [← comap_π_substack G j, ← comap_π_substack G j']
  exact (comap_le_comap_iff (U := ofScheme X.left) _).symm

/-- The substack `[W/G]` of `[X/G]` is open exactly when `W ⟶ X` is an open immersion. -/
@[simp]
theorem isOpen_substack_iff :
    (substack G j).IsOpen ↔ _root_.AlgebraicGeometry.IsOpenImmersion j.left := by
  rw [← isOpen_ofMono_iff, ← comap_π_substack G j]
  exact (isOpen_comap_iff (U := ofScheme X.left) _ _).symm

/-- The substack `[W/G]` of `[X/G]` is closed exactly when `W ⟶ X` is a closed immersion. -/
@[simp]
theorem isClosed_substack_iff :
    (substack G j).IsClosed ↔ _root_.AlgebraicGeometry.IsClosedImmersion j.left := by
  rw [← isClosed_ofMono_iff, ← comap_π_substack G j]
  exact (isClosed_comap_iff (U := ofScheme X.left) _ _).symm

/-- The substack `[W/G]` of `[X/G]` is locally closed exactly when `W ⟶ X` is an immersion. -/
@[simp]
theorem isLocallyClosed_substack_iff :
    (substack G j).IsLocallyClosed ↔ IsImmersion j.left := by
  rw [← isLocallyClosed_ofMono_iff, ← comap_π_substack G j]
  exact (isLocallyClosed_comap_iff (U := ofScheme X.left) _ _).symm

/-- The projection `X ⟶ [X/G]` is surjective on points. -/
theorem pointSetMap_π_surjective : Function.Surjective (pointSetMap (π G X)) :=
  pointSetMap_surjective_of_isLocallyEssSurj Scheme.fppfTopology_le_fpqcTopology _

/-- The support of `[W/G]` is the image of that of `W`. -/
theorem image_pointSetMap_π_support :
    pointSetMap (π G X) '' (ofMono j.left).support = (substack G j).support := by
  rw [← comap_π_substack G j]
  exact (congrArg _ (support_comap (Y := ofScheme X.left) _ _)).trans
    (Set.image_preimage_eq _ (pointSetMap_π_surjective G))

/-- Two substacks `[W/G]` and `[W'/G]` of `[X/G]` have the same support exactly when `W` and `W'`
have the same image in `X`. -/
theorem support_substack_eq_iff :
    (substack G j).support = (substack G j').support ↔
      Set.range j.left = Set.range j'.left := by
  rw [← preimage_support_ofMono j.left, ← preimage_support_ofMono j'.left,
    (schemeEquivPointSet X.left).surjective.preimage_injective.eq_iff,
    ← comap_π_substack G j, ← comap_π_substack G j']
  exact (pointSetMap_π_surjective G).preimage_injective.eq_iff.symm.trans
    (Eq.congr (support_comap (Y := ofScheme X.left) _ _).symm
      (support_comap (Y := ofScheme X.left) _ _).symm)

section Smooth

variable [Smooth G.X.hom] [IsAffineHom G.X.hom]

/-- For a smooth affine group scheme `G`, the substack `[W/G]` of `[X/G]` has a smooth-local
property exactly when `W` has. -/
theorem hasSmoothLocalProperty_toStack_substack_iff {P : ObjectProperty Scheme.{u}}
    [IsSmoothLocal P] :
    HasSmoothLocalProperty P (substack G j).toStack.toSchPseudofunctor ↔ P W.left := by
  refine (hasSmoothLocalProperty_toStack_comap_iff (Y := ofScheme X.left) _
    (smoothAtlas_iff_representableProperty.1 (smoothAtlas_π G X))).symm.trans ?_
  rw [comap_π_substack]
  exact hasSmoothLocalProperty_toStack_ofMono_iff j.left

/-- For a smooth affine group scheme `G`, the substack `[W/G]` of `[X/G]` is an integral closed
substack if `W` is an integral closed subscheme of `X`. -/
theorem isIntegralClosed_substack [IsIntegral W.left]
    [_root_.AlgebraicGeometry.IsClosedImmersion j.left] : (substack G j).IsIntegralClosed := by
  refine isIntegralClosed_iff.2 ⟨(isClosed_substack_iff G j).2 inferInstance,
    (hasSmoothLocalProperty_toStack_substack_iff G j).2 inferInstance, ?_⟩
  rw [← image_pointSetMap_π_support]
  exact ((isIntegralClosed_ofMono_iff j.left).2
    ⟨inferInstance, inferInstance⟩).isIrreducible_support.image _
      (continuous_pointSetMap _).continuousOn

end Smooth

end TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient
