/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Tensor
public import TauCeti.CategoryTheory.Monoidal.Bimod.OuterTensor
import TauCeti.CategoryTheory.Monoidal.Mono

/-!
# Whiskering, associators and coherence for the relative tensor product over Q-systems

Let `C` be a dagger monoidal category with unitary splittings, and let `X` be a dagger Frobenius
`P`-`Q`-bimodule and `Y` a dagger Frobenius `Q`-`R`-bimodule with `Q` a Q-system. This file chooses
an isometry `ι : X ⊗_Q Y ⟶ X ⊗ Y` onto the range of the balanced projector and studies the relative
tensor product `X ⊗_Q Y` on this splitting (`Bimod.tensorBimodOfBalancedProjector`).

Whiskerings and associators are the restrictions along these isometries of those of the ambient
category. The left and right unitors are the restrictions of the actions `Q ⊗ Y ⟶ Y` and
`X ⊗ Q ⟶ X`. The associators and unitors are unitary. A morphism into a relative tensor product is
determined by its composite with `ι`, and a morphism out of it by its composite with `π = ι†`, so
naturality of the associator and the pentagon identity follow from the ambient category. The unitors
are natural because morphisms of bimodules commute with the actions, and the triangle identity holds
because the balanced projector identifies the two actions of `Q`.

## Main declarations

* `Bimod.relTensor`: the relative tensor product, with the isometry `Bimod.relTensorι` into the
  outer tensor product and its adjoint `Bimod.relTensorπ`. It is a dagger Frobenius bimodule.
* `Bimod.relTensorIsoOfBalancedProjector`: any other splitting of the balanced projector gives an
  isomorphic bimodule.
* `Bimod.relWhiskerRight`, `Bimod.relWhiskerLeft`: relative tensor products of a morphism with a
  bimodule, which commute with daggers.
* `Bimod.relLeftUnitor`, `Bimod.relRightUnitor`, `Bimod.relAssociator`: the unitors and the
  associator, which are unitary and natural.
* `Bimod.relTensorπ_hom_comp_relWhiskerRight_hom`, `Bimod.relTensorπ_hom_comp_relWhiskerLeft_hom`,
  `Bimod.relTensorπ_hom_comp_relLeftUnitor_hom_hom`,
  `Bimod.relTensorπ_hom_comp_relRightUnitor_hom_hom`,
  `Bimod.relTensorπ_hom_comp_relAssociator_hom_hom`: these maps after the projection from the outer
  tensor product.
* `Bimod.relAssociator_pentagon`, `Bimod.relAssociator_triangle`: the coherence identities.
* `Bimod.relTensorIso`: the comparison `X ⊗_Q Y ≅ X.tensorBimod Y` with Mathlib's tensor product of
  bimodules. It is natural (`Bimod.whiskerRight_comp_relTensorIso_inv`,
  `Bimod.whiskerLeft_comp_relTensorIso_inv`) and carries the associator to Mathlib's
  (`Bimod.whiskerRight_relTensorIso_inv_comp_relAssociator_hom`).

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for the relative tensor product of bimodules
  between Q-systems and its associators.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace Bimod

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R S T : Mon C}

variable [DaggerMonoidalCategory C] [HasUnitarySplittings C]

/-! ### The relative tensor product -/

section RelTensor

variable [IsQSystem Q.X] (M : Bimod P Q) (N : Bimod Q R) [DaggerFrobeniusBimod M]
  [DaggerFrobeniusBimod N]

/-- The relative tensor product `X ⊗_Q Y` of dagger Frobenius bimodules over a Q-system `Q`, on a
chosen isometry onto the range of the balanced projector. -/
noncomputable def relTensor : Bimod P R :=
  tensorBimodOfBalancedProjector M N _ _
    (exists_isometry_dagger_comp_eq_balancedProjector M N).choose_spec.choose_spec.1
    (exists_isometry_dagger_comp_eq_balancedProjector M N).choose_spec.choose_spec.2

/-- The chosen isometry `ι : X ⊗_Q Y ⟶ X ⊗ Y`, as a morphism of bimodules. -/
noncomputable def relTensorι : relTensor M N ⟶ M.outerTensor N :=
  fromTensorBimodOfBalancedProjector _ _ _ _ _ _

/-- The projection `ι† : X ⊗ Y ⟶ X ⊗_Q Y`, as a morphism of bimodules. -/
noncomputable def relTensorπ : M.outerTensor N ⟶ relTensor M N :=
  toTensorBimodOfBalancedProjector _ _ _ _ _ _

/-- The relative tensor product of dagger Frobenius bimodules is a dagger Frobenius bimodule. -/
instance : DaggerFrobeniusBimod (relTensor M N) :=
  daggerFrobeniusBimod_tensorBimodOfBalancedProjector _ _ _ _ _

/-- The dagger of the isometry `ι` is the projection onto the relative tensor product. -/
@[simp]
theorem dagger_relTensorι_hom : dagger (relTensorι M N).hom = (relTensorπ M N).hom :=
  (congrArg dagger (fromTensorBimodOfBalancedProjector_hom _ _ _ _ _ _)).trans
    (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm

/-- The dagger of the projection onto the relative tensor product is the isometry `ι`. -/
@[simp]
theorem dagger_relTensorπ_hom : dagger (relTensorπ M N).hom = (relTensorι M N).hom := by
  rw [← dagger_relTensorι_hom, dagger_dagger]

/-- The morphism `ι` is an isometry. -/
@[reassoc (attr := simp)]
theorem relTensorι_hom_comp_relTensorπ_hom :
    (relTensorι M N).hom ≫ (relTensorπ M N).hom = 𝟙 (relTensor M N).X :=
  congrArg Hom.hom
    (fromTensorBimodOfBalancedProjector_comp_toTensorBimodOfBalancedProjector _ _ _ _ _ _)

/-- The range projection of `ι` is the balanced projector. -/
@[reassoc (attr := simp)]
theorem relTensorπ_hom_comp_relTensorι_hom :
    (relTensorπ M N).hom ≫ (relTensorι M N).hom = balancedProjector M N :=
  (congrArg Hom.hom
    (toTensorBimodOfBalancedProjector_comp_fromTensorBimodOfBalancedProjector _ _ _ _ _ _)).trans
      (balancedProjectorHom_hom M N)

/-- The isometry `ι` is fixed by the balanced projector. -/
@[reassoc (attr := simp)]
theorem relTensorι_hom_comp_balancedProjector :
    (relTensorι M N).hom ≫ balancedProjector M N = (relTensorι M N).hom := by
  rw [← relTensorπ_hom_comp_relTensorι_hom, relTensorι_hom_comp_relTensorπ_hom_assoc]

/-- The projection onto the relative tensor product absorbs the balanced projector. -/
@[reassoc (attr := simp)]
theorem balancedProjector_comp_relTensorπ_hom :
    balancedProjector M N ≫ (relTensorπ M N).hom = (relTensorπ M N).hom := by
  rw [← relTensorπ_hom_comp_relTensorι_hom, Category.assoc, relTensorι_hom_comp_relTensorπ_hom,
    Category.comp_id]

/-- The isometry `ι` is a split monomorphism. -/
instance : IsSplitMono (relTensorι M N).hom :=
  .mk' ⟨(relTensorπ M N).hom, relTensorι_hom_comp_relTensorπ_hom M N⟩

/-- The projection onto the relative tensor product is a split epimorphism. -/
instance : IsSplitEpi (relTensorπ M N).hom :=
  .mk' ⟨(relTensorι M N).hom, relTensorι_hom_comp_relTensorπ_hom M N⟩

variable {M N}

/-- Morphisms of bimodules into a relative tensor product are determined by their composites
with `ι`. -/
theorem relTensor_hom_ext {K : Bimod P R} {f g : K ⟶ relTensor M N}
    (h : f.hom ≫ (relTensorι M N).hom = g.hom ≫ (relTensorι M N).hom) : f = g :=
  hom_ext _ _ ((cancel_mono _).1 h)

/-- Morphisms of bimodules out of a relative tensor product are determined by their composites
with `ι†`. -/
theorem relTensor_hom_ext' {K : Bimod P R} {f g : relTensor M N ⟶ K}
    (h : (relTensorπ M N).hom ≫ f.hom = (relTensorπ M N).hom ≫ g.hom) : f = g :=
  hom_ext _ _ ((cancel_epi _).1 h)

section Splitting

variable {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
  (hrs : r ≫ s = balancedProjector M N)

/-- The relative tensor product does not depend on the splitting: `Bimod.relTensor M N` is
isomorphic to the bimodule on any splitting `r ≫ s = p`, `s ≫ r = 1` of the balanced projector. -/
noncomputable def relTensorIsoOfBalancedProjector :
    relTensor M N ≅ tensorBimodOfBalancedProjector M N r s hsr hrs :=
  tensorBimodOfBalancedProjectorIso _ _ _ _ _ _ _ _ _ _

/-- The comparison with another splitting of the balanced projector is `ι` followed by the
retraction of that splitting. -/
@[simp]
theorem relTensorIsoOfBalancedProjector_hom_hom :
    (relTensorIsoOfBalancedProjector r s hsr hrs).hom.hom = (relTensorι M N).hom ≫ r :=
  (tensorBimodOfBalancedProjectorIso_hom_hom _ _ _ _ _ _ _ _ _ _).trans
    (congrArg (· ≫ r) (fromTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm)

/-- The inverse of the comparison with another splitting of the balanced projector is the section
of that splitting followed by `ι†`. -/
@[simp]
theorem relTensorIsoOfBalancedProjector_inv_hom :
    (relTensorIsoOfBalancedProjector r s hsr hrs).inv.hom = s ≫ (relTensorπ M N).hom :=
  (tensorBimodOfBalancedProjectorIso_inv_hom _ _ _ _ _ _ _ _ _ _).trans
    (congrArg (s ≫ ·) (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm)

end Splitting

end RelTensor

/-! ### Whiskering -/

section Whisker

variable [IsQSystem Q.X] {M M' : Bimod P Q} {N N' : Bimod Q R} [DaggerFrobeniusBimod M]
  [DaggerFrobeniusBimod M'] [DaggerFrobeniusBimod N] [DaggerFrobeniusBimod N']

variable (N) in
/-- The morphism `f ⊗_Q Y` between relative tensor products, for a morphism `f` of bimodules. -/
noncomputable def relWhiskerRight (f : M ⟶ M') : relTensor M N ⟶ relTensor M' N :=
  relTensorι M N ≫ outerWhiskerRight f N ≫ relTensorπ M' N

variable (M) in
/-- The morphism `X ⊗_Q g` between relative tensor products, for a morphism `g` of bimodules. -/
noncomputable def relWhiskerLeft (g : N ⟶ N') : relTensor M N ⟶ relTensor M N' :=
  relTensorι M N ≫ outerWhiskerLeft M g ≫ relTensorπ M N'

/-- The underlying morphism of `f ⊗_Q Y` is the compression of `f ⊗ Y`. -/
theorem relWhiskerRight_hom (f : M ⟶ M') : (relWhiskerRight N f).hom =
    (relTensorι M N).hom ≫ f.hom ▷ N.X ≫ (relTensorπ M' N).hom := by
  simp [relWhiskerRight]

/-- The underlying morphism of `X ⊗_Q g` is the compression of `X ⊗ g`. -/
theorem relWhiskerLeft_hom (g : N ⟶ N') : (relWhiskerLeft M g).hom =
    (relTensorι M N).hom ≫ M.X ◁ g.hom ≫ (relTensorπ M N').hom := by
  simp [relWhiskerLeft]

/-- The morphism `f ⊗_Q Y` is the restriction of `f ⊗ Y`. -/
@[reassoc (attr := simp)]
theorem relWhiskerRight_hom_comp_relTensorι_hom (f : M ⟶ M') :
    (relWhiskerRight N f).hom ≫ (relTensorι M' N).hom =
      (relTensorι M N).hom ≫ f.hom ▷ N.X := by
  simp [relWhiskerRight_hom, whiskerRight_hom_comp_balancedProjector]

/-- The morphism `X ⊗_Q g` is the restriction of `X ⊗ g`. -/
@[reassoc (attr := simp)]
theorem relWhiskerLeft_hom_comp_relTensorι_hom (g : N ⟶ N') :
    (relWhiskerLeft M g).hom ≫ (relTensorι M N').hom =
      (relTensorι M N).hom ≫ M.X ◁ g.hom := by
  simp [relWhiskerLeft_hom, whiskerLeft_hom_comp_balancedProjector]

/-- The projection onto the relative tensor product intertwines `f ⊗ Y` and `f ⊗_Q Y`. -/
@[reassoc (attr := simp)]
theorem relTensorπ_hom_comp_relWhiskerRight_hom (f : M ⟶ M') :
    (relTensorπ M N).hom ≫ (relWhiskerRight N f).hom = f.hom ▷ N.X ≫ (relTensorπ M' N).hom := by
  rw [relWhiskerRight_hom, relTensorπ_hom_comp_relTensorι_hom_assoc,
    ← whiskerRight_hom_comp_balancedProjector_assoc, balancedProjector_comp_relTensorπ_hom]

/-- The projection onto the relative tensor product intertwines `X ⊗ g` and `X ⊗_Q g`. -/
@[reassoc (attr := simp)]
theorem relTensorπ_hom_comp_relWhiskerLeft_hom (g : N ⟶ N') :
    (relTensorπ M N).hom ≫ (relWhiskerLeft M g).hom = M.X ◁ g.hom ≫ (relTensorπ M N').hom := by
  rw [relWhiskerLeft_hom, relTensorπ_hom_comp_relTensorι_hom_assoc,
    ← whiskerLeft_hom_comp_balancedProjector_assoc, balancedProjector_comp_relTensorπ_hom]

/-- The dagger of `f ⊗_Q Y` is `f† ⊗_Q Y`. -/
theorem dagger_relWhiskerRight_hom {f : M ⟶ M'} {f' : M' ⟶ M} (h : dagger f.hom = f'.hom) :
    dagger (relWhiskerRight N f).hom = (relWhiskerRight N f').hom := by
  simp [relWhiskerRight_hom, h]

/-- The dagger of `X ⊗_Q g` is `X ⊗_Q g†`. -/
theorem dagger_relWhiskerLeft_hom {g : N ⟶ N'} {g' : N' ⟶ N} (h : dagger g.hom = g'.hom) :
    dagger (relWhiskerLeft M g).hom = (relWhiskerLeft M g').hom := by
  simp [relWhiskerLeft_hom, h]

variable (M N) in
/-- Whiskering an identity on the right gives an identity. -/
@[simp]
theorem relWhiskerRight_id : relWhiskerRight N (𝟙 M) = 𝟙 (relTensor M N) :=
  relTensor_hom_ext (by simp)

variable (M N) in
/-- Whiskering an identity on the left gives an identity. -/
@[simp]
theorem relWhiskerLeft_id : relWhiskerLeft M (𝟙 N) = 𝟙 (relTensor M N) :=
  relTensor_hom_ext (by simp)

/-- Whiskering on the right preserves composition. -/
@[reassoc]
theorem relWhiskerRight_comp {M'' : Bimod P Q} [DaggerFrobeniusBimod M''] (f : M ⟶ M')
    (f' : M' ⟶ M'') :
    relWhiskerRight N (f ≫ f') = relWhiskerRight N f ≫ relWhiskerRight N f' :=
  relTensor_hom_ext (by simp)

/-- Whiskering on the left preserves composition. -/
@[reassoc]
theorem relWhiskerLeft_comp {N'' : Bimod Q R} [DaggerFrobeniusBimod N''] (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    relWhiskerLeft M (g ≫ g') = relWhiskerLeft M g ≫ relWhiskerLeft M g' :=
  relTensor_hom_ext (by simp)

/-- Whiskerings on the two sides commute. -/
@[reassoc]
theorem relWhisker_exchange (f : M ⟶ M') (g : N ⟶ N') :
    relWhiskerLeft M g ≫ relWhiskerRight N' f = relWhiskerRight N f ≫ relWhiskerLeft M' g :=
  relTensor_hom_ext (by simp [whisker_exchange])

end Whisker

/-! ### Unitors -/

section Unitors

-- The underlying object of `regular Q` is `Q.X` only by unfolding `regular`. Without this attribute
-- `simp` cannot use the lemmas about `ι` in composites with the actions, which start at `Q ⊗ X` or
-- `X ⊗ Q`.
attribute [local implicit_reducible] regular

section Left

variable [IsQSystem P.X] (M : Bimod P R) [DaggerFrobeniusBimod M]

/-- The left unitor `P ⊗_P X ≅ X`, the restriction of the left action. -/
noncomputable def relLeftUnitor : relTensor (regular P) M ≅ M :=
  leftUnitorOfBalancedProjector M _ _ _ _

/-- The left unitor is the restriction of the left action. -/
theorem relLeftUnitor_hom_hom :
    (relLeftUnitor M).hom.hom = (relTensorι (regular P) M).hom ≫ M.actLeft :=
  (leftUnitorOfBalancedProjector_hom_hom _ _ _ _ _).trans
    (congrArg (· ≫ M.actLeft) (fromTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm)

/-- The projection onto the relative tensor product followed by the left unitor is the left
action. -/
@[reassoc (attr := simp)]
theorem relTensorπ_hom_comp_relLeftUnitor_hom_hom :
    (relTensorπ (regular P) M).hom ≫ (relLeftUnitor M).hom.hom = M.actLeft :=
  (congrArg Hom.hom (toTensorBimodOfBalancedProjector_comp_leftUnitorOfBalancedProjector_hom
    M _ _ _ _)).trans (actLeftHom_hom M)

/-- The inverse of the left unitor is the unit of the monoid object, followed by the projection
onto the relative tensor product. -/
theorem relLeftUnitor_inv_hom :
    (relLeftUnitor M).inv.hom = (λ_ M.X).inv ≫ η[P.X] ▷ M.X ≫ (relTensorπ (regular P) M).hom :=
  (leftUnitorOfBalancedProjector_inv_hom _ _ _ _ _).trans <|
    congrArg (fun f ↦ (λ_ M.X).inv ≫ η[P.X] ▷ M.X ≫ f)
      (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm

/-- The dagger of the left unitor is its inverse. -/
@[simp]
theorem dagger_relLeftUnitor_hom_hom :
    dagger (relLeftUnitor M).hom.hom = (relLeftUnitor M).inv.hom := by
  refine Eq.trans ?_ (leftUnitorOfBalancedProjector_inv_hom_eq_dagger _ _ _ _ _).symm
  rw [relLeftUnitor_hom_hom, dagger_comp, dagger_relTensorι_hom]
  exact congrArg (dagger M.actLeft ≫ ·) (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _)

/-- The dagger of the inverse of the left unitor is the left unitor. -/
@[simp]
theorem dagger_relLeftUnitor_inv_hom :
    dagger (relLeftUnitor M).inv.hom = (relLeftUnitor M).hom.hom := by
  rw [← dagger_relLeftUnitor_hom_hom, dagger_dagger]

/-- The left unitor is unitary. -/
theorem isUnitary_relLeftUnitor_hom_hom : IsUnitary (relLeftUnitor M).hom.hom := by
  rw [isUnitary_iff, dagger_relLeftUnitor_hom_hom]
  exact ⟨congrArg Hom.hom (relLeftUnitor M).hom_inv_id,
    congrArg Hom.hom (relLeftUnitor M).inv_hom_id⟩

variable {M} in
/-- The left unitor is natural. -/
@[reassoc]
theorem relWhiskerLeft_comp_relLeftUnitor_hom {M' : Bimod P R} [DaggerFrobeniusBimod M']
    (f : M ⟶ M') :
    relWhiskerLeft (regular P) f ≫ (relLeftUnitor M').hom = (relLeftUnitor M).hom ≫ f := by
  ext
  simp only [comp_hom', relLeftUnitor_hom_hom, relWhiskerLeft_hom_comp_relTensorι_hom_assoc,
    Category.assoc, Hom.left_act_hom]
  dsimp only [regular]

end Left

section Right

variable [IsQSystem Q.X] (M : Bimod P Q) [DaggerFrobeniusBimod M]

/-- The right unitor `X ⊗_Q Q ≅ X`, the restriction of the right action. -/
noncomputable def relRightUnitor : relTensor M (regular Q) ≅ M :=
  rightUnitorOfBalancedProjector M _ _ _ _

/-- The right unitor is the restriction of the right action. -/
theorem relRightUnitor_hom_hom :
    (relRightUnitor M).hom.hom = (relTensorι M (regular Q)).hom ≫ M.actRight :=
  (rightUnitorOfBalancedProjector_hom_hom _ _ _ _ _).trans
    (congrArg (· ≫ M.actRight) (fromTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm)

/-- The projection onto the relative tensor product followed by the right unitor is the right
action. -/
@[reassoc (attr := simp)]
theorem relTensorπ_hom_comp_relRightUnitor_hom_hom :
    (relTensorπ M (regular Q)).hom ≫ (relRightUnitor M).hom.hom = M.actRight :=
  (congrArg Hom.hom (toTensorBimodOfBalancedProjector_comp_rightUnitorOfBalancedProjector_hom
    M _ _ _ _)).trans (actRightHom_hom M)

/-- The inverse of the right unitor is the unit of the monoid object, followed by the projection
onto the relative tensor product. -/
theorem relRightUnitor_inv_hom :
    (relRightUnitor M).inv.hom = (ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ (relTensorπ M (regular Q)).hom :=
  (rightUnitorOfBalancedProjector_inv_hom _ _ _ _ _).trans <|
    congrArg (fun f ↦ (ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ f)
      (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm

/-- The dagger of the right unitor is its inverse. -/
@[simp]
theorem dagger_relRightUnitor_hom_hom :
    dagger (relRightUnitor M).hom.hom = (relRightUnitor M).inv.hom := by
  refine Eq.trans ?_ (rightUnitorOfBalancedProjector_inv_hom_eq_dagger _ _ _ _ _).symm
  rw [relRightUnitor_hom_hom, dagger_comp, dagger_relTensorι_hom]
  exact congrArg (dagger M.actRight ≫ ·) (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _)

/-- The dagger of the inverse of the right unitor is the right unitor. -/
@[simp]
theorem dagger_relRightUnitor_inv_hom :
    dagger (relRightUnitor M).inv.hom = (relRightUnitor M).hom.hom := by
  rw [← dagger_relRightUnitor_hom_hom, dagger_dagger]

/-- The right unitor is unitary. -/
theorem isUnitary_relRightUnitor_hom_hom : IsUnitary (relRightUnitor M).hom.hom := by
  rw [isUnitary_iff, dagger_relRightUnitor_hom_hom]
  exact ⟨congrArg Hom.hom (relRightUnitor M).hom_inv_id,
    congrArg Hom.hom (relRightUnitor M).inv_hom_id⟩

variable {M} in
/-- The right unitor is natural. -/
@[reassoc]
theorem relWhiskerRight_comp_relRightUnitor_hom {M' : Bimod P Q} [DaggerFrobeniusBimod M']
    (f : M ⟶ M') :
    relWhiskerRight (regular Q) f ≫ (relRightUnitor M').hom = (relRightUnitor M).hom ≫ f := by
  ext
  simp only [comp_hom', relRightUnitor_hom_hom, relWhiskerRight_hom_comp_relTensorι_hom_assoc,
    Category.assoc, Hom.right_act_hom]
  dsimp only [regular]

end Right

end Unitors

/-! ### Associators -/

section Associator

variable [IsQSystem Q.X] [IsQSystem R.X] (M : Bimod P Q) (N : Bimod Q R) (K : Bimod R S)
  [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N] [DaggerFrobeniusBimod K]

/-- The compression of the ambient associator to `(X ⊗_Q Y) ⊗_R Z ⟶ X ⊗_Q (Y ⊗_R Z)`. -/
private noncomputable def relAssociatorHom :
    relTensor (relTensor M N) K ⟶ relTensor M (relTensor N K) :=
  relTensorι _ K ≫ outerWhiskerRight (relTensorι M N) K ≫ (outerAssociator M N K).hom ≫
    outerWhiskerLeft M (relTensorπ N K) ≫ relTensorπ M _

/-- The compression of the inverse of the ambient associator to
`X ⊗_Q (Y ⊗_R Z) ⟶ (X ⊗_Q Y) ⊗_R Z`. -/
private noncomputable def relAssociatorInv :
    relTensor M (relTensor N K) ⟶ relTensor (relTensor M N) K :=
  relTensorι M _ ≫ outerWhiskerLeft M (relTensorι N K) ≫ (outerAssociator M N K).inv ≫
    outerWhiskerRight (relTensorπ M N) K ≫ relTensorπ _ K

omit [IsQSystem Q.X] [DaggerFrobeniusBimod M] in
/-- The projector on `X ⊗ (Y ⊗_R Z)` is the restriction of the one on `X ⊗ Y`. -/
private theorem whiskerLeft_relTensorι_comp :
    M.X ◁ (relTensorι N K).hom ≫ (α_ M.X N.X K.X).inv ≫ balancedProjector M N ▷ K.X ≫
        (α_ M.X N.X K.X).hom =
      balancedProjector M (relTensor N K) ≫ M.X ◁ (relTensorι N K).hom := by
  rw [← balancedProjector_outerTensor_right]
  exact whiskerLeft_hom_comp_balancedProjector M _ (relTensorι N K)

omit [IsQSystem R.X] [DaggerFrobeniusBimod K] in
/-- The projector on `(X ⊗_Q Y) ⊗ Z` is the restriction of the one on `Y ⊗ Z`. -/
private theorem relTensorι_whiskerRight_comp :
    (relTensorι M N).hom ▷ K.X ≫ (α_ M.X N.X K.X).hom ≫ M.X ◁ balancedProjector N K ≫
        (α_ M.X N.X K.X).inv =
      balancedProjector (relTensor M N) K ≫ (relTensorι M N).hom ▷ K.X := by
  rw [← balancedProjector_outerTensor_left]
  exact whiskerRight_hom_comp_balancedProjector _ K (relTensorι M N)

private theorem relAssociatorHom_comp :
    (relAssociatorHom M N K).hom ≫ (relTensorι M (relTensor N K)).hom ≫
        M.X ◁ (relTensorι N K).hom =
      (relTensorι (relTensor M N) K).hom ≫ (relTensorι M N).hom ▷ K.X ≫
        (α_ M.X N.X K.X).hom := by
  have h₁ := whiskerLeft_relTensorι_comp M N K
  have h₂ := relTensorι_whiskerRight_comp M N K
  calc _ = (relTensorι _ K).hom ≫ (relTensorι M N).hom ▷ K.X ≫ (α_ _ _ _).hom ≫
        M.X ◁ (relTensorπ N K).hom ≫ balancedProjector M _ ≫ M.X ◁ (relTensorι N K).hom := by
        simp [relAssociatorHom]
    _ = (relTensorι _ K).hom ≫ ((relTensorι M N).hom ▷ K.X ≫ (α_ _ _ _).hom ≫
        M.X ◁ balancedProjector N K ≫ (α_ _ _ _).inv) ≫ balancedProjector M N ▷ K.X ≫
          (α_ _ _ _).hom := by
        rw [← h₁, ← MonoidalCategory.whiskerLeft_comp_assoc, relTensorπ_hom_comp_relTensorι_hom]
        simp only [Category.assoc]
    _ = _ := by
        rw [h₂, Category.assoc, relTensorι_hom_comp_balancedProjector_assoc,
          ← comp_whiskerRight_assoc, relTensorι_hom_comp_balancedProjector]

private theorem relAssociatorInv_comp :
    (relAssociatorInv M N K).hom ≫ (relTensorι (relTensor M N) K).hom ≫
        (relTensorι M N).hom ▷ K.X =
      (relTensorι M (relTensor N K)).hom ≫ M.X ◁ (relTensorι N K).hom ≫
        (α_ M.X N.X K.X).inv := by
  have h₁ := whiskerLeft_relTensorι_comp M N K
  have h₂ := relTensorι_whiskerRight_comp M N K
  calc _ = (relTensorι M _).hom ≫ M.X ◁ (relTensorι N K).hom ≫ (α_ _ _ _).inv ≫
        (relTensorπ M N).hom ▷ K.X ≫ balancedProjector _ K ≫ (relTensorι M N).hom ▷ K.X := by
        simp [relAssociatorInv]
    _ = (relTensorι M _).hom ≫ (M.X ◁ (relTensorι N K).hom ≫ (α_ _ _ _).inv ≫
        balancedProjector M N ▷ K.X ≫ (α_ _ _ _).hom) ≫ M.X ◁ balancedProjector N K ≫
          (α_ _ _ _).inv := by
        rw [← h₂, ← comp_whiskerRight_assoc, relTensorπ_hom_comp_relTensorι_hom]
        simp only [Category.assoc]
    _ = _ := by
        rw [h₁, Category.assoc, relTensorι_hom_comp_balancedProjector_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, relTensorι_hom_comp_balancedProjector]

/-- The associator `(X ⊗_Q Y) ⊗_R Z ≅ X ⊗_Q (Y ⊗_R Z)` of the relative tensor product, the
restriction of the associator of the ambient category. -/
noncomputable def relAssociator :
    relTensor (relTensor M N) K ≅ relTensor M (relTensor N K) where
  hom := relAssociatorHom M N K
  inv := relAssociatorInv M N K
  hom_inv_id := by
    refine hom_ext _ _ ((cancel_mono ((relTensorι (relTensor M N) K).hom ≫
      (relTensorι M N).hom ▷ K.X)).1 ?_)
    rw [comp_hom', Category.assoc, relAssociatorInv_comp, reassoc_of% relAssociatorHom_comp,
      Iso.hom_inv_id, Category.comp_id, id_hom', Category.id_comp]
  inv_hom_id := by
    refine hom_ext _ _ ((cancel_mono ((relTensorι M (relTensor N K)).hom ≫
      M.X ◁ (relTensorι N K).hom)).1 ?_)
    rw [comp_hom', Category.assoc, relAssociatorHom_comp, reassoc_of% relAssociatorInv_comp,
      Iso.inv_hom_id, Category.comp_id, id_hom', Category.id_comp]

/-- The associator of the relative tensor product is the restriction of the ambient associator. -/
@[reassoc]
theorem relAssociator_hom_hom_comp_relTensorι_hom :
    (relAssociator M N K).hom.hom ≫ (relTensorι M (relTensor N K)).hom ≫
        M.X ◁ (relTensorι N K).hom =
      (relTensorι (relTensor M N) K).hom ≫ (relTensorι M N).hom ▷ K.X ≫ (α_ M.X N.X K.X).hom :=
  relAssociatorHom_comp M N K

/-- The inverse associator of the relative tensor product is the restriction of the inverse of the
ambient associator. -/
@[reassoc]
theorem relAssociator_inv_hom_comp_relTensorι_hom :
    (relAssociator M N K).inv.hom ≫ (relTensorι (relTensor M N) K).hom ≫
        (relTensorι M N).hom ▷ K.X =
      (relTensorι M (relTensor N K)).hom ≫ M.X ◁ (relTensorι N K).hom ≫ (α_ M.X N.X K.X).inv :=
  relAssociatorInv_comp M N K

/-- The dagger of the associator of the relative tensor product is its inverse. -/
@[simp]
theorem dagger_relAssociator_hom_hom :
    dagger (relAssociator M N K).hom.hom = (relAssociator M N K).inv.hom := by
  -- Unfold `relAssociator`: its two morphisms are compressions, and the dagger exchanges them.
  change dagger (relAssociatorHom M N K).hom = (relAssociatorInv M N K).hom
  simp [relAssociatorHom, relAssociatorInv]

/-- The dagger of the inverse associator of the relative tensor product is the associator. -/
@[simp]
theorem dagger_relAssociator_inv_hom :
    dagger (relAssociator M N K).inv.hom = (relAssociator M N K).hom.hom := by
  rw [← dagger_relAssociator_hom_hom, dagger_dagger]

/-- The associator of the relative tensor product is unitary. -/
theorem isUnitary_relAssociator_hom_hom : IsUnitary (relAssociator M N K).hom.hom := by
  rw [isUnitary_iff, dagger_relAssociator_hom_hom]
  exact ⟨congrArg Hom.hom (relAssociator M N K).hom_inv_id,
    congrArg Hom.hom (relAssociator M N K).inv_hom_id⟩

/-- The associator of the relative tensor product is compatible with the projections from the outer
tensor products. -/
@[reassoc]
theorem relTensorπ_hom_comp_relAssociator_hom_hom :
    (relTensorπ M N).hom ▷ K.X ≫ (relTensorπ (relTensor M N) K).hom ≫
        (relAssociator M N K).hom.hom =
      (α_ M.X N.X K.X).hom ≫ M.X ◁ (relTensorπ N K).hom ≫ (relTensorπ M (relTensor N K)).hom := by
  -- This is the dagger of the equation between the inverse associators and the isometries.
  simpa using congrArg dagger (relAssociator_inv_hom_comp_relTensorι_hom M N K)

/-- The inverse associator of the relative tensor product is compatible with the projections from
the outer tensor products. -/
@[reassoc]
theorem relTensorπ_hom_comp_relAssociator_inv_hom :
    M.X ◁ (relTensorπ N K).hom ≫ (relTensorπ M (relTensor N K)).hom ≫
        (relAssociator M N K).inv.hom =
      (α_ M.X N.X K.X).inv ≫ (relTensorπ M N).hom ▷ K.X ≫ (relTensorπ (relTensor M N) K).hom := by
  -- This is the dagger of the equation between the associators and the isometries.
  simpa using congrArg dagger (relAssociator_hom_hom_comp_relTensorι_hom M N K)

variable {M N K}

/-- Morphisms of bimodules into `X ⊗_Q (Y ⊗_R Z)` are determined by their composites with the
isometry into `X ⊗ (Y ⊗ Z)`. -/
theorem relTensor_relTensor_hom_ext {L : Bimod P S} {f g : L ⟶ relTensor M (relTensor N K)}
    (h : f.hom ≫ (relTensorι M (relTensor N K)).hom ≫ M.X ◁ (relTensorι N K).hom =
      g.hom ≫ (relTensorι M (relTensor N K)).hom ≫ M.X ◁ (relTensorι N K).hom) : f = g :=
  hom_ext _ _ ((cancel_mono _).1 h)

/-- The associator is natural in the first bimodule. -/
@[reassoc]
theorem relWhiskerRight_relWhiskerRight_comp_relAssociator_hom {M' : Bimod P Q}
    [DaggerFrobeniusBimod M'] (f : M ⟶ M') :
    relWhiskerRight K (relWhiskerRight N f) ≫ (relAssociator M' N K).hom =
      (relAssociator M N K).hom ≫ relWhiskerRight (relTensor N K) f := by
  refine relTensor_relTensor_hom_ext ?_
  simp only [comp_hom', Category.assoc]
  rw [relAssociator_hom_hom_comp_relTensorι_hom, relWhiskerRight_hom_comp_relTensorι_hom_assoc,
    relWhiskerRight_hom_comp_relTensorι_hom_assoc, ← whisker_exchange,
    relAssociator_hom_hom_comp_relTensorι_hom_assoc, ← comp_whiskerRight_assoc,
    relWhiskerRight_hom_comp_relTensorι_hom]
  simp

/-- The associator is natural in the second bimodule. -/
@[reassoc]
theorem relWhiskerRight_relWhiskerLeft_comp_relAssociator_hom {N' : Bimod Q R}
    [DaggerFrobeniusBimod N'] (g : N ⟶ N') :
    relWhiskerRight K (relWhiskerLeft M g) ≫ (relAssociator M N' K).hom =
      (relAssociator M N K).hom ≫ relWhiskerLeft M (relWhiskerRight K g) := by
  refine relTensor_relTensor_hom_ext ?_
  simp only [comp_hom', Category.assoc]
  rw [relAssociator_hom_hom_comp_relTensorι_hom, relWhiskerRight_hom_comp_relTensorι_hom_assoc,
    relWhiskerLeft_hom_comp_relTensorι_hom_assoc, ← MonoidalCategory.whiskerLeft_comp,
    relWhiskerRight_hom_comp_relTensorι_hom, MonoidalCategory.whiskerLeft_comp,
    relAssociator_hom_hom_comp_relTensorι_hom_assoc, ← comp_whiskerRight_assoc,
    relWhiskerLeft_hom_comp_relTensorι_hom]
  simp

/-- The associator is natural in the third bimodule. -/
@[reassoc]
theorem relWhiskerLeft_comp_relAssociator_hom {K' : Bimod R S} [DaggerFrobeniusBimod K']
    (h : K ⟶ K') :
    relWhiskerLeft (relTensor M N) h ≫ (relAssociator M N K').hom =
      (relAssociator M N K).hom ≫ relWhiskerLeft M (relWhiskerLeft N h) := by
  refine relTensor_relTensor_hom_ext ?_
  simp only [comp_hom', Category.assoc]
  rw [relAssociator_hom_hom_comp_relTensorι_hom, relWhiskerLeft_hom_comp_relTensorι_hom_assoc,
    relWhiskerLeft_hom_comp_relTensorι_hom_assoc, ← MonoidalCategory.whiskerLeft_comp,
    relWhiskerLeft_hom_comp_relTensorι_hom, MonoidalCategory.whiskerLeft_comp,
    relAssociator_hom_hom_comp_relTensorι_hom_assoc, whisker_exchange_assoc]
  simp

/-- The pentagon identity for the associators of the relative tensor product. -/
theorem relAssociator_pentagon [IsQSystem S.X] (M : Bimod P Q) (N : Bimod Q R) (K : Bimod R S)
    (L : Bimod S T) [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N] [DaggerFrobeniusBimod K]
    [DaggerFrobeniusBimod L] :
    relWhiskerRight L (relAssociator M N K).hom ≫ (relAssociator M (relTensor N K) L).hom ≫
        relWhiskerLeft M (relAssociator N K L).hom =
      (relAssociator (relTensor M N) K L).hom ≫ (relAssociator M N (relTensor K L)).hom := by
  -- Both sides are restrictions of maps out of `((X ⊗ Y) ⊗ Z) ⊗ W`, along the isometry `t`.
  set t := (relTensorι (relTensor (relTensor M N) K) L).hom ≫
    ((relTensorι (relTensor M N) K).hom ≫ (relTensorι M N).hom ▷ K.X) ▷ L.X
  -- The left side is the restriction of the composite of three ambient associators.
  have h₁ : (relWhiskerRight L (relAssociator M N K).hom ≫
      (relAssociator M (relTensor N K) L).hom ≫ relWhiskerLeft M (relAssociator N K L).hom).hom ≫
        (relTensorι M _).hom ≫ M.X ◁ ((relTensorι N _).hom ≫ N.X ◁ (relTensorι K L).hom) =
      t ≫ (α_ M.X N.X K.X).hom ▷ L.X ≫ (α_ M.X (N.X ⊗ K.X) L.X).hom ≫
        M.X ◁ (α_ N.X K.X L.X).hom := by
    simp only [comp_hom', Category.assoc]
    rw [relWhiskerLeft_hom_comp_relTensorι_hom_assoc, ← MonoidalCategory.whiskerLeft_comp,
      relAssociator_hom_hom_comp_relTensorι_hom, MonoidalCategory.whiskerLeft_comp,
      relAssociator_hom_hom_comp_relTensorι_hom_assoc,
      relWhiskerRight_hom_comp_relTensorι_hom_assoc, MonoidalCategory.whiskerLeft_comp,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, relAssociator_hom_hom_comp_relTensorι_hom]
    simp [t]
  -- The right side is the restriction of the composite of two ambient associators.
  have h₂ : ((relAssociator (relTensor M N) K L).hom ≫
      (relAssociator M N (relTensor K L)).hom).hom ≫
        (relTensorι M _).hom ≫ M.X ◁ ((relTensorι N _).hom ≫ N.X ◁ (relTensorι K L).hom) =
      t ≫ (α_ (M.X ⊗ N.X) K.X L.X).hom ≫ (α_ M.X N.X (K.X ⊗ L.X)).hom := by
    have hx : (relTensorι M N).hom ▷ (relTensor K L).X ≫ (M.X ⊗ N.X) ◁ (relTensorι K L).hom =
        (relTensor M N).X ◁ (relTensorι K L).hom ≫ (relTensorι M N).hom ▷ (K.X ⊗ L.X) :=
      (whisker_exchange _ _).symm
    simp only [comp_hom', Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [relAssociator_hom_hom_comp_relTensorι_hom_assoc, ← associator_naturality_right,
      reassoc_of% hx, relAssociator_hom_hom_comp_relTensorι_hom_assoc]
    simp [t]
  refine hom_ext _ _ ((cancel_mono ((relTensorι M _).hom ≫ M.X ◁ ((relTensorι N _).hom ≫
    N.X ◁ (relTensorι K L).hom))).1 ?_)
  rw [h₁, h₂, MonoidalCategory.pentagon]

end Associator

section Triangle

-- See the comment on this attribute at the unitors.
attribute [local implicit_reducible] regular

/-- The triangle identity for the associators and unitors of the relative tensor product. -/
theorem relAssociator_triangle [IsQSystem Q.X] (M : Bimod P Q) (N : Bimod Q R)
    [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N] :
    (relAssociator M (regular Q) N).hom ≫ relWhiskerLeft M (relLeftUnitor N).hom =
      relWhiskerRight N (relRightUnitor M).hom := by
  -- Both sides are restrictions of maps out of `(X ⊗ Q) ⊗ Y`: of `X ⊗ λ_Y` and `ρ_X ⊗ Y`.
  have h₁ : ((relAssociator M (regular Q) N).hom ≫ relWhiskerLeft M (relLeftUnitor N).hom).hom ≫
      (relTensorι M N).hom = (relTensorι (relTensor M (regular Q)) N).hom ≫
        (relTensorι M (regular Q)).hom ▷ N.X ≫ (α_ M.X Q.X N.X).hom ≫ M.X ◁ N.actLeft := by
    rw [comp_hom', Category.assoc, relWhiskerLeft_hom_comp_relTensorι_hom, relLeftUnitor_hom_hom,
      MonoidalCategory.whiskerLeft_comp, relAssociator_hom_hom_comp_relTensorι_hom_assoc]
    dsimp only [regular]
  have h₂ : (relWhiskerRight N (relRightUnitor M).hom).hom ≫ (relTensorι M N).hom =
      (relTensorι (relTensor M (regular Q)) N).hom ≫
        (relTensorι M (regular Q)).hom ▷ N.X ≫ M.actRight ▷ N.X := by
    rw [relWhiskerRight_hom_comp_relTensorι_hom, relRightUnitor_hom_hom, comp_whiskerRight]
  -- They agree after the balanced projector, which both absorb.
  refine relTensor_hom_ext ?_
  rw [← relTensorι_hom_comp_balancedProjector, ← Category.assoc, ← Category.assoc, h₁, h₂]
  simp only [Category.assoc]
  rw [actRight_whiskerRight_comp_balancedProjector]

end Triangle

/-! ### Comparison with the tensor product of bimodules -/

section Comparison

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [IsQSystem Q.X]

section

variable (M : Bimod P Q) (N : Bimod Q R) [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N]

/-- The relative tensor product of dagger Frobenius bimodules is isomorphic to Mathlib's tensor
product of bimodules. -/
noncomputable def relTensorIso : relTensor M N ≅ M.tensorBimod N :=
  isoTensorBimodOfBalancedProjector _ _ _ _ _ _

/-- The comparison isomorphism carries the projection onto the relative tensor product to the
quotient map. -/
@[reassoc (attr := simp)]
theorem relTensorπ_hom_comp_relTensorIso_hom_hom :
    (relTensorπ M N).hom ≫ (relTensorIso M N).hom.hom = tensorπ M N :=
  (congrArg (· ≫ _) (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _)).trans
    (comp_isoTensorBimodOfBalancedProjector_hom_hom _ _ _ _ _ _)

/-- The inverse of the comparison isomorphism carries the quotient map to the projection onto the
relative tensor product. -/
@[reassoc (attr := simp)]
theorem tensorπ_comp_relTensorIso_inv_hom :
    tensorπ M N ≫ (relTensorIso M N).inv.hom = (relTensorπ M N).hom :=
  (tensorπ_comp_isoTensorBimodOfBalancedProjector_inv_hom _ _ _ _ _ _).trans
    (toTensorBimodOfBalancedProjector_hom _ _ _ _ _ _).symm

end

section

variable {M M' : Bimod P Q} {N N' : Bimod Q R} [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod M']
  [DaggerFrobeniusBimod N] [DaggerFrobeniusBimod N']

/-- The comparison is natural in the first bimodule. -/
@[reassoc]
theorem whiskerRight_comp_relTensorIso_inv (f : M ⟶ M') :
    whiskerRight f N ≫ (relTensorIso M' N).inv =
      (relTensorIso M N).inv ≫ relWhiskerRight N f := by
  refine tensorBimod_hom_ext ?_
  simp only [comp_hom', tensorπ_whiskerRight_hom_assoc, tensorπ_comp_relTensorIso_inv_hom,
    tensorπ_comp_relTensorIso_inv_hom_assoc, relTensorπ_hom_comp_relWhiskerRight_hom]

/-- The comparison is natural in the second bimodule. -/
@[reassoc]
theorem whiskerLeft_comp_relTensorIso_inv (g : N ⟶ N') :
    whiskerLeft M g ≫ (relTensorIso M N').inv =
      (relTensorIso M N).inv ≫ relWhiskerLeft M g := by
  refine tensorBimod_hom_ext ?_
  simp only [comp_hom', tensorπ_whiskerLeft_hom_assoc, tensorπ_comp_relTensorIso_inv_hom,
    tensorπ_comp_relTensorIso_inv_hom_assoc, relTensorπ_hom_comp_relWhiskerLeft_hom]

end

/-- The comparison carries the associator of the relative tensor product to Mathlib's associator
of bimodules. -/
@[reassoc]
theorem whiskerRight_relTensorIso_inv_comp_relAssociator_hom [IsQSystem R.X] (M : Bimod P Q)
    (N : Bimod Q R) (K : Bimod R S) [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N]
    [DaggerFrobeniusBimod K] :
    whiskerRight (relTensorIso M N).inv K ≫ (relTensorIso (relTensor M N) K).inv ≫
        (relAssociator M N K).hom =
      (associatorBimod M N K).hom ≫ whiskerLeft M (relTensorIso N K).inv ≫
        (relTensorIso M (relTensor N K)).inv := by
  refine tensorBimod_hom_ext ((cancel_epi (tensorπ M N ▷ K.X)).1 ?_)
  simp only [comp_hom', tensorπ_whiskerRight_hom_assoc, tensorπ_associatorBimod_hom_hom_assoc,
    tensorπ_whiskerLeft_hom_assoc, tensorπ_comp_relTensorIso_inv_hom,
    tensorπ_comp_relTensorIso_inv_hom_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact relTensorπ_hom_comp_relAssociator_hom_hom M N K

/-- The comparison carries the left unitor of the relative tensor product to Mathlib's left unitor
of bimodules. -/
theorem relTensorIso_trans_leftUnitorBimod (N : Bimod Q R) [DaggerFrobeniusBimod N] :
    relTensorIso (regular Q) N ≪≫ leftUnitorBimod N = relLeftUnitor N :=
  isoTensorBimodOfBalancedProjector_trans_leftUnitorBimod _ _ _ _ _

/-- The comparison carries the right unitor of the relative tensor product to Mathlib's right
unitor of bimodules. -/
theorem relTensorIso_trans_rightUnitorBimod (M : Bimod P Q) [DaggerFrobeniusBimod M] :
    relTensorIso M (regular Q) ≪≫ rightUnitorBimod M = relRightUnitor M :=
  isoTensorBimodOfBalancedProjector_trans_rightUnitorBimod _ _ _ _ _

end Comparison

end Bimod
