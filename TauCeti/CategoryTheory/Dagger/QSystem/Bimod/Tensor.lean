/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Splitting
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The relative tensor product of bimodules between Q-systems

Let `X` be a `P`-`Q`-bimodule and `Y` a `Q`-`R`-bimodule over monoid objects of a dagger monoidal
category, with `Q` a Q-system. The balanced projector `p` on `X ⊗ Y` commutes with the outer actions
of `P` and `R`, so it is an idempotent endomorphism of the `P`-`R`-bimodule `X ⊗ Y`
(`Bimod.outerTensor`). A splitting `r ≫ s = p`, `s ≫ r = 1` of it therefore carries a
`P`-`R`-bimodule structure (`Bimod.ofSplitting`), with actions `r(λ_X ⊗ 1)(1 ⊗ s)` and
`r(1 ⊗ ρ_Y)(s ⊗ 1)`: this is the relative tensor product `X ⊗_Q Y`. It is isomorphic, as a
bimodule, to Mathlib's `Bimod.tensorBimod X Y`, by the isomorphism of underlying objects compatible
with the two quotient maps from `X ⊗ Y`.

When the splitting is by an isometry `v`, with `v†v = 1` and `vv† = p`, and `X` and `Y` are dagger
Frobenius bimodules, the relative tensor product is again a dagger Frobenius bimodule.

For a `P`-`Q`-bimodule `X`, the right action `ρ_X` splits the balanced projector `p` on `X ⊗ Q`,
with section `p(1 ⊗ i_Q)`, so `X ⊗_Q Q ≅ X` on any splitting of `p`. When `X` is dagger Frobenius
this section is `ρ_X†`, that is `ρ_Xρ_X† = 1` and `ρ_X†ρ_X = p`. Similarly `Q ⊗_Q Y ≅ Y` for a
`Q`-`R`-bimodule `Y`, by the left action. These are the unitors of the relative tensor product, and
they are carried to Mathlib's unitors `Bimod.rightUnitorBimod` and `Bimod.leftUnitorBimod`.

## Main declarations

* `TauCeti.DaggerFrobeniusBimod.outerTensor`: the outer tensor product of dagger Frobenius
  bimodules is a dagger Frobenius bimodule.
* `Bimod.balancedProjectorHom`: the balanced projector as an endomorphism of the bimodule
  `X ⊗ Y`, idempotent when `Q` is a Q-system
  (`Bimod.balancedProjectorHom_comp_balancedProjectorHom`).
* `Bimod.tensorBimodOfBalancedProjector`: the relative tensor product `X ⊗_Q Y` on a splitting of
  the balanced projector, with the retraction `Bimod.toTensorBimodOfBalancedProjector` from `X ⊗ Y`
  and the section `Bimod.fromTensorBimodOfBalancedProjector` into it, a split epimorphism and a
  split monomorphism of bimodules.
* `Bimod.tensorBimodOfBalancedProjectorIso`: two splittings of the balanced projector give
  isomorphic relative tensor products.
* `Bimod.daggerFrobeniusBimod_tensorBimodOfBalancedProjector`: on a splitting by an isometry, the
  relative tensor product of dagger Frobenius bimodules is a dagger Frobenius bimodule.
* `Bimod.isoTensorBimodOfBalancedProjector`: the relative tensor product on a splitting of the
  balanced projector is isomorphic to Mathlib's `Bimod.tensorBimod`.
* `Bimod.rightUnitorOfBalancedProjector`, `Bimod.leftUnitorOfBalancedProjector`: the unitors
  `X ⊗_Q Q ≅ X` and `Q ⊗_Q Y ≅ Y`, with
  `Bimod.isoTensorBimodOfBalancedProjector_trans_rightUnitorBimod` and
  `Bimod.isoTensorBimodOfBalancedProjector_trans_leftUnitorBimod` comparing them with Mathlib's.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for the relative tensor product of bimodules
  between Q-systems as the range of the balanced projector, and its unitors.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C]
variable {P Q Q' R : Mon C}

namespace DaggerFrobeniusBimod

/-- The outer tensor product `X ⊗ Y` of dagger Frobenius bimodules, with the left action on `X` and
the right action on `Y`, is a dagger Frobenius bimodule. -/
instance outerTensor (M : Bimod P Q) (N : Bimod Q' R) [DaggerFrobeniusBimod M]
    [DaggerFrobeniusBimod N] : DaggerFrobeniusBimod (M.outerTensor N) where
  actLeft_comp_dagger_actLeft := by
    simp only [Bimod.outerTensor_actLeft, Bimod.outerTensor_X, dagger_comp,
      DaggerMonoidalCategory.dagger_whiskerRight, dagger_associator_inv, Category.assoc]
    rw [← comp_whiskerRight_assoc, actLeft_comp_dagger_actLeft]
    monoidal
  actRight_comp_dagger_actRight := by
    simp only [Bimod.outerTensor_actRight, Bimod.outerTensor_X, dagger_comp,
      DaggerMonoidalCategory.dagger_whiskerLeft, dagger_associator_hom, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, actRight_comp_dagger_actRight]
    monoidal

end DaggerFrobeniusBimod

end TauCeti

namespace Bimod

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R : Mon C}

/-! ### The relative tensor product -/

variable (M : Bimod P Q) (N : Bimod Q R)

/-- The balanced projector `p = (ρ_X ⊗ λ_Y)(1 ⊗ m_Q†i_Q ⊗ 1)` as an endomorphism of the
`P`-`R`-bimodule `X ⊗ Y`: it commutes with the outer actions. -/
def balancedProjectorHom : M.outerTensor N ⟶ M.outerTensor N where
  hom := balancedProjector M N
  left_act_hom := by
    rw [outerTensor_actLeft, Category.assoc, actLeft_whiskerRight_comp_balancedProjector]
  right_act_hom := by
    rw [outerTensor_actRight, Category.assoc, whiskerLeft_actRight_comp_balancedProjector]

/-- The underlying morphism of `Bimod.balancedProjectorHom` is the balanced projector. -/
@[simp]
theorem balancedProjectorHom_hom : (balancedProjectorHom M N).hom = balancedProjector M N := (rfl)

/-- The balanced projector over a Q-system is idempotent as an endomorphism of the bimodule
`X ⊗ Y`. -/
@[reassoc (attr := simp)]
theorem balancedProjectorHom_comp_balancedProjectorHom [DaggerMonoidalCategory C] [IsQSystem Q.X] :
    balancedProjectorHom M N ≫ balancedProjectorHom M N = balancedProjectorHom M N :=
  Bimod.hom_ext _ _ (balancedProjector_comp_balancedProjector M N)

variable {W : C} (r : M.X ⊗ N.X ⟶ W) (s : W ⟶ M.X ⊗ N.X) (hsr : s ≫ r = 𝟙 W)
  (hrs : r ≫ s = balancedProjector M N)

/-- The relative tensor product `X ⊗_Q Y` of a `P`-`Q`-bimodule `X` and a `Q`-`R`-bimodule `Y`, on a
splitting `r ≫ s = p`, `s ≫ r = 1` of the balanced projector `p` on `X ⊗ Y`: the `P`-`R`-bimodule
with underlying object `W` and actions `r(λ_X ⊗ 1)(1 ⊗ s)` and `r(1 ⊗ ρ_Y)(s ⊗ 1)`. When `Q` is a
Q-system it is isomorphic to Mathlib's `Bimod.tensorBimod X Y`
(`Bimod.isoTensorBimodOfBalancedProjector`). -/
@[expose, implicit_reducible, simps! X actLeft actRight]
def tensorBimodOfBalancedProjector : Bimod P R :=
  (M.outerTensor N).ofSplitting (balancedProjectorHom M N) r s hsr
    (hrs.trans (balancedProjectorHom_hom M N).symm)

/-- The retraction `r` onto the relative tensor product, as a morphism of `P`-`R`-bimodules from the
outer tensor product `X ⊗ Y`. -/
def toTensorBimodOfBalancedProjector :
    M.outerTensor N ⟶ tensorBimodOfBalancedProjector M N r s hsr hrs :=
  ofSplittingπ hsr (hrs.trans (balancedProjectorHom_hom M N).symm)

/-- The underlying morphism of `Bimod.toTensorBimodOfBalancedProjector` is `r`. -/
@[simp]
theorem toTensorBimodOfBalancedProjector_hom :
    (toTensorBimodOfBalancedProjector M N r s hsr hrs).hom = r :=
  ofSplittingπ_hom _ _

/-- The section `s` of the relative tensor product, as a morphism of `P`-`R`-bimodules into the
outer tensor product `X ⊗ Y`. -/
def fromTensorBimodOfBalancedProjector :
    tensorBimodOfBalancedProjector M N r s hsr hrs ⟶ M.outerTensor N :=
  ofSplittingι hsr (hrs.trans (balancedProjectorHom_hom M N).symm)

/-- The underlying morphism of `Bimod.fromTensorBimodOfBalancedProjector` is `s`. -/
@[simp]
theorem fromTensorBimodOfBalancedProjector_hom :
    (fromTensorBimodOfBalancedProjector M N r s hsr hrs).hom = s :=
  ofSplittingι_hom _ _

/-- The section followed by the retraction of the relative tensor product is the identity. -/
@[reassoc (attr := simp)]
theorem fromTensorBimodOfBalancedProjector_comp_toTensorBimodOfBalancedProjector :
    fromTensorBimodOfBalancedProjector M N r s hsr hrs ≫
      toTensorBimodOfBalancedProjector M N r s hsr hrs = 𝟙 _ :=
  ofSplittingι_comp_ofSplittingπ _ _

/-- The retraction onto the relative tensor product followed by the section is the balanced
projector. -/
@[reassoc (attr := simp)]
theorem toTensorBimodOfBalancedProjector_comp_fromTensorBimodOfBalancedProjector :
    toTensorBimodOfBalancedProjector M N r s hsr hrs ≫
      fromTensorBimodOfBalancedProjector M N r s hsr hrs = balancedProjectorHom M N :=
  ofSplittingπ_comp_ofSplittingι _ _

/-- The retraction onto the relative tensor product absorbs the balanced projector. -/
@[reassoc (attr := simp)]
theorem balancedProjectorHom_comp_toTensorBimodOfBalancedProjector :
    balancedProjectorHom M N ≫ toTensorBimodOfBalancedProjector M N r s hsr hrs =
      toTensorBimodOfBalancedProjector M N r s hsr hrs :=
  comp_ofSplittingπ _ _

/-- The section of the relative tensor product is fixed by the balanced projector. -/
@[reassoc (attr := simp)]
theorem fromTensorBimodOfBalancedProjector_comp_balancedProjectorHom :
    fromTensorBimodOfBalancedProjector M N r s hsr hrs ≫ balancedProjectorHom M N =
      fromTensorBimodOfBalancedProjector M N r s hsr hrs :=
  ofSplittingι_comp _ _

/-- The retraction onto the relative tensor product is a split epimorphism of bimodules. So
morphisms out of the relative tensor product are determined by their composites with it. -/
instance : IsSplitEpi (toTensorBimodOfBalancedProjector M N r s hsr hrs) :=
  IsSplitEpi.mk' ⟨fromTensorBimodOfBalancedProjector M N r s hsr hrs,
    fromTensorBimodOfBalancedProjector_comp_toTensorBimodOfBalancedProjector M N r s hsr hrs⟩

/-- The section of the relative tensor product is a split monomorphism of bimodules. -/
instance : IsSplitMono (fromTensorBimodOfBalancedProjector M N r s hsr hrs) :=
  IsSplitMono.mk' ⟨toTensorBimodOfBalancedProjector M N r s hsr hrs,
    fromTensorBimodOfBalancedProjector_comp_toTensorBimodOfBalancedProjector M N r s hsr hrs⟩

section Iso

variable {W' : C} (r' : M.X ⊗ N.X ⟶ W') (s' : W' ⟶ M.X ⊗ N.X) (hsr' : s' ≫ r' = 𝟙 W')
  (hrs' : r' ≫ s' = balancedProjector M N)

/-- The relative tensor products `X ⊗_Q Y` on two splittings `r ≫ s = p` and `r' ≫ s' = p` of the
balanced projector `p` are isomorphic, by `s ≫ r'` with inverse `s' ≫ r`. -/
def tensorBimodOfBalancedProjectorIso :
    tensorBimodOfBalancedProjector M N r s hsr hrs ≅
      tensorBimodOfBalancedProjector M N r' s' hsr' hrs' :=
  ofSplittingIso hsr _ hsr' _

/-- The underlying morphism of `Bimod.tensorBimodOfBalancedProjectorIso` is `s ≫ r'`. -/
@[simp]
theorem tensorBimodOfBalancedProjectorIso_hom_hom :
    (tensorBimodOfBalancedProjectorIso M N r s hsr hrs r' s' hsr' hrs').hom.hom = s ≫ r' :=
  ofSplittingIso_hom_hom _ _ _ _

/-- The underlying morphism of the inverse of `Bimod.tensorBimodOfBalancedProjectorIso` is
`s' ≫ r`. -/
@[simp]
theorem tensorBimodOfBalancedProjectorIso_inv_hom :
    (tensorBimodOfBalancedProjectorIso M N r s hsr hrs r' s' hsr' hrs').inv.hom = s' ≫ r :=
  ofSplittingIso_inv_hom _ _ _ _

/-- The isomorphism between the relative tensor products on two splittings of the balanced projector
carries one retraction from `X ⊗ Y` to the other. -/
@[reassoc (attr := simp)]
theorem toTensorBimodOfBalancedProjector_comp_tensorBimodOfBalancedProjectorIso_hom :
    toTensorBimodOfBalancedProjector M N r s hsr hrs ≫
        (tensorBimodOfBalancedProjectorIso M N r s hsr hrs r' s' hsr' hrs').hom =
      toTensorBimodOfBalancedProjector M N r' s' hsr' hrs' :=
  ofSplittingπ_comp_ofSplittingIso_hom _ _ _ _

end Iso

/-- On a splitting `v†v = 1`, `vv† = p` of the balanced projector by an isometry `v`, the relative
tensor product of dagger Frobenius bimodules is a dagger Frobenius bimodule. -/
theorem daggerFrobeniusBimod_tensorBimodOfBalancedProjector [DaggerMonoidalCategory C]
    [DaggerFrobeniusBimod M] [DaggerFrobeniusBimod N] (v : W ⟶ M.X ⊗ N.X)
    (hv : v ≫ dagger v = 𝟙 W) (hp : dagger v ≫ v = balancedProjector M N) :
    DaggerFrobeniusBimod (tensorBimodOfBalancedProjector M N (dagger v) v hv hp) :=
  daggerFrobeniusBimod_ofSplitting (M.outerTensor N) (balancedProjectorHom M N) v hv
    (hp.trans (balancedProjectorHom_hom M N).symm)

section Comparison

variable [DaggerMonoidalCategory C] [IsQSystem Q.X] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The relative tensor product `X ⊗_Q Y`, built on a splitting `r ≫ s = p`, `s ≫ r = 1` of the
balanced projector, is isomorphic as a `P`-`R`-bimodule to Mathlib's `Bimod.tensorBimod X Y`. The
underlying isomorphism is `Bimod.isoTensorBimodXOfBalancedProjector`, the unique one carrying `r` to
the quotient map onto `X ⊗_Q Y`. -/
noncomputable def isoTensorBimodOfBalancedProjector :
    tensorBimodOfBalancedProjector M N r s hsr hrs ≅ M.tensorBimod N :=
  ofSplittingIsoOfHom hsr _ (tensorBimodπ M N) (isoTensorBimodXOfBalancedProjector M N r s hsr hrs)
    (by rw [tensorBimodπ_hom, comp_isoTensorBimodXOfBalancedProjector_hom])

/-- The isomorphism `Bimod.isoTensorBimodOfBalancedProjector` is `s` followed by the quotient map
onto `X ⊗_Q Y`. -/
theorem isoTensorBimodOfBalancedProjector_hom_hom :
    (isoTensorBimodOfBalancedProjector M N r s hsr hrs).hom.hom = s ≫ tensorπ M N :=
  (ofSplittingIsoOfHom_hom_hom _ _ _ _ _).trans
    (isoTensorBimodXOfBalancedProjector_hom M N r s hsr hrs)

/-- The isomorphism `Bimod.isoTensorBimodOfBalancedProjector` carries the retraction onto the
relative tensor product to Mathlib's quotient map onto `X ⊗_Q Y`. -/
@[reassoc (attr := simp)]
theorem comp_isoTensorBimodOfBalancedProjector_hom_hom :
    r ≫ (isoTensorBimodOfBalancedProjector M N r s hsr hrs).hom.hom = tensorπ M N := by
  rw [isoTensorBimodOfBalancedProjector_hom_hom, ← isoTensorBimodXOfBalancedProjector_hom M N r s
    hsr hrs, comp_isoTensorBimodXOfBalancedProjector_hom]

/-- The inverse of `Bimod.isoTensorBimodOfBalancedProjector` carries the quotient map onto
`X ⊗_Q Y` to `r`. -/
@[reassoc (attr := simp)]
theorem tensorπ_comp_isoTensorBimodOfBalancedProjector_inv_hom :
    tensorπ M N ≫ (isoTensorBimodOfBalancedProjector M N r s hsr hrs).inv.hom = r :=
  (congrArg (tensorπ M N ≫ ·) (ofSplittingIsoOfHom_inv_hom _ _ _ _ _)).trans
    (tensorπ_comp_isoTensorBimodXOfBalancedProjector_inv M N r s hsr hrs)

/-- The isomorphism `Bimod.isoTensorBimodOfBalancedProjector` is compatible with the two quotient
maps out of `X ⊗ Y`, as morphisms of bimodules: it carries the retraction onto the relative tensor
product to `Bimod.tensorBimodπ`. -/
@[reassoc (attr := simp)]
theorem toTensorBimodOfBalancedProjector_comp_isoTensorBimodOfBalancedProjector_hom :
    toTensorBimodOfBalancedProjector M N r s hsr hrs ≫
      (isoTensorBimodOfBalancedProjector M N r s hsr hrs).hom = tensorBimodπ M N :=
  ofSplittingπ_comp_ofSplittingIsoOfHom_hom _ _ _ _ _

/-- An isomorphism of bimodules carrying `r` to the quotient map onto `X ⊗_Q Y` is
`Bimod.isoTensorBimodOfBalancedProjector`. -/
theorem eq_isoTensorBimodOfBalancedProjector
    (e : tensorBimodOfBalancedProjector M N r s hsr hrs ≅ M.tensorBimod N)
    (he : r ≫ e.hom.hom = tensorπ M N) :
    e = isoTensorBimodOfBalancedProjector M N r s hsr hrs := by
  ext
  rw [isoTensorBimodOfBalancedProjector_hom_hom, ← he, reassoc_of% hsr]

end Comparison

/-! ### The unitors -/

section Unitors

variable [DaggerMonoidalCategory C] [IsQSystem Q.X]

section Right

variable (r : M.X ⊗ (regular Q).X ⟶ W) (s : W ⟶ M.X ⊗ (regular Q).X)
  (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = balancedProjector M (regular Q))

/-- For a `P`-`Q`-bimodule `X` with `Q` a Q-system, the right unitor `X ⊗_Q Q ≅ X` of the relative
tensor product on a splitting `r ≫ s = p`, `s ≫ r = 1` of the balanced projector `p` on `X ⊗ Q`: the
right action `ρ_X` of `Q` also splits `p`, with section `p(1 ⊗ i_Q)`, so `s ≫ ρ_X` is an
isomorphism, whose inverse is the unit `X ⟶ X ⊗ Q` followed by `r`. -/
def rightUnitorOfBalancedProjector :
    tensorBimodOfBalancedProjector M (regular Q) r s hsr hrs ≅ M :=
  ofSplittingIsoOfSection hsr _ M.actRightHom
    ((ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ balancedProjector M (regular Q))
    (by rw [actRightHom_hom]; exact unit_comp_balancedProjector_comp_actRight M)
    (by
      rw [actRightHom_hom, balancedProjectorHom_hom]
      exact actRight_comp_unit_comp_balancedProjector M)

/-- The right unitor `X ⊗_Q Q ≅ X` is the section `s` followed by the right action of `Q`. -/
@[simp]
theorem rightUnitorOfBalancedProjector_hom_hom :
    (rightUnitorOfBalancedProjector M r s hsr hrs).hom.hom = s ≫ M.actRight :=
  (ofSplittingIsoOfSection_hom_hom _ _ _ _ _ _).trans (by rw [actRightHom_hom])

/-- The inverse of the right unitor `X ⊗_Q Q ≅ X` is the unit `X ⟶ X ⊗ Q` followed by the
retraction `r`. -/
@[simp]
theorem rightUnitorOfBalancedProjector_inv_hom :
    (rightUnitorOfBalancedProjector M r s hsr hrs).inv.hom =
      (ρ_ M.X).inv ≫ M.X ◁ η[Q.X] ≫ r := by
  have h : balancedProjector M (regular Q) ≫ r = r := by
    rw [← hrs, Category.assoc, hsr, Category.comp_id]
  exact (ofSplittingIsoOfSection_inv_hom _ _ _ _ _ _).trans <| (Category.assoc _ _ _).trans <|
    congrArg ((ρ_ M.X).inv ≫ ·) ((Category.assoc _ _ _).trans (congrArg (M.X ◁ η[Q.X] ≫ ·) h))

/-- For a dagger Frobenius bimodule `X`, the inverse of the right unitor `X ⊗_Q Q ≅ X` is the dagger
of the right action of `Q` followed by the retraction `r`. -/
theorem rightUnitorOfBalancedProjector_inv_hom_eq_dagger [DaggerFrobeniusBimod M] :
    (rightUnitorOfBalancedProjector M r s hsr hrs).inv.hom = dagger M.actRight ≫ r :=
  (ofSplittingIsoOfSection_inv_hom _ _ _ _ _ _).trans
    (congrArg (· ≫ r) (dagger_actRight_eq_unit_comp_balancedProjector M).symm)

/-- The right unitor `X ⊗_Q Q ≅ X` carries the retraction from `X ⊗ Q` onto the relative tensor
product to the right action of `Q`, as morphisms of bimodules. -/
@[reassoc (attr := simp)]
theorem toTensorBimodOfBalancedProjector_comp_rightUnitorOfBalancedProjector_hom :
    toTensorBimodOfBalancedProjector M (regular Q) r s hsr hrs ≫
      (rightUnitorOfBalancedProjector M r s hsr hrs).hom = M.actRightHom :=
  ofSplittingπ_comp_ofSplittingIsoOfSection_hom _ _ _ _ _ _

/-- The right unitor `X ⊗_Q Q ≅ X` of the relative tensor product is carried to Mathlib's right
unitor `Bimod.rightUnitorBimod` by the comparison with `Bimod.tensorBimod`. -/
theorem isoTensorBimodOfBalancedProjector_trans_rightUnitorBimod [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    isoTensorBimodOfBalancedProjector M (regular Q) r s hsr hrs ≪≫ rightUnitorBimod M =
      rightUnitorOfBalancedProjector M r s hsr hrs := by
  ext
  rw [Iso.trans_hom, comp_hom', isoTensorBimodOfBalancedProjector_hom_hom, Category.assoc,
    tensorπ_rightUnitorBimod_hom_hom, rightUnitorOfBalancedProjector_hom_hom]

end Right

section Left

variable (r : (regular Q).X ⊗ N.X ⟶ W) (s : W ⟶ (regular Q).X ⊗ N.X)
  (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = balancedProjector (regular Q) N)

/-- For a `Q`-`R`-bimodule `Y` with `Q` a Q-system, the left unitor `Q ⊗_Q Y ≅ Y` of the relative
tensor product on a splitting `r ≫ s = p`, `s ≫ r = 1` of the balanced projector `p` on `Q ⊗ Y`: the
left action `λ_Y` of `Q` also splits `p`, with section `p(i_Q ⊗ 1)`, so `s ≫ λ_Y` is an
isomorphism, whose inverse is the unit `Y ⟶ Q ⊗ Y` followed by `r`. -/
def leftUnitorOfBalancedProjector :
    tensorBimodOfBalancedProjector (regular Q) N r s hsr hrs ≅ N :=
  ofSplittingIsoOfSection hsr _ N.actLeftHom
    ((λ_ N.X).inv ≫ η[Q.X] ▷ N.X ≫ balancedProjector (regular Q) N)
    (by rw [actLeftHom_hom]; exact unit_comp_balancedProjector_comp_actLeft N)
    (by
      rw [actLeftHom_hom, balancedProjectorHom_hom]
      exact actLeft_comp_unit_comp_balancedProjector N)

/-- The left unitor `Q ⊗_Q Y ≅ Y` is the section `s` followed by the left action of `Q`. -/
@[simp]
theorem leftUnitorOfBalancedProjector_hom_hom :
    (leftUnitorOfBalancedProjector N r s hsr hrs).hom.hom = s ≫ N.actLeft :=
  (ofSplittingIsoOfSection_hom_hom _ _ _ _ _ _).trans (by rw [actLeftHom_hom])

/-- The inverse of the left unitor `Q ⊗_Q Y ≅ Y` is the unit `Y ⟶ Q ⊗ Y` followed by the
retraction `r`. -/
@[simp]
theorem leftUnitorOfBalancedProjector_inv_hom :
    (leftUnitorOfBalancedProjector N r s hsr hrs).inv.hom =
      (λ_ N.X).inv ≫ η[Q.X] ▷ N.X ≫ r := by
  have h : balancedProjector (regular Q) N ≫ r = r := by
    rw [← hrs, Category.assoc, hsr, Category.comp_id]
  exact (ofSplittingIsoOfSection_inv_hom _ _ _ _ _ _).trans <| (Category.assoc _ _ _).trans <|
    congrArg ((λ_ N.X).inv ≫ ·) ((Category.assoc _ _ _).trans (congrArg (η[Q.X] ▷ N.X ≫ ·) h))

/-- For a dagger Frobenius bimodule `Y`, the inverse of the left unitor `Q ⊗_Q Y ≅ Y` is the dagger
of the left action of `Q` followed by the retraction `r`. -/
theorem leftUnitorOfBalancedProjector_inv_hom_eq_dagger [DaggerFrobeniusBimod N] :
    (leftUnitorOfBalancedProjector N r s hsr hrs).inv.hom = dagger N.actLeft ≫ r :=
  (ofSplittingIsoOfSection_inv_hom _ _ _ _ _ _).trans
    (congrArg (· ≫ r) (dagger_actLeft_eq_unit_comp_balancedProjector N).symm)

/-- The left unitor `Q ⊗_Q Y ≅ Y` carries the retraction from `Q ⊗ Y` onto the relative tensor
product to the left action of `Q`, as morphisms of bimodules. -/
@[reassoc (attr := simp)]
theorem toTensorBimodOfBalancedProjector_comp_leftUnitorOfBalancedProjector_hom :
    toTensorBimodOfBalancedProjector (regular Q) N r s hsr hrs ≫
      (leftUnitorOfBalancedProjector N r s hsr hrs).hom = N.actLeftHom :=
  ofSplittingπ_comp_ofSplittingIsoOfSection_hom _ _ _ _ _ _

/-- The left unitor `Q ⊗_Q Y ≅ Y` of the relative tensor product is carried to Mathlib's left
unitor `Bimod.leftUnitorBimod` by the comparison with `Bimod.tensorBimod`. -/
theorem isoTensorBimodOfBalancedProjector_trans_leftUnitorBimod [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    isoTensorBimodOfBalancedProjector (regular Q) N r s hsr hrs ≪≫ leftUnitorBimod N =
      leftUnitorOfBalancedProjector N r s hsr hrs := by
  ext
  rw [Iso.trans_hom, comp_hom', isoTensorBimodOfBalancedProjector_hom_hom, Category.assoc,
    tensorπ_leftUnitorBimod_hom_hom, leftUnitorOfBalancedProjector_hom_hom]

end Left

end Unitors

end Bimod
