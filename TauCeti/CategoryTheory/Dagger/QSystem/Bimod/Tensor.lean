/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
public import TauCeti.CategoryTheory.Monoidal.Bimod.Splitting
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
Frobenius bimodules, the relative tensor product is again a dagger Frobenius bimodule. For the
regular bimodule of `Q` the actions themselves split the balanced projector, `ρ_Xρ_X† = 1` and
`ρ_X†ρ_X = p`, so `X ⊗_Q Q` is `X` itself, and similarly `P ⊗_P X` is `X`. These are the unitors of
the relative tensor product, and they are carried to Mathlib's unitors `Bimod.rightUnitorBimod` and
`Bimod.leftUnitorBimod`.

## Main declarations

* `TauCeti.DaggerFrobeniusBimod.outerTensor`: the outer tensor product of dagger Frobenius
  bimodules is a dagger Frobenius bimodule.
* `Bimod.daggerFrobeniusBimod_ofSplitting`: splitting a dagger Frobenius bimodule by an isometry
  gives a dagger Frobenius bimodule.
* `Bimod.balancedProjectorHom`: the balanced projector as an endomorphism of the bimodule
  `X ⊗ Y`.
* `Bimod.isoTensorBimodOfBalancedProjector`: the relative tensor product on a splitting of the
  balanced projector is isomorphic to Mathlib's `Bimod.tensorBimod`.
* `Bimod.rightUnitorOfBalancedProjector`, `Bimod.leftUnitorOfBalancedProjector`: the unitors
  `X ⊗_Q Q ≅ X` and `P ⊗_P X ≅ X`, with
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

/-! ### Splitting dagger Frobenius bimodules by isometries -/

section Isometry

variable [DaggerMonoidalCategory C] (B : Bimod P R) [DaggerFrobeniusBimod B] (e : B ⟶ B) {W : C}
  (v : W ⟶ B.X) (hv : v ≫ dagger v = 𝟙 W) (he : dagger v ≫ v = e.hom)

include hv he in
/-- Splitting a dagger Frobenius bimodule `B` along an isometry `v : W ⟶ B` whose range projection
`v v†` is a bimodule endomorphism `e` of `B` gives a dagger Frobenius bimodule structure on `W`. -/
theorem daggerFrobeniusBimod_ofSplitting :
    DaggerFrobeniusBimod (B.ofSplitting e (dagger v) v hv he) := by
  have hve : v ≫ e.hom = v := by rw [← he, reassoc_of% hv]
  constructor
  · dsimp only [ofSplitting_X, ofSplitting_actLeft]
    simp only [dagger_comp, dagger_dagger, DaggerMonoidalCategory.dagger_whiskerLeft,
      Category.assoc]
    rw [reassoc_of% he, Hom.left_act_hom_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hve,
      DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
  · dsimp only [ofSplitting_X, ofSplitting_actRight]
    simp only [dagger_comp, dagger_dagger, DaggerMonoidalCategory.dagger_whiskerRight,
      Category.assoc]
    rw [reassoc_of% he, Hom.right_act_hom_assoc, ← comp_whiskerRight_assoc, hve,
      DaggerFrobeniusBimod.actRight_comp_dagger_actRight_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight]

end Isometry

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
  isoOfIso (isoTensorBimodXOfBalancedProjector M N r s hsr hrs)
    (by
      simp only [tensorBimodOfBalancedProjector_actLeft, tensorBimod_actLeft,
        isoTensorBimodXOfBalancedProjector_hom, Category.assoc]
      rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_tensorπ_actLeft, reassoc_of% hrs,
        (balancedProjector_comp_eq_self_iff M N).2 (tensorπ_condition M N)])
    (by
      simp only [tensorBimodOfBalancedProjector_actRight, tensorBimod_actRight,
        isoTensorBimodXOfBalancedProjector_hom, Category.assoc]
      rw [comp_whiskerRight_assoc, tensorπ_whiskerRight_actRight, reassoc_of% hrs,
        (balancedProjector_comp_eq_self_iff M N).2 (tensorπ_condition M N)])

/-- The isomorphism `Bimod.isoTensorBimodOfBalancedProjector` is `s` followed by the quotient map
onto `X ⊗_Q Y`. -/
theorem isoTensorBimodOfBalancedProjector_hom_hom :
    (isoTensorBimodOfBalancedProjector M N r s hsr hrs).hom.hom = s ≫ tensorπ M N :=
  (isoOfIso_hom_hom _ _ _).trans (isoTensorBimodXOfBalancedProjector_hom M N r s hsr hrs)

/-- The isomorphism `Bimod.isoTensorBimodOfBalancedProjector` carries the retraction onto the
relative tensor product to Mathlib's quotient map onto `X ⊗_Q Y`. -/
@[reassoc (attr := simp)]
theorem comp_isoTensorBimodOfBalancedProjector_hom_hom :
    r ≫ (isoTensorBimodOfBalancedProjector M N r s hsr hrs).hom.hom = tensorπ M N :=
  comp_isoTensorBimodXOfBalancedProjector_hom M N r s hsr hrs

/-- The inverse of `Bimod.isoTensorBimodOfBalancedProjector` carries the quotient map onto
`X ⊗_Q Y` to `r`. -/
@[reassoc (attr := simp)]
theorem tensorπ_comp_isoTensorBimodOfBalancedProjector_inv_hom :
    tensorπ M N ≫ (isoTensorBimodOfBalancedProjector M N r s hsr hrs).inv.hom = r :=
  tensorπ_comp_isoTensorBimodXOfBalancedProjector_inv M N r s hsr hrs

end Comparison

/-! ### The unitors -/

section Unitors

variable [DaggerMonoidalCategory C]

/-- For the regular bimodule of `Q` on the right, the balanced projector on `X ⊗ Q` is the range
projection `ρ_X†ρ_X` of the adjoint of the right action. -/
theorem actRight_comp_dagger_actRight_eq_balancedProjector [DaggerFrobeniusObj Q.X]
    [DaggerFrobeniusBimod M] :
    M.actRight ≫ dagger M.actRight = balancedProjector M (regular Q) := by
  rw [balancedProjector_eq_whiskerLeft_dagger_actLeft, regular_actLeft,
    DaggerFrobeniusBimod.actRight_comp_dagger_actRight]
  -- The two sides differ only in writing `(regular Q).X` for `Q.X`, which agree after unfolding
  -- `Bimod.regular`; that is not reducible, so neither `rw` nor `dsimp` can make the change.
  rfl

/-- For the regular bimodule of `Q` on the left, the balanced projector on `Q ⊗ Y` is the range
projection `λ_Y†λ_Y` of the adjoint of the left action. -/
theorem actLeft_comp_dagger_actLeft_eq_balancedProjector [DaggerFrobeniusObj Q.X]
    [DaggerFrobeniusBimod N] : N.actLeft ≫ dagger N.actLeft = balancedProjector (regular Q) N := by
  rw [balancedProjector_eq_dagger_actRight_whiskerRight, regular_actRight,
    DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft]
  -- The two sides differ only in writing `(regular Q).X` for `Q.X`, which agree after unfolding
  -- `Bimod.regular`; that is not reducible, so neither `rw` nor `dsimp` can make the change.
  rfl

variable [IsQSystem Q.X]

/-- The right unitor `X ⊗_Q Q ≅ X` of the relative tensor product: the right action of `Q` splits
the balanced projector on `X ⊗ Q`, and the bimodule structure on this splitting is that of `X`. -/
noncomputable def rightUnitorOfBalancedProjector [DaggerFrobeniusBimod M] :
    tensorBimodOfBalancedProjector M (regular Q) M.actRight (dagger M.actRight)
      (DaggerFrobeniusBimod.dagger_actRight_comp_actRight M)
      (actRight_comp_dagger_actRight_eq_balancedProjector M) ≅ M :=
  isoOfIso (Iso.refl _)
    (by
      -- `(regular Q).X` is `Q.X` only after unfolding `Bimod.regular`, which is not reducible, so
      -- the left action of the relative tensor product is restated over `Q.X`.
      change (P.X ◁ dagger M.actRight ≫ ((α_ P.X M.X Q.X).inv ≫ M.actLeft ▷ Q.X) ≫ M.actRight) ≫
        𝟙 M.X = P.X ◁ 𝟙 M.X ≫ M.actLeft
      simp only [Category.assoc, Category.comp_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      rw [Bimod.middle_assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        DaggerFrobeniusBimod.dagger_actRight_comp_actRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp])
    (by
      -- As above, the right action is restated over `Q.X`, with `μ` the right action of the
      -- regular bimodule.
      change (dagger M.actRight ▷ Q.X ≫ ((α_ M.X Q.X Q.X).hom ≫ M.X ◁ μ[Q.X]) ≫ M.actRight) ≫
        𝟙 M.X = 𝟙 M.X ▷ Q.X ≫ M.actRight
      simp only [Category.assoc, Category.comp_id, id_whiskerRight, Category.id_comp]
      rw [Bimod.right_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        DaggerFrobeniusBimod.dagger_actRight_comp_actRight, id_whiskerRight, Category.id_comp])

/-- The right unitor `X ⊗_Q Q ≅ X` is the identity on underlying objects. -/
@[simp]
theorem rightUnitorOfBalancedProjector_hom_hom [DaggerFrobeniusBimod M] :
    (rightUnitorOfBalancedProjector M).hom.hom = 𝟙 M.X :=
  isoOfIso_hom_hom _ _ _

/-- The inverse of the right unitor `X ⊗_Q Q ≅ X` is the identity on underlying objects. -/
@[simp]
theorem rightUnitorOfBalancedProjector_inv_hom [DaggerFrobeniusBimod M] :
    (rightUnitorOfBalancedProjector M).inv.hom = 𝟙 M.X :=
  isoOfIso_inv_hom _ _ _

/-- The left unitor `Q ⊗_Q Y ≅ Y` of the relative tensor product: the left action of `Q` splits the
balanced projector on `Q ⊗ Y`, and the bimodule structure on this splitting is that of `Y`. -/
noncomputable def leftUnitorOfBalancedProjector [DaggerFrobeniusBimod N] :
    tensorBimodOfBalancedProjector (regular Q) N N.actLeft (dagger N.actLeft)
      (DaggerFrobeniusBimod.dagger_actLeft_comp_actLeft N)
      (actLeft_comp_dagger_actLeft_eq_balancedProjector N) ≅ N :=
  isoOfIso (Iso.refl _)
    (by
      -- `(regular Q).X` is `Q.X` only after unfolding `Bimod.regular`, which is not reducible, so
      -- the left action of the relative tensor product is restated over `Q.X`, with `μ` the left
      -- action of the regular bimodule.
      change (Q.X ◁ dagger N.actLeft ≫ ((α_ Q.X Q.X N.X).inv ≫ μ[Q.X] ▷ N.X) ≫ N.actLeft) ≫
        𝟙 N.X = Q.X ◁ 𝟙 N.X ≫ N.actLeft
      simp only [Category.assoc, Category.comp_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      rw [Bimod.left_assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        DaggerFrobeniusBimod.dagger_actLeft_comp_actLeft, MonoidalCategory.whiskerLeft_id,
        Category.id_comp])
    (by
      -- As above, the right action is restated over `Q.X`.
      change (dagger N.actLeft ▷ R.X ≫ ((α_ Q.X N.X R.X).hom ≫ Q.X ◁ N.actRight) ≫ N.actLeft) ≫
        𝟙 N.X = 𝟙 N.X ▷ R.X ≫ N.actRight
      simp only [Category.assoc, Category.comp_id, id_whiskerRight, Category.id_comp]
      rw [← Bimod.middle_assoc, ← comp_whiskerRight_assoc,
        DaggerFrobeniusBimod.dagger_actLeft_comp_actLeft, id_whiskerRight, Category.id_comp])

/-- The left unitor `Q ⊗_Q Y ≅ Y` is the identity on underlying objects. -/
@[simp]
theorem leftUnitorOfBalancedProjector_hom_hom [DaggerFrobeniusBimod N] :
    (leftUnitorOfBalancedProjector N).hom.hom = 𝟙 N.X :=
  isoOfIso_hom_hom _ _ _

/-- The inverse of the left unitor `Q ⊗_Q Y ≅ Y` is the identity on underlying objects. -/
@[simp]
theorem leftUnitorOfBalancedProjector_inv_hom [DaggerFrobeniusBimod N] :
    (leftUnitorOfBalancedProjector N).inv.hom = 𝟙 N.X :=
  isoOfIso_inv_hom _ _ _

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The right unitor `X ⊗_Q Q ≅ X` of the relative tensor product is carried to Mathlib's right
unitor `Bimod.rightUnitorBimod` by the comparison with `Bimod.tensorBimod`. -/
theorem isoTensorBimodOfBalancedProjector_trans_rightUnitorBimod [DaggerFrobeniusBimod M] :
    isoTensorBimodOfBalancedProjector M (regular Q) M.actRight (dagger M.actRight) _ _ ≪≫
      rightUnitorBimod M = rightUnitorOfBalancedProjector M := by
  ext
  rw [Iso.trans_hom, comp_hom']
  -- The statement mentions `(regular Q).X`, which is `Q.X` only after unfolding `Bimod.regular`,
  -- so `rw` cannot match the comparison isomorphism here.
  erw [isoTensorBimodOfBalancedProjector_hom_hom]
  rw [Category.assoc, tensorπ_rightUnitorBimod_hom_hom]
  exact (DaggerFrobeniusBimod.dagger_actRight_comp_actRight M).trans
    (rightUnitorOfBalancedProjector_hom_hom M).symm

/-- The left unitor `Q ⊗_Q Y ≅ Y` of the relative tensor product is carried to Mathlib's left
unitor `Bimod.leftUnitorBimod` by the comparison with `Bimod.tensorBimod`. -/
theorem isoTensorBimodOfBalancedProjector_trans_leftUnitorBimod [DaggerFrobeniusBimod N] :
    isoTensorBimodOfBalancedProjector (regular Q) N N.actLeft (dagger N.actLeft) _ _ ≪≫
      leftUnitorBimod N = leftUnitorOfBalancedProjector N := by
  ext
  rw [Iso.trans_hom, comp_hom']
  -- The statement mentions `(regular Q).X`, which is `Q.X` only after unfolding `Bimod.regular`,
  -- so `rw` cannot match the comparison isomorphism here.
  erw [isoTensorBimodOfBalancedProjector_hom_hom]
  rw [Category.assoc, tensorπ_leftUnitorBimod_hom_hom]
  exact (DaggerFrobeniusBimod.dagger_actLeft_comp_actLeft N).trans
    (leftUnitorOfBalancedProjector_hom_hom N).symm

end Unitors

end Bimod
