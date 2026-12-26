/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points

/-!
# Fibre products of descent data

Let `p : S' ⟶ S` be a morphism in a category with pullbacks. The fibre product `X ×_{S'} Y` of
two objects over `S'` is their product `X ⊗ Y` in the cartesian monoidal category `Over S'`.
Descent data `D` on `X` and `E` on `Y` relative to `p` induce a descent datum `D.tensor E` on
`X ⊗ Y`, on which a point `s` of `S'` acts diagonally: `s · (x, y) = (s · x, s · y)`
(`TauCeti.DescentDatum.tensor_smul_fst`, `TauCeti.DescentDatum.tensor_smul_snd`). Morphisms of
descent data induce morphisms of their fibre products (`TauCeti.DescentDatum.Hom.tensor`).

For objects `X` and `Y` over `S`, the canonical comparison `X' ⊗ Y' ⟶ (X ⊗ Y)'` of base changes
along `p` (the tensorator of the monoidal functor `Over.pullback p`) is an isomorphism of descent
data from the fibre product of the canonical descent data to the canonical descent datum of
`X ⊗ Y` (`TauCeti.DescentDatum.baseChangeTensorHom`).

This is what is needed to say that a morphism `X ⊗ Y ⟶ Z` over `S'`, such as the action morphism
of a group object on `X` or the multiplication of a group object, is compatible with given descent
data: it is a morphism of descent data out of `D.tensor E`.

## Main definitions

* `TauCeti.DescentDatum.tensor`: the descent datum on `X ⊗ Y` induced by descent data on `X` and
  `Y`.
* `TauCeti.DescentDatum.Hom.tensor`: the morphism of fibre products of descent data induced by two
  morphisms of descent data.
* `TauCeti.DescentDatum.baseChangeTensorHom`: the comparison of canonical descent data, an
  isomorphism (`TauCeti.DescentDatum.isIso_baseChangeTensorHom_hom`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.DescentDatum

attribute [local instance] Over.cartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} {p : S' ⟶ S}
  {X Y : Over S'}

section Tensor

variable (D : DescentDatum p X) (E : DescentDatum p Y)

/-- A point `e` of `X ⊗ Y` and its first coordinate have the same image in `S`. -/
private theorem comp_fst_hom_comp {Z : C} {s : Z ⟶ S'} {e : Z ⟶ (X ⊗ Y).left}
    (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) :
    s ≫ p = (e ≫ pullback.fst X.hom Y.hom) ≫ X.hom ≫ p := by
  simpa using h

/-- A point `e` of `X ⊗ Y` and its second coordinate have the same image in `S`. -/
private theorem comp_snd_hom_comp {Z : C} {s : Z ⟶ S'} {e : Z ⟶ (X ⊗ Y).left}
    (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) :
    s ≫ p = (e ≫ pullback.snd X.hom Y.hom) ≫ Y.hom ≫ p := by
  rw [h, Over.tensorObj_hom]
  simp only [Category.assoc, pullback.condition_assoc]

/-- The diagonal action on a point `e = (x, y)` of `X ⊗ Y`: the point `(s · x, s · y)`. -/
private noncomputable def tensorSMul {Z : C} (s : Z ⟶ S') (e : Z ⟶ (X ⊗ Y).left)
    (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) : Z ⟶ (X ⊗ Y).left :=
  pullback.lift (D.smul s _ (comp_fst_hom_comp h)) (E.smul s _ (comp_snd_hom_comp h)) (by simp)

/-- The diagonal action is natural in the source of the points. -/
private theorem comp_tensorSMul {Z Z' : C} (f : Z' ⟶ Z) {s : Z ⟶ S'} {e : Z ⟶ (X ⊗ Y).left}
    (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) :
    f ≫ tensorSMul D E s e h =
      tensorSMul D E (f ≫ s) (f ≫ e) (by simp only [Category.assoc, h]) := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [tensorSMul, Category.assoc, pullback.lift_fst, pullback.lift_snd, comp_smul]

/-- The action space of the fibre product descent datum maps to `X ⊗ Y` diagonally. -/
private noncomputable def tensorAct : pullback p ((X ⊗ Y).hom ≫ p) ⟶ (X ⊗ Y).left :=
  tensorSMul D E (pullback.fst _ _) (pullback.snd _ _) pullback.condition

/-- The first coordinate of the diagonal action on the universal point. -/
@[reassoc]
private theorem tensorAct_fst :
    tensorAct D E ≫ pullback.fst X.hom Y.hom =
      D.smul (pullback.fst _ _) (pullback.snd p ((X ⊗ Y).hom ≫ p) ≫ pullback.fst X.hom Y.hom)
        (comp_fst_hom_comp pullback.condition) :=
  pullback.lift_fst _ _ _

/-- The second coordinate of the diagonal action on the universal point. -/
@[reassoc]
private theorem tensorAct_snd :
    tensorAct D E ≫ pullback.snd X.hom Y.hom =
      E.smul (pullback.fst _ _) (pullback.snd p ((X ⊗ Y).hom ≫ p) ≫ pullback.snd X.hom Y.hom)
        (comp_snd_hom_comp pullback.condition) :=
  pullback.lift_snd _ _ _

/-- The diagonal action on the action space, evaluated at a point. -/
private theorem lift_tensorAct {Z : C} {s : Z ⟶ S'} {e : Z ⟶ (X ⊗ Y).left}
    (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) :
    pullback.lift s e h ≫ tensorAct D E = tensorSMul D E s e h := by
  rw [tensorAct, comp_tensorSMul]
  simp only [pullback.lift_fst, pullback.lift_snd]

/-- The **fibre product of descent data**: descent data `D` on `X` and `E` on `Y` relative to `p`
induce a descent datum on `X ⊗ Y = X ×_{S'} Y`, on which a point `s` of `S'` acts diagonally,
`s · (x, y) = (s · x, s · y)`. -/
noncomputable def tensor : DescentDatum p (X ⊗ Y) where
  act := tensorAct D E
  act_hom := by simp [tensorAct, tensorSMul]
  lift_act := by
    rw [lift_tensorAct]
    refine pullback.hom_ext ?_ ?_
    · simp [tensorSMul]
    · simpa [tensorSMul] using E.smul_eq_self (e := pullback.snd X.hom Y.hom)
        (by simp [pullback.condition])
  act_assoc := by
    rw [lift_tensorAct, lift_tensorAct]
    refine pullback.hom_ext ?_ ?_
    · simp only [tensorSMul, pullback.lift_fst]
      rw [D.smul_congr rfl (by rw [Category.assoc, tensorAct_fst, comp_smul]), smul_smul]
      simp only [Category.assoc]
    · simp only [tensorSMul, pullback.lift_snd]
      rw [E.smul_congr rfl (by rw [Category.assoc, tensorAct_snd, comp_smul]), smul_smul]
      simp only [Category.assoc]

/-- The action of the fibre product descent datum is the diagonal action. -/
private theorem tensor_act : (D.tensor E).act = tensorAct D E :=
  (rfl)

variable {Z : C} {s : Z ⟶ S'} {e : Z ⟶ (X ⊗ Y).left}

/-- On the fibre product descent datum, a point `s` of `S'` acts on the first coordinate by
`D`. -/
@[reassoc (attr := simp)]
theorem tensor_smul_fst (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) :
    (D.tensor E).smul s e h ≫ pullback.fst X.hom Y.hom =
      D.smul s (e ≫ pullback.fst X.hom Y.hom) (by simpa using h) := by
  rw [smul_def, tensor_act, lift_tensorAct, tensorSMul, pullback.lift_fst]

/-- On the fibre product descent datum, a point `s` of `S'` acts on the second coordinate by
`E`. -/
@[reassoc (attr := simp)]
theorem tensor_smul_snd (h : s ≫ p = e ≫ (X ⊗ Y).hom ≫ p) :
    (D.tensor E).smul s e h ≫ pullback.snd X.hom Y.hom =
      E.smul s (e ≫ pullback.snd X.hom Y.hom)
        (by rw [h, Over.tensorObj_hom]; simp only [Category.assoc, pullback.condition_assoc]) := by
  rw [smul_def, tensor_act, lift_tensorAct, tensorSMul, pullback.lift_snd]

end Tensor

section HomTensor

variable {X' Y' : Over S'} {D : DescentDatum p X} {E : DescentDatum p Y}
  {D' : DescentDatum p X'} {E' : DescentDatum p Y'}

/-- The **fibre product of morphisms of descent data**: morphisms `f : D ⟶ D'` and `g : E ⟶ E'`
of descent data induce a morphism `D.tensor E ⟶ D'.tensor E'` with underlying morphism
`f ⊗ g`. -/
noncomputable def Hom.tensor (f : Hom D D') (g : Hom E E') : Hom (D.tensor E) (D'.tensor E') where
  hom := f.hom ⊗ₘ g.hom
  map_act := by
    have h₁ : (f.hom ⊗ₘ g.hom).left ≫ pullback.fst X'.hom Y'.hom =
        pullback.fst X.hom Y.hom ≫ f.hom.left :=
      Over.tensorHom_left_fst X'.hom Y'.hom f.hom g.hom
    have h₂ : (f.hom ⊗ₘ g.hom).left ≫ pullback.snd X'.hom Y'.hom =
        pullback.snd X.hom Y.hom ≫ g.hom.left :=
      Over.tensorHom_left_snd X'.hom Y'.hom f.hom g.hom
    rw [act_eq_smul, act_eq_smul, comp_smul]
    refine pullback.hom_ext ?_ ?_
    · rw [tensor_smul_fst]
      simp only [Category.assoc]
      rw [h₁, tensor_smul_fst_assoc, Hom.smul_comp]
      refine D'.smul_congr ?_ ?_ _
      · simp
      · simp [h₁]
    · rw [tensor_smul_snd]
      simp only [Category.assoc]
      rw [h₂, tensor_smul_snd_assoc, Hom.smul_comp]
      refine E'.smul_congr ?_ ?_ _
      · simp
      · simp [h₂]

/-- The underlying morphism of the fibre product of morphisms of descent data. -/
@[simp]
theorem Hom.tensor_hom (f : Hom D D') (g : Hom E E') : (f.tensor g).hom = f.hom ⊗ₘ g.hom :=
  (rfl)

/-- The fibre product of identity morphisms of descent data is the identity. -/
@[simp]
theorem Hom.tensor_id (D : DescentDatum p X) (E : DescentDatum p Y) :
    (Hom.id D).tensor (Hom.id E) = Hom.id (D.tensor E) :=
  Hom.ext (by simp)

/-- The fibre product of morphisms of descent data preserves composition. -/
@[simp]
theorem Hom.tensor_comp {X'' Y'' : Over S'} {D'' : DescentDatum p X''} {E'' : DescentDatum p Y''}
    (f : Hom D D') (f' : Hom D' D'') (g : Hom E E') (g' : Hom E' E'') :
    (f'.comp f).tensor (g'.comp g) = (f'.tensor g').comp (f.tensor g) :=
  Hom.ext (by simp)

end HomTensor

section BaseChange

variable (p) in
/-- The **comparison of canonical descent data on a fibre product**: for `X` and `Y` over `S`,
the canonical comparison `(X ×_S S') ⊗ (Y ×_S S') ⟶ (X ⊗ Y) ×_S S'` (the tensorator of
`Over.pullback p`) is a morphism of descent data from the fibre product of the canonical descent
data to the canonical descent datum. It is an isomorphism
(`TauCeti.DescentDatum.isIso_baseChangeTensorHom_hom`). -/
noncomputable def baseChangeTensorHom (X Y : Over S) :
    Hom ((baseChange p X).tensor (baseChange p Y)) (baseChange p (X ⊗ Y)) :=
  Hom.toBaseChange _ (Functor.LaxMonoidal.μ (Over.pullback p) X Y) <| by
    rw [act_eq_smul]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst]
      simp only [Category.assoc]
      rw [Over.μ_pullback_left_fst_fst, tensor_smul_fst_assoc, baseChange_smul_fst,
        Category.assoc]
    · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd]
      simp only [Category.assoc]
      rw [Over.μ_pullback_left_fst_snd, tensor_smul_snd_assoc, baseChange_smul_fst,
        Category.assoc]

variable (p) in
/-- The underlying morphism of `baseChangeTensorHom` is the tensorator of `Over.pullback p`. -/
@[simp]
theorem baseChangeTensorHom_hom (X Y : Over S) :
    (baseChangeTensorHom p X Y).hom = Functor.LaxMonoidal.μ (Over.pullback p) X Y :=
  Hom.toBaseChange_hom _ _ _

/-- The comparison of canonical descent data on a fibre product is an isomorphism. -/
instance isIso_baseChangeTensorHom_hom (X Y : Over S) : IsIso (baseChangeTensorHom p X Y).hom := by
  rw [baseChangeTensorHom_hom]
  infer_instance

variable (p) in
/-- The comparison of canonical descent data on a fibre product is natural: it intertwines the
fibre product of the base changes of `u` and `v` with the base change of `u ⊗ v`. -/
theorem baseChangeTensorHom_naturality {X X' Y Y' : Over S} (u : X ⟶ X') (v : Y ⟶ Y') :
    (baseChangeTensorHom p X' Y').comp ((baseChangeHom p u).tensor (baseChangeHom p v)) =
      (baseChangeHom p (u ⊗ₘ v)).comp (baseChangeTensorHom p X Y) :=
  Hom.ext (by simp)

end BaseChange

end TauCeti.DescentDatum
