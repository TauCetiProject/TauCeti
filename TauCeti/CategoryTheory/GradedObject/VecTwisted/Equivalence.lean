/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted
public import TauCeti.CategoryTheory.GradedObject.Twisted.Comap
public import TauCeti.CategoryTheory.GradedObject.Twisted.Equivalence
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Monoidal equivalences of `Vec^ω_G` along group isomorphisms

Let `f : G ≃* G'` be a group isomorphism, `ω'` a normalized three-cocycle on `G'` and `ω` one on
`G`. A normalized two-cochain `u` on `G` relating the pulled back cocycle `f^* ω'`, with value
`ω' (f a) (f b) (f e)` at `(a, b, e)`, to `ω` gives a monoidal equivalence
`Vec^{ω'}_{G'} ≌ Vec^ω_G` (`TauCeti.VecTwisted.equivalenceOfMulEquiv`). Its functor pulls back the
grading along `f`, so that it sends `δ_{f x}` to `δ_x`, and its tensorator multiplies the summand
of bidegree `(i, j)` by `u i j` (`TauCeti.VecTwisted.ι_equivalenceOfMulEquiv_μ_hom`). Its unit
comparison identifies the units in each degree (`TauCeti.VecTwisted.equivalenceOfMulEquiv_ε_hom`).

The equivalence is the composite of two restrictions of monoidal equivalences of cocycle-twisted
graded modules to the full subcategories `Vec^ω_G`: pulling back the grading along `f`
(`TauCeti.VecTwisted.comapEquivalence`, from `TauCeti.TwistedGradedObject.comapEquivalence`), and
the change of cocycle given by `u` (`TauCeti.VecTwisted.gaugeEquivalence`, from
`TauCeti.GradedObject.TwistingCocycle.Gauge.equivalence`). Both preserve the defining conditions
of `Vec^ω_G`, finite support and finite projective components, and these conditions are invariant
under isomorphism (`TauCeti.VecTwisted.objects_isClosedUnderIsomorphisms`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.3.8 and
  Proposition 2.6.1
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G G' : Type u} [CommRing R] [Monoid G] [Monoid G']

section Gauge

variable {c d : GradedObject.TwistingCocycle (Additive G) R}

/-- A change of cocycle `g` from `c` to `d` gives an equivalence `Vec^ω_G ≌ Vec^{ω'}_G` that is the
identity on graded modules and morphisms, with the scalar tensorator of `g`. -/
-- Expose the lift through the full subcategories, which carries the monoidal structure.
@[expose]
def gaugeEquivalence (g : GradedObject.TwistingCocycle.Gauge c d) :
    VecTwisted R G c ≌ VecTwisted R G d :=
  (g.equivalence (ModuleCat.{u} R)).congrFullSubcategory <| by
    ext X
    rw [ObjectProperty.prop_inverseImage_iff,
      GradedObject.TwistingCocycle.Gauge.equivalence_functor]
    exact (objects_iff d _).trans (objects_iff c X).symm

variable (g : GradedObject.TwistingCocycle.Gauge c d)

/-- The functor of `gaugeEquivalence` does not change the underlying graded module. -/
@[simp]
lemma gaugeEquivalence_functor_obj_obj (X : VecTwisted R G c) :
    ((gaugeEquivalence g).functor.obj X).obj = X.obj :=
  (rfl)

/-- The functor of `gaugeEquivalence` does not change the underlying morphism. -/
@[simp]
lemma gaugeEquivalence_functor_map_hom {X Y : VecTwisted R G c} (f : X ⟶ Y) :
    ((gaugeEquivalence g).functor.map f).hom = f.hom :=
  (rfl)

/-- The inverse of `gaugeEquivalence` does not change the underlying graded module. -/
@[simp]
lemma gaugeEquivalence_inverse_obj_obj (X : VecTwisted R G d) :
    ((gaugeEquivalence g).inverse.obj X).obj = X.obj :=
  (rfl)

/-- The inverse of `gaugeEquivalence` does not change the underlying morphism. -/
@[simp]
lemma gaugeEquivalence_inverse_map_hom {X Y : VecTwisted R G d} (f : X ⟶ Y) :
    ((gaugeEquivalence g).inverse.map f).hom = f.hom :=
  (rfl)

variable [DecidableEq G]

/-- The functor of `gaugeEquivalence` is strong monoidal, with the scalar tensorator of `g`. -/
instance : (gaugeEquivalence g).functor.Monoidal :=
  Equivalence.congrFullSubcategoryFunctorMonoidal _ _

/-- The inverse of `gaugeEquivalence` is strong monoidal, as the inverse of a monoidal
equivalence. -/
instance : (gaugeEquivalence g).inverse.Monoidal :=
  (gaugeEquivalence g).inverseMonoidal

/-- `gaugeEquivalence` is a monoidal equivalence. -/
instance : (gaugeEquivalence g).IsMonoidal :=
  inferInstance

/-- The unit comparison of `gaugeEquivalence g` is the identity of the unit. -/
@[simp]
lemma gaugeEquivalence_ε_hom :
    (Functor.LaxMonoidal.ε (gaugeEquivalence g).functor).hom =
      𝟙 (GradedObject.Monoidal.tensorUnit : GradedObject (Additive G) (ModuleCat.{u} R)) := by
  -- `gaugeEquivalence` is the restriction of `Gauge.equivalence` to the full subcategories.
  dsimp only [gaugeEquivalence]
  rw [Equivalence.congrFullSubcategory_ε_hom]
  -- The functor of `Gauge.equivalence` carries the monoidal structure of `Gauge.functor`.
  exact g.functor_ε (ModuleCat.{u} R)

/-- The tensorator of `gaugeEquivalence g` multiplies the summand `X i ⊗ Y j` by `g.u i j`. -/
-- Only the plain form is `simp`: `simp` proves the reassociated form from it.
@[reassoc, simp]
lemma ι_gaugeEquivalence_μ_hom (X Y : VecTwisted R G c) (i j n : Additive G) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj X.obj Y.obj i j n h ≫
        (Functor.LaxMonoidal.μ (gaugeEquivalence g).functor X Y).hom n =
      (g.u i j : R) • GradedObject.Monoidal.ιTensorObj X.obj Y.obj i j n h := by
  -- `gaugeEquivalence` is the restriction of `Gauge.equivalence` to the full subcategories.
  dsimp only [gaugeEquivalence]
  rw [Equivalence.congrFullSubcategory_μ_hom]
  -- The functor of `Gauge.equivalence` carries the monoidal structure of `Gauge.functor`.
  exact CategoryTheory.GradedObject.ι_gaugeFunctor_μ X.obj Y.obj g i j n h

end Gauge

section Comap

variable (f : G ≃* G')
  (c : GradedObject.TwistingCocycle (Additive G') R)

/-- Pulling back the grading along a monoid isomorphism `f : G ≃* G'` is an equivalence
`Vec^ω_{G'} ≌ Vec^{f^* ω}_G`: it sends `X` to the graded module whose component of degree `g` is
the component of `X` of degree `f g`. -/
-- Expose the lift through the full subcategories, which carries the monoidal structure.
@[expose]
def comapEquivalence : VecTwisted R G' c ≌ VecTwisted R G (c.comap f.toAdditive.toAddMonoidHom) :=
  (TwistedGradedObject.comapEquivalence c f.toAdditive (ModuleCat.{u} R)).congrFullSubcategory <| by
    ext X
    rw [ObjectProperty.prop_inverseImage_iff, TwistedGradedObject.comapEquivalence_functor,
      objects_iff, objects_iff]
    refine and_congr ⟨fun h ↦ h.of_injective f.toAdditive.symm.injective fun j hj ↦ ?_,
      fun h ↦ h.of_injective f.toAdditive.injective fun _ hi ↦ hi⟩
      (f.toAdditive.toEquiv.forall_congr_right
        (q := fun g ↦ Module.Finite R (X g) ∧ Module.Projective R (X g)))
    simpa using hj

/-- The functor of `comapEquivalence` reads the component of degree `f g` in degree `g`. -/
@[simp]
lemma comapEquivalence_functor_obj_obj_apply (X : VecTwisted R G' c) (i : Additive G) :
    ((comapEquivalence f c).functor.obj X).obj i = X.obj (f.toAdditive i) :=
  (rfl)

/-- The functor of `comapEquivalence` reads the component of degree `f g` of a morphism in degree
`g`. -/
@[simp]
lemma comapEquivalence_functor_map_hom_apply {X Y : VecTwisted R G' c} (φ : X ⟶ Y)
    (i : Additive G) :
    ((comapEquivalence f c).functor.map φ).hom i = φ.hom (f.toAdditive i) :=
  (rfl)

/-- The inverse of `comapEquivalence` reads the component of degree `f⁻¹ g` in degree `g`. -/
@[simp]
lemma comapEquivalence_inverse_obj_obj_apply
    (X : VecTwisted R G (c.comap f.toAdditive.toAddMonoidHom)) (i : Additive G') :
    ((comapEquivalence f c).inverse.obj X).obj i = X.obj (f.toAdditive.symm i) :=
  (rfl)

/-- The inverse of `comapEquivalence` reads the component of degree `f⁻¹ g` of a morphism in
degree `g`. -/
@[simp]
lemma comapEquivalence_inverse_map_hom_apply
    {X Y : VecTwisted R G (c.comap f.toAdditive.toAddMonoidHom)} (φ : X ⟶ Y) (i : Additive G') :
    ((comapEquivalence f c).inverse.map φ).hom i = φ.hom (f.toAdditive.symm i) :=
  (rfl)

variable [DecidableEq G] [DecidableEq G']

/-- The functor of `comapEquivalence` is strong monoidal: its tensorator identifies the summand
`X (f i) ⊗ Y (f j)` of both sides. -/
instance : (comapEquivalence f c).functor.Monoidal :=
  Equivalence.congrFullSubcategoryFunctorMonoidal _ _

/-- The inverse of `comapEquivalence` is strong monoidal, as the inverse of a monoidal
equivalence. -/
instance : (comapEquivalence f c).inverse.Monoidal :=
  (comapEquivalence f c).inverseMonoidal

/-- `comapEquivalence` is a monoidal equivalence. -/
instance : (comapEquivalence f c).IsMonoidal :=
  inferInstance

/-- The unit comparison of `comapEquivalence f c` is `comapTensorUnitIso`, identifying the unit
in each degree. -/
@[simp]
lemma comapEquivalence_ε_hom :
    (Functor.LaxMonoidal.ε (comapEquivalence f c).functor).hom =
      (GradedObject.Monoidal.comapTensorUnitIso (C := ModuleCat.{u} R) f.toAdditive).hom := by
  -- `comapEquivalence` is the restriction of `TwistedGradedObject.comapEquivalence` to the full
  -- subcategories.
  dsimp only [comapEquivalence]
  rw [Equivalence.congrFullSubcategory_ε_hom]
  -- The functor of `TwistedGradedObject.comapEquivalence` carries the monoidal structure of
  -- `TwistedGradedObject.comap`.
  exact TwistedGradedObject.comap_ε

/-- The tensorator of `comapEquivalence f c` identifies the summand `X (f i) ⊗ Y (f j)` of the
pulled back tensor product with the summand of bidegree `(f i, f j)` of `X ⊗ Y`. -/
@[reassoc (attr := simp)]
lemma ι_comapEquivalence_μ_hom (X Y : VecTwisted R G' c) (i j n : Additive G) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj ((comapEquivalence f c).functor.obj X).obj
        ((comapEquivalence f c).functor.obj Y).obj i j n h ≫
        (Functor.LaxMonoidal.μ (comapEquivalence f c).functor X Y).hom n =
      GradedObject.Monoidal.ιTensorObj X.obj Y.obj (f.toAdditive i) (f.toAdditive j)
        (f.toAdditive n) (by rw [← h, map_add]) := by
  -- `comapEquivalence` is the restriction of `TwistedGradedObject.comapEquivalence` to the full
  -- subcategories.
  dsimp only [comapEquivalence]
  rw [Equivalence.congrFullSubcategory_μ_hom]
  -- The functor of `TwistedGradedObject.comapEquivalence` carries the monoidal structure of
  -- `TwistedGradedObject.comap`.
  exact TwistedGradedObject.ι_comap_μ X.obj Y.obj i j n h

/-- The functor of `comapEquivalence` sends `δ_{f x}` to `δ_x`. -/
def comapEquivalenceFunctorObjDeltaIso (x : G) :
    (comapEquivalence f c).functor.obj (delta (f x)) ≅ delta x :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun i ↦ eqToIso (by
    simp [delta_obj, CategoryTheory.GradedObject.single, ← Additive.toMul.eq_symm_apply]))

/-- In each degree, `comapEquivalenceFunctorObjDeltaIso` is an identification of modules. -/
@[simp]
lemma comapEquivalenceFunctorObjDeltaIso_hom_hom_apply (x : G) (i : Additive G) :
    (comapEquivalenceFunctorObjDeltaIso f c x).hom.hom i = eqToHom (by
      simp [delta_obj, CategoryTheory.GradedObject.single, ← Additive.toMul.eq_symm_apply]) :=
  (rfl)

/-- In each degree, the inverse of `comapEquivalenceFunctorObjDeltaIso` is an identification of
modules. -/
@[simp]
lemma comapEquivalenceFunctorObjDeltaIso_inv_hom_apply (x : G) (i : Additive G) :
    (comapEquivalenceFunctorObjDeltaIso f c x).inv.hom i = eqToHom (by
      simp [delta_obj, CategoryTheory.GradedObject.single, ← Additive.toMul.eq_symm_apply]) :=
  (rfl)

end Comap

section MulEquiv

variable (f : G ≃* G') {c : GradedObject.TwistingCocycle (Additive G) R}
  {c' : GradedObject.TwistingCocycle (Additive G') R}
  (g : GradedObject.TwistingCocycle.Gauge (c'.comap f.toAdditive.toAddMonoidHom) c)

/-- A monoid isomorphism `f : G ≃* G'`, such as a group isomorphism, together with a normalized
two-cochain `g` trivializing the difference between the pulled back cocycle `f^* ω'` and `ω`
gives a monoidal equivalence `Vec^{ω'}_{G'} ≌ Vec^ω_G`. It pulls back the grading along `f`, so
that it sends `δ_{f x}` to `δ_x` (`equivalenceOfMulEquivFunctorObjDeltaIso`), and its tensorator
multiplies the summand of bidegree `(i, j)` by `g.u i j` (`ι_equivalenceOfMulEquiv_μ_hom`). -/
-- Expose the composite, which carries the monoidal structure.
@[expose]
def equivalenceOfMulEquiv : VecTwisted R G' c' ≌ VecTwisted R G c :=
  (comapEquivalence f c').trans (gaugeEquivalence g)

/-- The functor of `equivalenceOfMulEquiv` reads the component of degree `f x` in degree `x`. -/
@[simp]
lemma equivalenceOfMulEquiv_functor_obj_obj_apply (X : VecTwisted R G' c') (i : Additive G) :
    ((equivalenceOfMulEquiv f g).functor.obj X).obj i = X.obj (f.toAdditive i) :=
  (rfl)

/-- The functor of `equivalenceOfMulEquiv` reads the component of degree `f x` of a morphism in
degree `x`. -/
@[simp]
lemma equivalenceOfMulEquiv_functor_map_hom_apply {X Y : VecTwisted R G' c'} (φ : X ⟶ Y)
    (i : Additive G) :
    ((equivalenceOfMulEquiv f g).functor.map φ).hom i = φ.hom (f.toAdditive i) :=
  (rfl)

/-- The inverse of `equivalenceOfMulEquiv` reads the component of degree `f⁻¹ x` in degree `x`. -/
@[simp]
lemma equivalenceOfMulEquiv_inverse_obj_obj_apply (X : VecTwisted R G c) (i : Additive G') :
    ((equivalenceOfMulEquiv f g).inverse.obj X).obj i = X.obj (f.toAdditive.symm i) :=
  (rfl)

/-- The inverse of `equivalenceOfMulEquiv` reads the component of degree `f⁻¹ x` of a morphism
in degree `x`. -/
@[simp]
lemma equivalenceOfMulEquiv_inverse_map_hom_apply {X Y : VecTwisted R G c} (φ : X ⟶ Y)
    (i : Additive G') :
    ((equivalenceOfMulEquiv f g).inverse.map φ).hom i = φ.hom (f.toAdditive.symm i) :=
  (rfl)

variable [DecidableEq G] [DecidableEq G']

/-- The functor of `equivalenceOfMulEquiv` is strong monoidal. -/
instance : (equivalenceOfMulEquiv f g).functor.Monoidal :=
  inferInstanceAs ((comapEquivalence f c').trans (gaugeEquivalence g)).functor.Monoidal

/-- The inverse of `equivalenceOfMulEquiv` is strong monoidal, as the inverse of a monoidal
equivalence. -/
instance : (equivalenceOfMulEquiv f g).inverse.Monoidal :=
  (equivalenceOfMulEquiv f g).inverseMonoidal

/-- `equivalenceOfMulEquiv` is a monoidal equivalence. -/
instance : (equivalenceOfMulEquiv f g).IsMonoidal :=
  inferInstance

/-- The unit comparison of `equivalenceOfMulEquiv f g` is `comapTensorUnitIso`, identifying the
unit in each degree. -/
@[simp]
lemma equivalenceOfMulEquiv_ε_hom :
    (Functor.LaxMonoidal.ε (equivalenceOfMulEquiv f g).functor).hom =
      (GradedObject.Monoidal.comapTensorUnitIso (C := ModuleCat.{u} R) f.toAdditive).hom := by
  -- The functor of `equivalenceOfMulEquiv` is the composite of those of `comapEquivalence` and
  -- `gaugeEquivalence`.
  have hε : (Functor.LaxMonoidal.ε (equivalenceOfMulEquiv f g).functor).hom =
      (Functor.LaxMonoidal.ε (gaugeEquivalence g).functor).hom ≫
        ((gaugeEquivalence g).functor.map
          (Functor.LaxMonoidal.ε (comapEquivalence f c').functor)).hom :=
    congrArg (·.hom)
      (Functor.LaxMonoidal.comp_ε (comapEquivalence f c').functor (gaugeEquivalence g).functor)
  rw [hε, gaugeEquivalence_ε_hom, gaugeEquivalence_functor_map_hom, comapEquivalence_ε_hom]
  exact Category.id_comp _

/-- The tensorator of `equivalenceOfMulEquiv f g` sends the summand `X (f i) ⊗ Y (f j)` of the
pulled back tensor product to `g.u i j` times the summand of bidegree `(f i, f j)` of `X ⊗ Y`. -/
@[reassoc (attr := simp)]
lemma ι_equivalenceOfMulEquiv_μ_hom (X Y : VecTwisted R G' c') (i j n : Additive G)
    (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj ((equivalenceOfMulEquiv f g).functor.obj X).obj
        ((equivalenceOfMulEquiv f g).functor.obj Y).obj i j n h ≫
        (Functor.LaxMonoidal.μ (equivalenceOfMulEquiv f g).functor X Y).hom n =
      (g.u i j : R) • GradedObject.Monoidal.ιTensorObj X.obj Y.obj (f.toAdditive i)
        (f.toAdditive j) (f.toAdditive n) (by rw [← h, map_add]) := by
  -- The functor of `equivalenceOfMulEquiv` is the composite of those of `comapEquivalence` and
  -- `gaugeEquivalence`.
  let F := (comapEquivalence f c').functor
  have hμ : (Functor.LaxMonoidal.μ (equivalenceOfMulEquiv f g).functor X Y).hom n =
      (Functor.LaxMonoidal.μ (gaugeEquivalence g).functor (F.obj X) (F.obj Y)).hom n ≫
        ((gaugeEquivalence g).functor.map (Functor.LaxMonoidal.μ F X Y)).hom n :=
    congrArg (·.hom n) (Functor.LaxMonoidal.comp_μ F (gaugeEquivalence g).functor X Y)
  rw [hμ, gaugeEquivalence_functor_map_hom]
  -- The summands of the composite are those of `comapEquivalence`, as `gaugeEquivalence` does not
  -- change graded modules.
  refine (ι_gaugeEquivalence_μ_hom_assoc g (F.obj X) (F.obj Y) i j n h
    ((Functor.LaxMonoidal.μ F X Y).hom n)).trans ?_
  exact (Linear.smul_comp _ _ _ _ _ _).trans
    (congrArg _ (ι_comapEquivalence_μ_hom f c' X Y i j n h))

/-- The functor of `equivalenceOfMulEquiv` sends `δ_{f x}` to `δ_x`. -/
def equivalenceOfMulEquivFunctorObjDeltaIso (x : G) :
    (equivalenceOfMulEquiv f g).functor.obj (delta (f x)) ≅ delta x :=
  ObjectProperty.isoMk _ (CategoryTheory.GradedObject.isoMk _ _ fun i ↦ eqToIso (by
    simp [delta_obj, CategoryTheory.GradedObject.single, ← Additive.toMul.eq_symm_apply]))

/-- In each degree, `equivalenceOfMulEquivFunctorObjDeltaIso` is an identification of modules. -/
@[simp]
lemma equivalenceOfMulEquivFunctorObjDeltaIso_hom_hom_apply (x : G) (i : Additive G) :
    (equivalenceOfMulEquivFunctorObjDeltaIso f g x).hom.hom i = eqToHom (by
      simp [delta_obj, CategoryTheory.GradedObject.single, ← Additive.toMul.eq_symm_apply]) :=
  (rfl)

/-- In each degree, the inverse of `equivalenceOfMulEquivFunctorObjDeltaIso` is an identification
of modules. -/
@[simp]
lemma equivalenceOfMulEquivFunctorObjDeltaIso_inv_hom_apply (x : G) (i : Additive G) :
    (equivalenceOfMulEquivFunctorObjDeltaIso f g x).inv.hom i = eqToHom (by
      simp [delta_obj, CategoryTheory.GradedObject.single, ← Additive.toMul.eq_symm_apply]) :=
  (rfl)

end MulEquiv

end TauCeti.VecTwisted
