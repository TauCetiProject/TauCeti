/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded.Sign
public import TauCeti.Algebra.TemperleyLieb.Category.ParityTwist
import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful

/-!
# The determinant-graded Temperley–Lieb category at `-δ` is the parity twist of the one at `δ`

The number of strands modulo `2` is a grading of the determinant-graded Temperley–Lieb category
`TLDetCat R δ`, and `TauCeti.TLDetCat.parityTwist R δ` is the twist of its associator by the
3-cocycle `(-1) ^ (n * m * k)`. For `δ + δ' = 0` the sign functor, which is the identity on objects
and multiplies each diagram by its sign, is a monoidal functor from `TLDetCat R δ` to the twist of
`TLDetCat R δ'` (`TauCeti.TLDetCat.signTwistFunctorOfAddEqZero`). It is part of a monoidal
equivalence `TauCeti.TLDetCat.signTwistEquivalenceOfAddEqZero`, over every commutative ring.

The functors that forget the power of the determinant are monoidal between the twisted categories
and carry this functor to `TauCeti.TLCat.signTwistFunctorOfAddEqZero`
(`TauCeti.TLDetCat.signTwistFunctorOfAddEqZeroCompForgetIso`). As they are faithful, the coherence
conditions here follow from those for `TLCat`.

## Main declarations

* `TauCeti.TLDetCat.parityTwist`: the twist of the associator by `(-1) ^ (n * m * k)`.
* `TauCeti.TLDetCat.signTwistFunctorOfAddEqZero`: the sign functor with values in the twisted
  category, with its monoidal and linear structure.
* `TauCeti.TLDetCat.signTwistEquivalenceOfAddEqZero`: the monoidal equivalence it gives.
* `TauCeti.TLDetCat.parityTwist_eq_ofInvolution`: when `2` is invertible, `parityTwist` is the twist
  by the involution `TauCeti.TLDetCat.parity`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.3.8, for
  the categories `Vec_G^ω` of graded vector spaces with associator given by a 3-cocycle `ω`.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.TLDetCat

universe u

variable {R : Type u} [CommRing R] {δ δ' : R}

variable (R δ) in
/-- The twist of the associator of the determinant-graded Temperley–Lieb category by the sign
`(-1) ^ (n * m * k)` on `(n, a) ⊗ (m, b) ⊗ (k, c)`. -/
noncomputable def parityTwist : AssociatorTwist (TLDetCat R δ) where
  app X Y Z := ObjectProperty.isoMk _ (HomogeneousObject.isoMk
    ((TLCat.parityTwist R δ).app X.obj.obj Y.obj.obj Z.obj.obj) rfl)
  -- The functor `forget R δ` is faithful, and its monoidal structure consists of identities.
  naturality f g h := (forget R δ).map_injective <| by
    exact (TLCat.parityTwist R δ).naturality f.hom.hom g.hom.hom h.hom.hom
  pentagon W X Y Z := (forget R δ).map_injective <| by
    exact (TLCat.parityTwist R δ).pentagon W.obj.obj X.obj.obj Y.obj.obj Z.obj.obj
  app_unit X Y := (forget R δ).map_injective <| by
    exact (TLCat.parityTwist R δ).app_unit X.obj.obj Y.obj.obj

@[simp]
theorem parityTwist_app_hom (X Y Z : TLDetCat R δ) :
    ((parityTwist R δ).app X Y Z).hom =
      ((-1) ^ (X.strands * Y.strands * Z.strands) : ℤˣ) • 𝟙 (X ⊗ Y ⊗ Z) :=
  -- `forget R δ` sends both sides to those of the equation in `TLCat R δ`, by definition.
  (forget R δ).map_injective (TLCat.parityTwist_app_hom X.obj.obj Y.obj.obj Z.obj.obj)

@[simp]
theorem parityTwist_app_inv (X Y Z : TLDetCat R δ) :
    ((parityTwist R δ).app X Y Z).inv =
      ((-1) ^ (X.strands * Y.strands * Z.strands) : ℤˣ) • 𝟙 (X ⊗ Y ⊗ Z) :=
  -- `forget R δ` sends both sides to those of the equation in `TLCat R δ`, by definition.
  (forget R δ).map_injective (TLCat.parityTwist_app_inv X.obj.obj Y.obj.obj Z.obj.obj)

/-- The forgetful functor is monoidal from the parity twist of the determinant-graded category to
that of the Temperley–Lieb category, with identity structure morphisms. -/
@[no_expose]
noncomputable instance : (AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ)
    (forget R δ)).Monoidal :=
  Functor.monoidalMapTwisted _ fun X Y Z => by
    have hμ (X Y : TLDetCat R δ) : μ (forget R δ) X Y = 𝟙 _ := by simp
    rw [hμ, hμ, whiskerLeft_id]
    -- The remaining composites are with identities of `TLCat R δ`.
    exact ((congrArg (_ ≫ ·) (Category.comp_id (obj := TLCat R δ) _)).trans
      (Category.comp_id (obj := TLCat R δ) _)).trans
        ((Category.id_comp (obj := TLCat R δ) _).trans (Category.id_comp (obj := TLCat R δ) _)).symm

@[simp]
theorem mapTwisted_forget_ε :
    ε (AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ) (forget R δ)) =
      𝟙 (𝟙_ (TLCat.parityTwist R δ).Twisted) :=
  (Functor.monoidalMapTwisted_ε (forget R δ) _).trans (by simp : ε (forget R δ) = 𝟙 _)

@[simp]
theorem mapTwisted_forget_μ (X Y : (parityTwist R δ).Twisted) :
    μ (AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ) (forget R δ)) X Y =
      𝟙 ((AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ) (forget R δ)).obj
        (X ⊗ Y)) :=
  (Functor.monoidalMapTwisted_μ (forget R δ) _ _ _).trans
    (by simp : μ (forget R δ) ((parityTwist R δ).ofTwisted.obj X)
      ((parityTwist R δ).ofTwisted.obj Y) = 𝟙 _)

@[simp]
theorem mapTwisted_forget_η :
    η (AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ) (forget R δ)) =
      𝟙 (𝟙_ (TLCat.parityTwist R δ).Twisted) :=
  (Functor.monoidalMapTwisted_η (forget R δ) _).trans (by simp : η (forget R δ) = 𝟙 _)

@[simp]
theorem mapTwisted_forget_δ (X Y : (parityTwist R δ).Twisted) :
    Functor.OplaxMonoidal.δ
        (AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ) (forget R δ)) X Y =
      𝟙 ((AssociatorTwist.mapTwisted (parityTwist R δ) (TLCat.parityTwist R δ) (forget R δ)).obj
        (X ⊗ Y)) :=
  (Functor.monoidalMapTwisted_δ (forget R δ) _ _ _).trans
    (by simp : Functor.OplaxMonoidal.δ (forget R δ) ((parityTwist R δ).ofTwisted.obj X)
      ((parityTwist R δ).ofTwisted.obj Y) = 𝟙 _)

/-! ### The monoidal equivalence -/

variable (h : δ + δ' = 0)

/-- **The sign functor into the parity twist**: the functor from the determinant-graded
Temperley–Lieb category at `δ` to the twist of the one at `δ'` by `(-1) ^ (n * m * k)`, for
`δ + δ' = 0`, which is the identity on objects and multiplies each diagram by its sign. It is
monoidal.

The definition is exposed because the statements about its structure morphisms use that it is the
identity on objects. -/
@[expose]
noncomputable def signTwistFunctorOfAddEqZero : TLDetCat R δ ⥤ (parityTwist R δ').Twisted :=
  signFunctorOfAddEqZero h ⋙ (parityTwist R δ').toTwisted

@[simp]
theorem ofTwisted_obj_signTwistFunctorOfAddEqZero_obj (X : TLDetCat R δ) :
    (parityTwist R δ').ofTwisted.obj ((signTwistFunctorOfAddEqZero h).obj X) =
      (signFunctorOfAddEqZero h).obj X := (rfl)

/-- The sign functor, seen in the untwisted category. In particular each cup goes to the cup and
each cap to its negative: `signFunctorOfAddEqZero_map_cup`, `signFunctorOfAddEqZero_map_cap`. -/
@[simp]
theorem ofTwisted_map_signTwistFunctorOfAddEqZero_map {X Y : TLDetCat R δ} (f : X ⟶ Y) :
    (parityTwist R δ').ofTwisted.map ((signTwistFunctorOfAddEqZero h).map f) =
      (signFunctorOfAddEqZero h).map f := (rfl)

/-- The sign functors into the twists commute with the functors that forget the power of the
determinant. The isomorphism is monoidal, and its components are identities. -/
noncomputable def signTwistFunctorOfAddEqZeroCompForgetIso :
    signTwistFunctorOfAddEqZero h ⋙ AssociatorTwist.mapTwisted (parityTwist R δ')
        (TLCat.parityTwist R δ') (forget R δ') ≅
      forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h :=
  Iso.refl _

@[simp]
theorem signTwistFunctorOfAddEqZeroCompForgetIso_hom_app (X : TLDetCat R δ) :
    (signTwistFunctorOfAddEqZeroCompForgetIso h).hom.app X =
      𝟙 ((TLCat.signTwistFunctorOfAddEqZero h).obj ((forget R δ).obj X)) := (rfl)

@[simp]
theorem signTwistFunctorOfAddEqZeroCompForgetIso_inv_app (X : TLDetCat R δ) :
    (signTwistFunctorOfAddEqZeroCompForgetIso h).inv.app X =
      𝟙 ((TLCat.signTwistFunctorOfAddEqZero h).obj ((forget R δ).obj X)) := (rfl)

/-- Multiplication by the sign `TLDiagram.tensorSign n k = (-1) ^ (n * k.choose 2)` on
`(n, a) ⊗ (k, b)`. -/
private noncomputable def tensorSignIso (X Y : TLDetCat R δ) : X ⊗ Y ≅ X ⊗ Y :=
  TLDiagram.tensorSign X.strands Y.strands • Iso.refl (X ⊗ Y)

private theorem tensorSignIso_inv (X Y : TLDetCat R δ) :
    (tensorSignIso X Y).inv = TLDiagram.tensorSign X.strands Y.strands • 𝟙 (X ⊗ Y) := by
  rw [tensorSignIso, Preadditive.smul_iso_inv, Int.units_inv_eq_self, Iso.refl_inv]

private theorem unit_comp :
    ε (AssociatorTwist.mapTwisted (parityTwist R δ') (TLCat.parityTwist R δ') (forget R δ')) ≫
      (AssociatorTwist.mapTwisted (parityTwist R δ') (TLCat.parityTwist R δ')
        (forget R δ')).map ((parityTwist R δ').toTwisted.mapIso
          (Iso.refl (𝟙_ (TLDetCat R δ')))).hom ≫
        (signTwistFunctorOfAddEqZeroCompForgetIso h).hom.app (𝟙_ (TLDetCat R δ)) =
      ε (forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h) := by
  have hε : ε (forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h) =
      ε (TLCat.signTwistFunctorOfAddEqZero h) := by
    rw [comp_ε, show ε (forget R δ) = 𝟙 _ by simp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  -- Both sides are the identity of the unit object of `TLCat R δ'`.
  refine Eq.trans ?_ (hε.trans (TLCat.signTwistFunctorOfAddEqZero_ε h)).symm
  refine (congrArg₂ (· ≫ ·) ((Functor.monoidalMapTwisted_ε (forget R δ') _).trans
    (by simp : ε (forget R δ') = 𝟙 _))
      ((Category.comp_id _).trans ((forget R δ').map_id _))).trans ?_
  exact Category.comp_id (obj := TLCat R δ') _

private theorem tensor_comp (X Y : TLDetCat R δ) :
    μ (AssociatorTwist.mapTwisted (parityTwist R δ') (TLCat.parityTwist R δ') (forget R δ'))
        ((signTwistFunctorOfAddEqZero h).obj X) ((signTwistFunctorOfAddEqZero h).obj Y) ≫
      (AssociatorTwist.mapTwisted (parityTwist R δ') (TLCat.parityTwist R δ')
        (forget R δ')).map ((parityTwist R δ').toTwisted.mapIso
          (tensorSignIso ((signFunctorOfAddEqZero h).obj X)
            ((signFunctorOfAddEqZero h).obj Y))).hom ≫
        (signTwistFunctorOfAddEqZeroCompForgetIso h).hom.app (X ⊗ Y) =
      ((signTwistFunctorOfAddEqZeroCompForgetIso h).hom.app X ⊗ₘ
        (signTwistFunctorOfAddEqZeroCompForgetIso h).hom.app Y) ≫
          μ (forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h) X Y := by
  have hμ : μ (forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h) X Y =
      μ (TLCat.signTwistFunctorOfAddEqZero h) _ _ := by
    rw [comp_μ, show μ (forget R δ) X Y = 𝟙 _ by simp, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  -- Both sides are the tensor comparison of `TLCat.signTwistFunctorOfAddEqZero`.
  refine (congrArg₂ (· ≫ ·) ((Functor.monoidalMapTwisted_μ (forget R δ') _ _ _).trans
    (by simp : μ (forget R δ') ((signFunctorOfAddEqZero h).obj X)
      ((signFunctorOfAddEqZero h).obj Y) = 𝟙 _)) (Category.comp_id _)).trans ?_
  refine (Category.id_comp (obj := TLCat R δ') _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
    (id_tensorHom_id ((forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h).obj X)
      ((forget R δ ⋙ TLCat.signTwistFunctorOfAddEqZero h).obj Y))
    (hμ.trans (TLCat.signTwistFunctorOfAddEqZero_μ h X.obj.obj Y.obj.obj))).symm
  exact (Category.id_comp _).symm

/-- The lifting data of the monoidal structure along the faithful forgetful functor. -/
private noncomputable def coreMonoidal : (signTwistFunctorOfAddEqZero h).CoreMonoidal :=
  Functor.CoreMonoidal.ofFaithful (signTwistFunctorOfAddEqZeroCompForgetIso h)
    ((parityTwist R δ').toTwisted.mapIso (Iso.refl (𝟙_ (TLDetCat R δ'))))
    (fun X Y => (parityTwist R δ').toTwisted.mapIso
      (tensorSignIso ((signFunctorOfAddEqZero h).obj X) ((signFunctorOfAddEqZero h).obj Y)))
    (by exact unit_comp h) (by exact tensor_comp h)

/-- The tensor comparison of the sign functor is `(-1) ^ (n * k.choose 2)` on `(n, a) ⊗ (k, b)`, by
`signTwistFunctorOfAddEqZero_μ`, and the unit comparison is the identity. -/
@[no_expose]
noncomputable instance : (signTwistFunctorOfAddEqZero h).Monoidal := (coreMonoidal h).toMonoidal

instance : NatTrans.IsMonoidal (signTwistFunctorOfAddEqZeroCompForgetIso h).hom :=
  Functor.CoreMonoidal.isMonoidal_ofFaithful _ _ _ _ _

@[simp]
theorem signTwistFunctorOfAddEqZero_ε :
    (parityTwist R δ').ofTwisted.map (ε (signTwistFunctorOfAddEqZero h)) =
      𝟙 (𝟙_ (TLDetCat R δ')) :=
  congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _)

@[simp]
theorem signTwistFunctorOfAddEqZero_η :
    (parityTwist R δ').ofTwisted.map (η (signTwistFunctorOfAddEqZero h)) =
      𝟙 (𝟙_ (TLDetCat R δ')) :=
  congrArg Iso.inv (Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _)

@[simp]
theorem signTwistFunctorOfAddEqZero_μ (X Y : TLDetCat R δ) :
    (parityTwist R δ').ofTwisted.map (μ (signTwistFunctorOfAddEqZero h) X Y) =
      TLDiagram.tensorSign X.strands Y.strands •
        𝟙 ((signFunctorOfAddEqZero h).obj X ⊗ (signFunctorOfAddEqZero h).obj Y) :=
  congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ X Y)

@[simp]
theorem signTwistFunctorOfAddEqZero_δ (X Y : TLDetCat R δ) :
    (parityTwist R δ').ofTwisted.map
        (Functor.OplaxMonoidal.δ (signTwistFunctorOfAddEqZero h) X Y) =
      TLDiagram.tensorSign X.strands Y.strands •
        𝟙 ((signFunctorOfAddEqZero h).obj X ⊗ (signFunctorOfAddEqZero h).obj Y) :=
  (congrArg Iso.inv (Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ X Y)).trans
    (tensorSignIso_inv ((signFunctorOfAddEqZero h).obj X) ((signFunctorOfAddEqZero h).obj Y))

instance : (signTwistFunctorOfAddEqZero h).Additive :=
  inferInstanceAs (signFunctorOfAddEqZero h ⋙ (parityTwist R δ').toTwisted).Additive

instance : (signTwistFunctorOfAddEqZero h).Linear R :=
  inferInstanceAs ((signFunctorOfAddEqZero h ⋙ (parityTwist R δ').toTwisted).Linear R)

/-- **The determinant-graded Temperley–Lieb category at `δ` is equivalent to the parity twist of the
one at `δ'`**, for `δ + δ' = 0`, by the monoidal functor `signTwistFunctorOfAddEqZero`. The inverse
is the sign functor at `δ'`, and the equivalence is monoidal.

The definition is exposed because the statements about its unit and counit use that both composites
are the identity on objects. -/
@[expose]
noncomputable def signTwistEquivalenceOfAddEqZero :
    TLDetCat R δ ≌ (parityTwist R δ').Twisted where
  functor := signTwistFunctorOfAddEqZero h
  inverse := (parityTwist R δ').ofTwisted ⋙ signFunctorOfAddEqZero ((add_comm δ' δ).trans h)
  -- `Twisted` is a type synonym, so the unit and the counit are those of the sign equivalence.
  unitIso := (signEquivalenceOfAddEqZero h).unitIso
  counitIso := (signEquivalenceOfAddEqZero h).counitIso
  functor_unitIso_comp X := by exact (signEquivalenceOfAddEqZero h).functor_unitIso_comp X

@[simp]
theorem signTwistEquivalenceOfAddEqZero_functor :
    (signTwistEquivalenceOfAddEqZero h).functor = signTwistFunctorOfAddEqZero h := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_inverse :
    (signTwistEquivalenceOfAddEqZero h).inverse =
      (parityTwist R δ').ofTwisted ⋙ signFunctorOfAddEqZero ((add_comm δ' δ).trans h) := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_unitIso_hom_app (X : TLDetCat R δ) :
    (signTwistEquivalenceOfAddEqZero h).unitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_unitIso_inv_app (X : TLDetCat R δ) :
    (signTwistEquivalenceOfAddEqZero h).unitIso.inv.app X = 𝟙 X := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_counitIso_hom_app (X : (parityTwist R δ').Twisted) :
    (signTwistEquivalenceOfAddEqZero h).counitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_counitIso_inv_app (X : (parityTwist R δ').Twisted) :
    (signTwistEquivalenceOfAddEqZero h).counitIso.inv.app X = 𝟙 X := (rfl)

instance : (signTwistFunctorOfAddEqZero h).IsEquivalence :=
  (signTwistEquivalenceOfAddEqZero h).isEquivalence_functor

noncomputable instance : (signTwistEquivalenceOfAddEqZero h).functor.Monoidal :=
  inferInstanceAs (signTwistFunctorOfAddEqZero h).Monoidal

noncomputable instance : (signTwistEquivalenceOfAddEqZero h).inverse.Monoidal :=
  (signTwistEquivalenceOfAddEqZero h).inverseMonoidal

instance : (signTwistEquivalenceOfAddEqZero h).IsMonoidal :=
  inferInstanceAs (letI := (signTwistEquivalenceOfAddEqZero h).inverseMonoidal
    (signTwistEquivalenceOfAddEqZero h).IsMonoidal)

/-! ### Comparison with the twist by an involution -/

variable (R δ) in
/-- **When `2` is invertible, the parity twist is the twist by the involution `parity`.** -/
theorem parityTwist_eq_ofInvolution [Invertible (2 : R)] :
    parityTwist R δ = AssociatorTwist.ofInvolution R (parity R δ) parity_comp_parity := by
  have hp (A : TLDetCat R δ) : (forget R δ).map (oddPart R (parity R δ) A) =
      oddPart R (TLCat.parity R δ) A.obj.obj := map_oddPart R (forget R δ) (forget_map_parity_app A)
  refine AssociatorTwist.ext fun X Y Z => (forget R δ).map_injective ?_
  refine (congrArg
    (fun w : AssociatorTwist (TLCat R δ) => (w.app X.obj.obj Y.obj.obj Z.obj.obj).hom)
    (TLCat.parityTwist_eq_ofInvolution R δ)).trans ?_
  rw [AssociatorTwist.ofInvolution_app_hom, AssociatorTwist.ofInvolution_app_hom, Functor.map_add,
    Functor.map_smul, ← hp, ← hp, ← hp]
  -- `forget R δ` is the identity on tensor products of morphisms and on identities, by definition.
  rfl

end TauCeti.TLDetCat
