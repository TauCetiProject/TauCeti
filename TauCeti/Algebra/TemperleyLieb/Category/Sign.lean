/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.Algebra.TemperleyLieb.Sign
public import TauCeti.Combinatorics.PlanarMatching.Sign
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The Temperley–Lieb categories at opposite loop values

Let `δ + δ' = 0`. Multiplying every diagram by its sign `TauCeti.TLDiagram.sign` is an isomorphism
of `R`-linear categories from `TLCat R δ` to `TLCat R δ'`: the sign is multiplicative for
composition, and it is `-1` on a closed circle. The functor
`TauCeti.TLCat.signFunctorOfAddEqZero` is the identity on objects, fixes the cup and negates the
cap, and on `n` strands it is the sign isomorphism `e i ↦ -e i` of Temperley–Lieb algebras
(`TauCeti.TLCat.signFunctorOfAddEqZero_map_asHom_toTLAlg`). No hypothesis on `R` is needed.

The functor preserves tensor products of morphisms only up to the 2-cochain
`TauCeti.TLDiagram.tensorSign` (`TauCeti.TLCat.signFunctorOfAddEqZero_map_whiskerRight`,
`TauCeti.TLCat.signFunctorOfAddEqZero_map_whiskerLeft`), whose coboundary is the 3-cocycle
`(-1) ^ (a * b * c)`. These identities are what is needed to make the functor monoidal into the
target with its associator twisted by that cocycle; the twisted category and the monoidal structure
are not constructed in this file. The functor preserves right whiskering
(`TauCeti.TLCat.signFunctorOfAddEqZero_map_whiskerRight_eq`), and left whiskering by objects with an
even number of points, for which the cochain is `1`
(`TauCeti.TLCat.signFunctorOfAddEqZero_map_whiskerLeft_of_even`). It also preserves the unit object,
tensor products of objects, the associators and the unitors
(`TauCeti.TLCat.signFunctorOfAddEqZero_map_associator_hom`).

As for `TauCeti.TemperleyLieb.signEquivOfAddEqZero`, the two loop values are related by a hypothesis
`δ + δ' = 0`, so that the inverse is the same construction with `δ` and `δ'` exchanged.

## Main definitions

* `TauCeti.TLCat.signedLinearize`: the functor `TLDiagCat ⥤ TLCat R δ` multiplying the
  linearization of each diagram by its sign.
* `TauCeti.TLCat.signFunctorOfAddEqZero`: the functor `TLCat R δ ⥤ TLCat R δ'` for `δ + δ' = 0`.
* `TauCeti.TLCat.signEquivalenceOfAddEqZero`: the equivalence of categories it gives.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace TLCat

universe u

variable {R : Type u} [CommRing R] {δ δ' : R}

variable (R δ) in
/-- The **signed linearization functor**: it sends a diagram `D` to `D.sign` times its
linearization.

Marked `@[expose, implicit_reducible]`, like `TauCeti.TLCat.linearize`, so that its values on
objects reduce in the types of morphisms. -/
@[expose, implicit_reducible]
noncomputable def signedLinearize : TLDiagCat ⥤ TLCat R δ where
  obj X := of X.as
  map f := f.diagram.sign • (linearize R δ).map f
  map_id X := by
    rw [TLDiagCat.diagram_id, TLDiagram.sign_id, one_smul]
    exact (linearize R δ).map_id X
  map_comp f g := by
    rw [TLDiagCat.diagram_comp, TLDiagram.sign_comp, Functor.map_comp]
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_comm]

@[simp]
theorem signedLinearize_obj_as (X : TLDiagCat) : ((signedLinearize R δ).obj X).as = X.as := (rfl)

theorem signedLinearize_map {X Y : TLDiagCat} (f : X ⟶ Y) :
    (signedLinearize R δ).map f = f.diagram.sign • (linearize R δ).map f := (rfl)

/-- The signed linearization at `δ'` evaluates a closed circle to `δ = -δ'`. -/
theorem signedLinearize_map_mk_succ (h : δ + δ' = 0) {n m : ℕ} (x : PlanarMatching (n + m))
    (c : ℕ) :
    (signedLinearize R δ').map (TLDiagCat.Hom.mk ⟨x, c + 1⟩ : .of n ⟶ .of m) =
      δ • (signedLinearize R δ').map (TLDiagCat.Hom.mk ⟨x, c⟩ : .of n ⟶ .of m) := by
  simp only [signedLinearize_map, linearize_map_mk, TLDiagram.sign_mk x (c + 1),
    TLDiagram.sign_mk x c, eq_neg_of_add_eq_zero_left h, Units.smul_def, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_succ]
  module

/-- **The sign functor** between the Temperley–Lieb categories at loop values `δ` and `δ'` with
`δ + δ' = 0`: the identity on objects, and multiplication by the sign on diagrams. -/
@[expose, implicit_reducible]
noncomputable def signFunctorOfAddEqZero (h : δ + δ' = 0) : TLCat R δ ⥤ TLCat R δ' :=
  liftDiag (signedLinearize R δ') (signedLinearize_map_mk_succ h)

variable (h : δ + δ' = 0)

@[simp]
theorem signFunctorOfAddEqZero_obj_as (X : TLCat R δ) :
    ((signFunctorOfAddEqZero h).obj X).as = X.as := (rfl)

@[simp]
theorem signFunctorOfAddEqZero_obj_of (n : ℕ) :
    (signFunctorOfAddEqZero h).obj (of n) = of n := (rfl)

/-- The sign functor preserves the unit object. -/
@[simp]
theorem signFunctorOfAddEqZero_obj_tensorUnit :
    (signFunctorOfAddEqZero h).obj (𝟙_ (TLCat R δ)) = 𝟙_ (TLCat R δ') := rfl

/-- The sign functor preserves tensor products of objects. -/
@[simp]
theorem signFunctorOfAddEqZero_obj_tensorObj (X Y : TLCat R δ) :
    (signFunctorOfAddEqZero h).obj (X ⊗ Y) =
      (signFunctorOfAddEqZero h).obj X ⊗ (signFunctorOfAddEqZero h).obj Y := rfl

/-- The sign functor preserves the associators. -/
@[simp]
theorem signFunctorOfAddEqZero_map_associator_hom (X Y Z : TLCat R δ) :
    (signFunctorOfAddEqZero h).map (α_ X Y Z).hom =
      (α_ ((signFunctorOfAddEqZero h).obj X) ((signFunctorOfAddEqZero h).obj Y)
        ((signFunctorOfAddEqZero h).obj Z)).hom := by
  rw [associator_hom, eqToHom_map, associator_hom]

/-- The sign functor preserves the left unitors. -/
@[simp]
theorem signFunctorOfAddEqZero_map_leftUnitor_hom (X : TLCat R δ) :
    (signFunctorOfAddEqZero h).map (λ_ X).hom = (λ_ ((signFunctorOfAddEqZero h).obj X)).hom := by
  rw [leftUnitor_hom, eqToHom_map, leftUnitor_hom]

/-- The sign functor preserves the right unitors. -/
@[simp]
theorem signFunctorOfAddEqZero_map_rightUnitor_hom (X : TLCat R δ) :
    (signFunctorOfAddEqZero h).map (ρ_ X).hom = (ρ_ ((signFunctorOfAddEqZero h).obj X)).hom := by
  rw [rightUnitor_hom, eqToHom_map, rightUnitor_hom]

instance : (signFunctorOfAddEqZero h).Additive :=
  inferInstanceAs (liftDiag (signedLinearize R δ') (signedLinearize_map_mk_succ h)).Additive

instance : (signFunctorOfAddEqZero h).Linear R :=
  inferInstanceAs ((liftDiag (signedLinearize R δ') (signedLinearize_map_mk_succ h)).Linear R)

/-- The sign functor multiplies each basis diagram by its sign. -/
@[simp]
theorem signFunctorOfAddEqZero_map_diagBasis {X Y : TLCat R δ} (x : PlanarMatching (X.as + Y.as)) :
    (signFunctorOfAddEqZero h).map (diagBasis X Y x) =
      (⟨x, 0⟩ : TLDiagram X.as Y.as).sign •
        diagBasis ((signFunctorOfAddEqZero h).obj X) ((signFunctorOfAddEqZero h).obj Y) x := by
  refine (liftDiag_map_diagBasis _ (signedLinearize_map_mk_succ h) x).trans ?_
  rw [signedLinearize_map, linearize_map_mk, pow_zero, one_smul]
  -- The sign functor sends `X` to `of X.as` by the definition of `liftDiag`.
  rfl

/-- The sign functor multiplies the linearization of a diagram, with its circles, by its sign. -/
@[simp]
theorem signFunctorOfAddEqZero_map_linearize_map {X Y : TLDiagCat} (f : X ⟶ Y) :
    (signFunctorOfAddEqZero h).map ((linearize R δ).map f) =
      f.diagram.sign • (linearize R δ').map f :=
  liftDiag_map_linearize_map _ (signedLinearize_map_mk_succ h) f

@[simp]
theorem signFunctorOfAddEqZero_map_cup :
    (signFunctorOfAddEqZero h).map (cup : (of 0 : TLCat R δ) ⟶ of 2) = cup := by
  rw [← linearize_map_cup, signFunctorOfAddEqZero_map_linearize_map, TLDiagCat.diagram_cup,
    TLDiagram.sign_cup, one_smul, linearize_map_cup]

@[simp]
theorem signFunctorOfAddEqZero_map_cap :
    (signFunctorOfAddEqZero h).map (cap : (of 2 : TLCat R δ) ⟶ of 0) = -cap := by
  rw [← linearize_map_cap, signFunctorOfAddEqZero_map_linearize_map, TLDiagCat.diagram_cap,
    TLDiagram.sign_cap, Units.neg_smul, one_smul, linearize_map_cap]

/-- The sign functor on the tensor product of two diagrams. -/
private theorem tensorSign_smul_signFunctorOfAddEqZero_map_tensorHom {A B A' B' : TLDiagCat}
    (f : A ⟶ B) (g : A' ⟶ B') :
    TLDiagram.tensorSign A.as A'.as •
        (signFunctorOfAddEqZero h).map ((linearize R δ).map (f ⊗ₘ g)) =
      TLDiagram.tensorSign B.as B'.as • (f.diagram.sign * g.diagram.sign) •
        (linearize R δ').map (f ⊗ₘ g) := by
  rw [signFunctorOfAddEqZero_map_linearize_map, smul_smul, smul_smul,
    TLDiagCat.diagram_tensorHom, mul_comm, TLDiagram.sign_tensor, mul_comm]

/-- The case of a diagram in `signFunctorOfAddEqZero_map_whiskerRight`. -/
private theorem tensorSign_smul_linearize_map_whiskerRight {A B : TLDiagCat} (f : A ⟶ B)
    (Z : TLCat R δ) :
    TLDiagram.tensorSign B.as Z.as • f.diagram.sign •
        ((linearize R δ').map f ▷ (signFunctorOfAddEqZero h).obj Z) =
      TLDiagram.tensorSign A.as Z.as •
        (signFunctorOfAddEqZero h).map ((linearize R δ).map f ▷ Z) := by
  have key := tensorSign_smul_signFunctorOfAddEqZero_map_tensorHom h f (𝟙 (TLDiagCat.of Z.as))
  rw [TLDiagCat.diagram_id, TLDiagram.sign_id, mul_one, tensorHom_id, linearize_map_whiskerRight,
    linearize_map_whiskerRight] at key
  -- `key` has `linearize.obj (.of Z.as)` for `Z` and for its image under the sign functor. Both
  -- functors keep the number of points: `linearize_obj_as`, `signFunctorOfAddEqZero_obj_as`.
  exact key.symm

/-- The case of a diagram in `signFunctorOfAddEqZero_map_whiskerLeft`. -/
private theorem tensorSign_smul_whiskerLeft_linearize_map (Z : TLCat R δ) {A B : TLDiagCat}
    (f : A ⟶ B) :
    TLDiagram.tensorSign Z.as B.as • f.diagram.sign •
        ((signFunctorOfAddEqZero h).obj Z ◁ (linearize R δ').map f) =
      TLDiagram.tensorSign Z.as A.as •
        (signFunctorOfAddEqZero h).map (Z ◁ (linearize R δ).map f) := by
  have key := tensorSign_smul_signFunctorOfAddEqZero_map_tensorHom h (𝟙 (TLDiagCat.of Z.as)) f
  rw [TLDiagCat.diagram_id, TLDiagram.sign_id, one_mul, id_tensorHom, linearize_map_whiskerLeft,
    linearize_map_whiskerLeft] at key
  -- The objects agree as in `tensorSign_smul_linearize_map_whiskerRight`.
  exact key.symm

/-- The sign functor negates the generators `e i`. The attribute is `simp↓` because `TLAlg.asHom_e`
rewrites the left-hand side otherwise. -/
@[simp↓]
theorem signFunctorOfAddEqZero_map_asHom_e {n : ℕ} (i : Fin (n - 1)) :
    (signFunctorOfAddEqZero h).map (TLAlg.e R δ i).asHom = -(TLAlg.e R δ' i).asHom := by
  rw [TLAlg.asHom_e, signFunctorOfAddEqZero_map_linearize_map, TLDiagCat.sign_diagram_e,
    Units.neg_smul, one_smul, TLAlg.asHom_e]

/-- **The sign functor and right whiskering** by `Z`: for `f : X ⟶ Y` they commute up to the signs
`TLDiagram.tensorSign X.as Z.as = (-1) ^ (X.as * Z.as.choose 2)` at the source and
`TLDiagram.tensorSign Y.as Z.as` at the target. -/
theorem signFunctorOfAddEqZero_map_whiskerRight {X Y : TLCat R δ} (f : X ⟶ Y) (Z : TLCat R δ) :
    TLDiagram.tensorSign Y.as Z.as •
        ((signFunctorOfAddEqZero h).map f ▷ (signFunctorOfAddEqZero h).obj Z) =
      TLDiagram.tensorSign X.as Z.as • (signFunctorOfAddEqZero h).map (f ▷ Z) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [Functor.map_add, MonoidalPreadditive.add_whiskerRight, smul_add, hf, hg,
      MonoidalPreadditive.add_whiskerRight, Functor.map_add, smul_add]
  | smul r f hf =>
    rw [Functor.map_smul, MonoidalLinear.smul_whiskerRight, smul_comm, hf,
      MonoidalLinear.smul_whiskerRight, Functor.map_smul, smul_comm]
  | basis x =>
    obtain ⟨n⟩ := X
    obtain ⟨m⟩ := Y
    rw [diagBasis_eq_linearize_map, signFunctorOfAddEqZero_map_linearize_map,
      Units.smul_def (TLDiagram.sign _), zsmul_whiskerRight, ← Units.smul_def,
      tensorSign_smul_linearize_map_whiskerRight]

/-- **The sign functor and left whiskering** by `Z`: for `f : X ⟶ Y` they commute up to the signs
`TLDiagram.tensorSign Z.as X.as = (-1) ^ (Z.as * X.as.choose 2)` at the source and
`TLDiagram.tensorSign Z.as Y.as` at the target. -/
theorem signFunctorOfAddEqZero_map_whiskerLeft (Z : TLCat R δ) {X Y : TLCat R δ} (f : X ⟶ Y) :
    TLDiagram.tensorSign Z.as Y.as •
        ((signFunctorOfAddEqZero h).obj Z ◁ (signFunctorOfAddEqZero h).map f) =
      TLDiagram.tensorSign Z.as X.as • (signFunctorOfAddEqZero h).map (Z ◁ f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [Functor.map_add, MonoidalPreadditive.whiskerLeft_add, smul_add, hf, hg,
      MonoidalPreadditive.whiskerLeft_add, Functor.map_add, smul_add]
  | smul r f hf =>
    rw [Functor.map_smul, MonoidalLinear.whiskerLeft_smul, smul_comm, hf,
      MonoidalLinear.whiskerLeft_smul, Functor.map_smul, smul_comm]
  | basis x =>
    obtain ⟨n⟩ := X
    obtain ⟨m⟩ := Y
    rw [diagBasis_eq_linearize_map, signFunctorOfAddEqZero_map_linearize_map,
      Units.smul_def (TLDiagram.sign _), whiskerLeft_zsmul, ← Units.smul_def,
      tensorSign_smul_whiskerLeft_linearize_map]

/-- **The sign functor preserves right whiskering.** The two signs in
`signFunctorOfAddEqZero_map_whiskerRight` depend only on the parities of `X.as` and `Y.as`, and `f`
is zero if these differ. -/
@[simp]
theorem signFunctorOfAddEqZero_map_whiskerRight_eq {X Y : TLCat R δ} (f : X ⟶ Y)
    (Z : TLCat R δ) :
    (signFunctorOfAddEqZero h).map (f ▷ Z) =
      (signFunctorOfAddEqZero h).map f ▷ (signFunctorOfAddEqZero h).obj Z := by
  by_cases hXY : Even (X.as + Y.as)
  · have key := signFunctorOfAddEqZero_map_whiskerRight h f Z
    rw [TLDiagram.tensorSign_congr_left hXY] at key
    exact (MulAction.injective _ key).symm
  · simp [hom_eq_zero_of_not_even hXY f]

/-- The sign functor preserves left whiskering by an object with an even number of points. -/
theorem signFunctorOfAddEqZero_map_whiskerLeft_of_even {Z : TLCat R δ} (hZ : Even Z.as)
    {X Y : TLCat R δ} (f : X ⟶ Y) :
    (signFunctorOfAddEqZero h).map (Z ◁ f) =
      (signFunctorOfAddEqZero h).obj Z ◁ (signFunctorOfAddEqZero h).map f := by
  have key := signFunctorOfAddEqZero_map_whiskerLeft h Z f
  rw [TLDiagram.tensorSign_of_even hZ, TLDiagram.tensorSign_of_even hZ, one_smul, one_smul] at key
  exact key.symm

/-- The sign functors at `δ` and at `δ'` are inverse to each other. -/
@[simp]
theorem signFunctorOfAddEqZero_map_signFunctorOfAddEqZero_map {X Y : TLCat R δ} (f : X ⟶ Y) :
    (signFunctorOfAddEqZero ((add_comm δ' δ).trans h)).map
      ((signFunctorOfAddEqZero h).map f) = f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => rw [Functor.map_add, Functor.map_add, hf, hg]
  | smul r f hf => rw [Functor.map_smul, Functor.map_smul, hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, signFunctorOfAddEqZero_map_linearize_map,
      Functor.map_units_smul, signFunctorOfAddEqZero_map_linearize_map, smul_smul,
      Int.units_mul_self, one_smul]

/-- **The Temperley–Lieb categories at opposite loop values are equivalent**, by the functor that
is the identity on objects and multiplies each diagram by its sign.

Marked `@[expose]`, because the statements about the components of the unit and the counit use that
both functors are the identity on objects. -/
@[expose, simps functor inverse]
noncomputable def signEquivalenceOfAddEqZero : TLCat R δ ≌ TLCat R δ' where
  functor := signFunctorOfAddEqZero h
  inverse := signFunctorOfAddEqZero ((add_comm δ' δ).trans h)
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id _).trans
      ((signFunctorOfAddEqZero_map_signFunctorOfAddEqZero_map h f).symm.trans
        (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id _).trans
      ((signFunctorOfAddEqZero_map_signFunctorOfAddEqZero_map ((add_comm δ' δ).trans h) f).trans
        (Category.id_comp _).symm)
  functor_unitIso_comp X := (Category.comp_id _).trans ((signFunctorOfAddEqZero h).map_id X)

@[simp]
theorem signEquivalenceOfAddEqZero_unitIso_hom_app (X : TLCat R δ) :
    (signEquivalenceOfAddEqZero h).unitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signEquivalenceOfAddEqZero_unitIso_inv_app (X : TLCat R δ) :
    (signEquivalenceOfAddEqZero h).unitIso.inv.app X = 𝟙 X := (rfl)

@[simp]
theorem signEquivalenceOfAddEqZero_counitIso_hom_app (X : TLCat R δ') :
    (signEquivalenceOfAddEqZero h).counitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signEquivalenceOfAddEqZero_counitIso_inv_app (X : TLCat R δ') :
    (signEquivalenceOfAddEqZero h).counitIso.inv.app X = 𝟙 X := (rfl)

instance : (signFunctorOfAddEqZero h).IsEquivalence :=
  (signEquivalenceOfAddEqZero h).isEquivalence_functor

/-- **On `n` strands the sign functor is the sign isomorphism** `e i ↦ -e i` of the presented
Temperley–Lieb algebras. -/
theorem signFunctorOfAddEqZero_map_asHom_toTLAlg {n : ℕ} (x : TemperleyLieb R δ n) :
    (signFunctorOfAddEqZero h).map (TemperleyLieb.toTLAlg R δ n x).asHom =
      (TemperleyLieb.toTLAlg R δ' n (TemperleyLieb.signEquivOfAddEqZero h n x)).asHom := by
  have key : (((signFunctorOfAddEqZero h).mapEndAlgHom R (of n)).comp
      (TemperleyLieb.toTLAlg R δ n)) =
      (TemperleyLieb.toTLAlg R δ' n).comp (TemperleyLieb.signEquivOfAddEqZero h n).toAlgHom := by
    refine TemperleyLieb.hom_ext fun i => End.ext ?_
    simp
  simpa using congrArg End.asHom (DFunLike.congr_fun key x)

end TLCat

end TauCeti
