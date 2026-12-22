/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.Algebra.TemperleyLieb.Sign
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Combinatorics.PlanarMatching.Sign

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
are not constructed in this file. The cochain is `1` when its first argument is even.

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
    simp only [Units.smul_def, Units.val_mul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      smul_smul]
    rw [mul_comm]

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

private theorem diagBasis_of_eq_linearize_map {n m : ℕ} (x : PlanarMatching (n + m)) :
    diagBasis (of n : TLCat R δ) (of m) x =
      (linearize R δ).map (TLDiagCat.Hom.mk ⟨x, 0⟩ : .of n ⟶ .of m) :=
  diagBasis_eq_linearize_map x

/-- The value of the sign functor on a basis diagram, as a morphism `of n ⟶ of m`: the sign functor
sends `of n` to `of n` by definition (`signFunctorOfAddEqZero_obj_of`). -/
private theorem signFunctorOfAddEqZero_map_diagBasis_of {n m : ℕ} (x : PlanarMatching (n + m)) :
    (signFunctorOfAddEqZero h).map (diagBasis (of n) (of m) x) =
      ((⟨x, 0⟩ : TLDiagram n m).sign •
        (linearize R δ').map (TLDiagCat.Hom.mk ⟨x, 0⟩ : .of n ⟶ .of m) : of n ⟶ of m) := by
  rw [diagBasis_of_eq_linearize_map]
  exact signFunctorOfAddEqZero_map_linearize_map h _

private theorem units_smul_whiskerRight {X Y : TLCat R δ} (u : ℤˣ) (t : X ⟶ Y) (Z : TLCat R δ) :
    (u • t) ▷ Z = u • (t ▷ Z) := by
  rw [Units.smul_def, Units.smul_def, zsmul_whiskerRight]

private theorem whiskerLeft_units_smul {X Y : TLCat R δ} (u : ℤˣ) (Z : TLCat R δ) (t : X ⟶ Y) :
    Z ◁ (u • t) = u • (Z ◁ t) := by
  rw [Units.smul_def, Units.smul_def, whiskerLeft_zsmul]

/-- The sign functor on the tensor product of two diagrams. -/
private theorem tensorSign_smul_signFunctorOfAddEqZero_map_tensorHom {A B A' B' : TLDiagCat}
    (f : A ⟶ B) (g : A' ⟶ B') :
    TLDiagram.tensorSign A.as A'.as •
        (signFunctorOfAddEqZero h).map ((linearize R δ).map (f ⊗ₘ g)) =
      TLDiagram.tensorSign B.as B'.as • (f.diagram.sign * g.diagram.sign) •
        (linearize R δ').map (f ⊗ₘ g) := by
  rw [signFunctorOfAddEqZero_map_linearize_map, smul_smul, smul_smul,
    TLDiagCat.diagram_tensorHom, mul_comm, TLDiagram.sign_tensor, mul_comm]

/-- **The sign functor and right whiskering**: they commute up to the 2-cochain
`(-1) ^ (n * k.choose 2)`. -/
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
    obtain ⟨k⟩ := Z
    have key := tensorSign_smul_signFunctorOfAddEqZero_map_tensorHom h
      (TLDiagCat.Hom.mk ⟨x, 0⟩ : .of n ⟶ .of m) (𝟙 (TLDiagCat.of k))
    rw [TLDiagCat.diagram_id, TLDiagram.sign_id, mul_one, tensorHom_id, linearize_map_whiskerRight,
      linearize_map_whiskerRight, ← diagBasis_of_eq_linearize_map] at key
    rw [signFunctorOfAddEqZero_map_diagBasis_of, units_smul_whiskerRight]
    exact key.symm

/-- **The sign functor and left whiskering**: they commute up to the 2-cochain
`(-1) ^ (n * k.choose 2)`. -/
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
    obtain ⟨k⟩ := Z
    have key := tensorSign_smul_signFunctorOfAddEqZero_map_tensorHom h (𝟙 (TLDiagCat.of k))
      (TLDiagCat.Hom.mk ⟨x, 0⟩ : .of n ⟶ .of m)
    rw [TLDiagCat.diagram_id, TLDiagram.sign_id, one_mul, id_tensorHom, linearize_map_whiskerLeft,
      linearize_map_whiskerLeft, ← diagBasis_of_eq_linearize_map] at key
    rw [signFunctorOfAddEqZero_map_diagBasis_of, whiskerLeft_units_smul]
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
    rw [signFunctorOfAddEqZero_map_diagBasis, Units.smul_def, Functor.map_zsmul]
    refine (congrArg _ (signFunctorOfAddEqZero_map_diagBasis ((add_comm δ' δ).trans h)
      (X := of X.as) (Y := of Y.as) x)).trans ?_
    rw [← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
    -- Both functors send `X` to `of X.as`.
    rfl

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
    simp [Units.neg_smul]
  simpa using congrArg End.asHom (DFunLike.congr_fun key x)

end TLCat

end TauCeti
