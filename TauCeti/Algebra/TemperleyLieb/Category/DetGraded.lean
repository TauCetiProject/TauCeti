/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.HomogeneousObject

/-!
# The determinant-graded Temperley–Lieb category

The objects of the **determinant-graded Temperley–Lieb category** `TauCeti.TLDetCat R δ` are the
pairs `(n, a) ∈ ℕ × ℤ`, `TauCeti.TLDetCat.mk n a`. The morphisms `(n, a) ⟶ (m, b)` are those of
`TLCat R δ` from `of n` to `of m` when `n + 2 * a = m + 2 * b`, and only `0` otherwise, and
`(n, a) ⊗ (m, b) = (n + m, a + b)`. So the cap is a morphism `(2, a) ⟶ (0, a + 1)`.

For the loop value `δ = -2` it is the diagram category for the representations `V^⊗n ⊗ det ^ a` of
`GL₂`, where `V` is the standard representation: the determinant form is a morphism from `V ⊗ V` to
the determinant, and restriction to `SL₂` forgets the power `a`. The functor to the representations
of `GL₂` is not constructed in this file.

We define it as the monoidal full subcategory of the homogeneous objects `(of n, d)` of
`TLCat R δ`, with degrees `d : ℤ`, on those with `d` congruent to `n` modulo `2`; the object
`(n, a)` is `(of n, n + 2 * a)`.

The parity `(-1) ^ n` of `(n, a)` is a monoidal involution of the identity functor
(`TauCeti.TLDetCat.parity`).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

variable (R : Type u) [CommRing R] (δ : R)

namespace TLDetCat

/-- The homogeneous objects `(of n, d)` of `TLCat R δ` for which `d - n` is even. -/
def isDetGraded : ObjectProperty (HomogeneousObject (TLCat R δ) ℤ) :=
  fun X => Even (X.deg - X.obj.as)

variable {R δ} in
@[simp]
theorem isDetGraded_iff {X : HomogeneousObject (TLCat R δ) ℤ} :
    isDetGraded R δ X ↔ Even (X.deg - X.obj.as) := Iff.rfl

instance : (isDetGraded R δ).IsMonoidal where
  prop_unit := by simp
  prop_tensor X Y hX hY := by
    rw [isDetGraded_iff] at hX hY ⊢
    have h := hX.add hY
    simp only [HomogeneousObject.tensorObj_deg, HomogeneousObject.tensorObj_obj,
      TLCat.tensorObj_as]
    push_cast
    grind

end TLDetCat

/-- The **determinant-graded Temperley–Lieb category**. -/
abbrev TLDetCat : Type := (TLDetCat.isDetGraded R δ).FullSubcategory

namespace TLDetCat

variable {R δ}

/-- The object `(n, a)`: `n` strands and the `a`-th power of the determinant. -/
@[expose, simps]
def mk (n : ℕ) (a : ℤ) : TLDetCat R δ where
  obj := ⟨TLCat.of n, n + 2 * a⟩
  property := by simp

/-- The number of strands of an object. The definition is exposed because the forgetful functor
sends `X` to `of X.strands` by definition (`forget_obj`). -/
@[expose]
def strands (X : TLDetCat R δ) : ℕ := X.obj.obj.as

/-- The exponent `a` of the power of the determinant in the object `(n, a)`. -/
def detExponent (X : TLDetCat R δ) : ℤ := (X.obj.deg - X.strands) / 2

@[simp]
theorem strands_mk (n : ℕ) (a : ℤ) : (mk n a : TLDetCat R δ).strands = n := (rfl)

@[simp]
theorem detExponent_mk (n : ℕ) (a : ℤ) : (mk n a : TLDetCat R δ).detExponent = a := by
  simp [detExponent]

/-- Every object is `(n, a)` for its number of strands `n` and its power `a`. -/
@[simp]
theorem mk_strands_detExponent (X : TLDetCat R δ) : mk X.strands X.detExponent = X := by
  obtain ⟨⟨⟨n⟩, d⟩, h⟩ := X
  have h' : 2 ∣ d - (n : ℤ) := even_iff_two_dvd.mp h
  simp only [mk, strands, detExponent, ObjectProperty.FullSubcategory.mk.injEq,
    HomogeneousObject.mk.injEq]
  exact ⟨trivial, by rw [Int.mul_ediv_cancel' h']; ring⟩

/-- The degree of the homogeneous object underlying `(n, a)` is `n + 2 * a`. -/
theorem obj_deg (X : TLDetCat R δ) : X.obj.deg = X.strands + 2 * X.detExponent :=
  (congrArg (fun Y : TLDetCat R δ => Y.obj.deg) (mk_strands_detExponent X)).symm

/-- Two objects are equal if they have the same number of strands and the same power. -/
@[ext]
theorem ext {X Y : TLDetCat R δ} (h₁ : X.strands = Y.strands)
    (h₂ : X.detExponent = Y.detExponent) : X = Y := by
  rw [← mk_strands_detExponent X, ← mk_strands_detExponent Y, h₁, h₂]

@[simp]
theorem mk_inj {n m : ℕ} {a b : ℤ} : (mk n a : TLDetCat R δ) = mk m b ↔ n = m ∧ a = b :=
  ⟨fun h => ⟨by simpa using congrArg strands h, by simpa using congrArg detExponent h⟩, by
    rintro ⟨rfl, rfl⟩
    rfl⟩

/-- The objects of the category are the pairs in `ℕ × ℤ`. -/
def objEquiv : TLDetCat R δ ≃ ℕ × ℤ where
  toFun X := (X.strands, X.detExponent)
  invFun p := mk p.1 p.2
  left_inv := mk_strands_detExponent
  right_inv p := by simp

@[simp]
theorem objEquiv_apply (X : TLDetCat R δ) : objEquiv X = (X.strands, X.detExponent) := (rfl)

@[simp]
theorem objEquiv_symm_apply (p : ℕ × ℤ) :
    (objEquiv.symm p : TLDetCat R δ) = mk p.1 p.2 := (rfl)

/-- The tensor product is `(n, a) ⊗ (m, b) = (n + m, a + b)`. -/
theorem mk_tensor_mk (n m : ℕ) (a b : ℤ) :
    (mk n a ⊗ mk m b : TLDetCat R δ) = mk (n + m) (a + b) := by
  refine ObjectProperty.FullSubcategory.ext
    (HomogeneousObject.ext (TLCat.tensorObj_of n m) ?_)
  simp only [ObjectProperty.tensorObj_obj, HomogeneousObject.tensorObj_deg, mk_obj_deg]
  push_cast
  ring

theorem tensorUnit_eq : 𝟙_ (TLDetCat R δ) = mk 0 0 := by
  refine ObjectProperty.FullSubcategory.ext (HomogeneousObject.ext TLCat.tensorUnit_eq ?_)
  simp

@[simp]
theorem strands_tensorObj (X Y : TLDetCat R δ) :
    (X ⊗ Y).strands = X.strands + Y.strands := (rfl)

@[simp]
theorem detExponent_tensorObj (X Y : TLDetCat R δ) :
    (X ⊗ Y).detExponent = X.detExponent + Y.detExponent := by
  rw [← mk_strands_detExponent X, ← mk_strands_detExponent Y, mk_tensor_mk, detExponent_mk,
    detExponent_mk, detExponent_mk]

@[simp]
theorem strands_tensorUnit : (𝟙_ (TLDetCat R δ)).strands = 0 := (rfl)

@[simp]
theorem detExponent_tensorUnit : (𝟙_ (TLDetCat R δ)).detExponent = 0 := by
  rw [tensorUnit_eq, detExponent_mk]

variable (R δ) in
/-- The functor to the Temperley–Lieb category that forgets the power of the determinant. It is
faithful and monoidal. -/
noncomputable abbrev forget : TLDetCat R δ ⥤ TLCat R δ :=
  (isDetGraded R δ).ι ⋙ HomogeneousObject.forget _ ℤ

/-- The forgetful functor sends `(n, a)` to `of n`. -/
theorem forget_obj (X : TLDetCat R δ) : (forget R δ).obj X = TLCat.of X.strands := rfl

/-- The morphisms `(n, a) ⟶ (m, b)` with `n + 2 * a = m + 2 * b` are those from `of n` to `of m`. -/
noncomputable def homLinearEquiv {X Y : TLDetCat R δ}
    (h : (X.strands : ℤ) + 2 * X.detExponent = Y.strands + 2 * Y.detExponent) :
    (X ⟶ Y) ≃ₗ[R] ((TLCat.of X.strands : TLCat R δ) ⟶ TLCat.of Y.strands) :=
  InducedCategory.homLinearEquiv (F := ObjectProperty.FullSubcategory.obj) ≪≫ₗ
    HomogeneousObject.homLinearEquiv R (by rw [obj_deg, obj_deg, h])

@[simp]
theorem homLinearEquiv_apply {X Y : TLDetCat R δ}
    (h : (X.strands : ℤ) + 2 * X.detExponent = Y.strands + 2 * Y.detExponent) (f : X ⟶ Y) :
    homLinearEquiv h f = f.hom.hom := (rfl)

@[simp]
theorem homLinearEquiv_symm_apply_hom_hom {X Y : TLDetCat R δ}
    (h : (X.strands : ℤ) + 2 * X.detExponent = Y.strands + 2 * Y.detExponent)
    (f : (TLCat.of X.strands : TLCat R δ) ⟶ TLCat.of Y.strands) :
    ((homLinearEquiv h).symm f).hom.hom = f := (rfl)

/-- There is only the zero morphism `(n, a) ⟶ (m, b)` when `n + 2 * a ≠ m + 2 * b`. -/
theorem subsingleton_hom_of_ne {X Y : TLDetCat R δ}
    (h : (X.strands : ℤ) + 2 * X.detExponent ≠ Y.strands + 2 * Y.detExponent) :
    Subsingleton (X ⟶ Y) :=
  have := HomogeneousObject.subsingleton_hom_of_deg_ne (X := X.obj) (Y := Y.obj)
    (by rwa [obj_deg, obj_deg])
  ⟨fun f g => ObjectProperty.hom_ext _ (Subsingleton.elim f.hom g.hom)⟩

/-- The endomorphisms of `(n, a)` are those of `of n`. -/
noncomputable def endAlgEquiv (X : TLDetCat R δ) :
    End X ≃ₐ[R] End (TLCat.of X.strands : TLCat R δ) :=
  AlgEquiv.ofBijective ((forget R δ).mapEndAlgHom R X) <|
    ((forget R δ).mapEndAlgHom_bijective_iff R X).mpr (homLinearEquiv rfl).bijective

@[simp]
theorem endAlgEquiv_apply (X : TLDetCat R δ) (f : End X) :
    endAlgEquiv X f = End.of f.asHom.hom.hom :=
  End.ext ((forget R δ).mapEndAlgHom_asHom R X f)

@[simp]
theorem endAlgEquiv_symm_apply_asHom_hom_hom (X : TLDetCat R δ)
    (g : End (TLCat.of X.strands : TLCat R δ)) :
    ((endAlgEquiv X).symm g).asHom.hom.hom = g.asHom :=
  congrArg End.asHom <| (endAlgEquiv_apply X _).symm.trans ((endAlgEquiv X).apply_symm_apply g)

/-- The endomorphisms of the power `(0, a)` of the determinant are the scalars. -/
noncomputable def endZeroAlgEquiv (a : ℤ) : End (mk 0 a : TLDetCat R δ) ≃ₐ[R] R :=
  (endAlgEquiv (mk 0 a)).trans TLCat.endZeroAlgEquiv

@[simp]
theorem endZeroAlgEquiv_apply (a : ℤ) (f : End (mk 0 a : TLDetCat R δ)) :
    endZeroAlgEquiv a f = TLCat.endZeroAlgEquiv (End.of f.asHom.hom.hom) :=
  congrArg TLCat.endZeroAlgEquiv (endAlgEquiv_apply (mk 0 a) f)

@[simp]
theorem endZeroAlgEquiv_symm_apply (a : ℤ) (r : R) :
    (endZeroAlgEquiv a).symm r = algebraMap R (End (mk 0 a : TLDetCat R δ)) r :=
  (endZeroAlgEquiv a).symm.commutes r

/-- The cap `(2, a) ⟶ (0, a + 1)`. -/
noncomputable def cap (a : ℤ) : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1) :=
  (homLinearEquiv (by simp; ring)).symm TLCat.cap

/-- The cup `(0, a + 1) ⟶ (2, a)`. -/
noncomputable def cup (a : ℤ) : (mk 0 (a + 1) : TLDetCat R δ) ⟶ mk 2 a :=
  (homLinearEquiv (by simp; ring)).symm TLCat.cup

@[simp]
theorem cap_hom_hom (a : ℤ) :
    (cap a : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1)).hom.hom = TLCat.cap :=
  homLinearEquiv_symm_apply_hom_hom _ _

@[simp]
theorem cup_hom_hom (a : ℤ) :
    (cup a : (mk 0 (a + 1) : TLDetCat R δ) ⟶ mk 2 a).hom.hom = TLCat.cup :=
  homLinearEquiv_symm_apply_hom_hom _ _

/-- Every morphism `(2, a) ⟶ (0, a + 1)` is a multiple of the cap. -/
theorem span_cap (a : ℤ) :
    Submodule.span R {(cap a : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1))} = ⊤ := by
  let e := (homLinearEquiv (X := (mk 2 a : TLDetCat R δ)) (Y := mk 0 (a + 1)) (by simp; ring)).symm
  -- The cap of this category is the image of the cap of `TLCat R δ` by definition.
  refine (congrArg (Submodule.span R) Set.image_singleton.symm).trans ?_
  refine (Submodule.map_span e.toLinearMap {TLCat.cap}).symm.trans ?_
  exact (congrArg (Submodule.map e.toLinearMap) TLCat.span_cap).trans
    ((Submodule.map_top _).trans e.range)

/-- A closed circle evaluates to `δ` in every degree. -/
@[reassoc (attr := simp)]
theorem cup_comp_cap (a : ℤ) :
    cup a ≫ cap a = δ • 𝟙 (mk 0 (a + 1) : TLDetCat R δ) :=
  (forget R δ).map_injective <| by
    rw [Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id]
    -- The objects `(forget R δ).obj (mk n a)` and `of n` agree by definition, and the functor sends
    -- `cup a` and `cap a` to the cup and the cap by `cup_hom_hom` and `cap_hom_hom`.
    exact (congrArg₂ (· ≫ ·) (cup_hom_hom a) (cap_hom_hom a)).trans TLCat.cup_comp_cap

/-- `(0, a) ⊗ (0, -a)` is the unit object. -/
theorem mk_zero_tensor_mk_zero_neg (a : ℤ) :
    (mk 0 a ⊗ mk 0 (-a) : TLDetCat R δ) = 𝟙_ (TLDetCat R δ) := by
  rw [mk_tensor_mk, tensorUnit_eq, add_neg_cancel]

/-- `(0, -a) ⊗ (0, a)` is the unit object. -/
theorem mk_zero_neg_tensor_mk_zero (a : ℤ) :
    (mk 0 (-a) ⊗ mk 0 a : TLDetCat R δ) = 𝟙_ (TLDetCat R δ) := by
  rw [mk_tensor_mk, tensorUnit_eq, neg_add_cancel]

/-- Over a nontrivial ring the forgetful functor is not full: the cap `of 2 ⟶ of 0` is not the image
of a morphism `(2, 0) ⟶ (0, 0)`. -/
theorem not_full_forget [Nontrivial R] : ¬ (forget R δ).Full := by
  intro hF
  have h₀ : (TLCat.cap : (TLCat.of 2 : TLCat R δ) ⟶ TLCat.of 0) = 0 := by
    obtain ⟨f, hf⟩ := (forget R δ).map_surjective (X := mk 2 0) (Y := mk 0 0) TLCat.cap
    have := subsingleton_hom_of_ne (X := (mk 2 0 : TLDetCat R δ)) (Y := mk 0 0) (by simp)
    rw [← hf, Subsingleton.elim f 0, Functor.map_zero]
    -- The objects `(forget R δ).obj (mk n a)` and `of n` agree by definition.
    rfl
  rw [TLCat.cap_eq_diagBasis] at h₀
  exact TLCat.diagBasis_ne_zero _ h₀

/-! ### The parity as a monoidal involution of the identity functor -/

variable (R δ) in
/-- The **parity** of the determinant-graded Temperley–Lieb category: the endomorphism `(-1) ^ n` of
`(n, a)`. The forgetful functor sends it to `TauCeti.TLCat.parity` (`forget_map_parity_app`). -/
noncomputable def parity : 𝟭 (TLDetCat R δ) ⟶ 𝟭 (TLDetCat R δ) where
  app X := ((-1) ^ X.strands : ℤˣ) • 𝟙 X
  naturality _ _ f := (forget R δ).map_injective <| by
    have h := (TLCat.parity R δ).naturality f.hom.hom
    simp only [TLCat.parity_app] at h
    -- The forgetful functor is the identity on scalar multiples and on identities, by definition.
    exact h

@[simp]
theorem parity_app (X : TLDetCat R δ) : (parity R δ).app X = ((-1) ^ X.strands : ℤˣ) • 𝟙 X := (rfl)

/-- The forgetful functor sends the parity to the parity of the Temperley–Lieb category. -/
theorem forget_map_parity_app (X : TLDetCat R δ) :
    (forget R δ).map ((parity R δ).app X) = (TLCat.parity R δ).app ((forget R δ).obj X) := by
  rw [parity_app, TLCat.parity_app]
  -- The forgetful functor is the identity on scalar multiples and on identities, by definition.
  rfl

@[simp]
theorem parity_comp_parity : parity R δ ≫ parity R δ = 𝟙 _ := by
  ext X : 2
  simp only [NatTrans.comp_app, parity_app, Linear.comp_units_smul, Category.comp_id, smul_smul,
    Int.units_mul_self, one_smul, NatTrans.id_app, Functor.id_obj]

instance : NatTrans.IsMonoidal (parity R δ) where
  unit := by simp
  tensor X Y := (forget R δ).map_injective <| by
    have h := NatTrans.IsMonoidal.tensor (τ := TLCat.parity R δ) X.obj.obj Y.obj.obj
    simp only [TLCat.parity_app] at h
    -- The forgetful functor is the identity on scalar multiples and on identities, by definition.
    exact h

theorem parity_app_of_even {X : TLDetCat R δ} (h : Even X.strands) :
    (parity R δ).app X = 𝟙 X := by
  rw [parity_app, h.neg_one_pow, one_smul]

theorem parity_app_of_odd {X : TLDetCat R δ} (h : Odd X.strands) :
    (parity R δ).app X = -𝟙 X := by
  rw [parity_app, h.neg_one_pow, Units.neg_smul, one_smul]

end TLDetCat

end TauCeti
