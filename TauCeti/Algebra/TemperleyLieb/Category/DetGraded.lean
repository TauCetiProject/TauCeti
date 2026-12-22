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
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

namespace TLCat

/-- Every morphism `of 2 ⟶ of 0` is a multiple of the cap. -/
theorem span_cap {R : Type u} [CommRing R] {δ : R} :
    Submodule.span R {(cap : (of 2 : TLCat R δ) ⟶ of 0)} = ⊤ := by
  have : Subsingleton (PlanarMatching (2 + 0)) := PlanarMatching.subsingleton_of_le_two le_rfl
  have h : Set.range (diagBasis (of 2 : TLCat R δ) (of 0)) = {cap} := by
    rw [cap_eq_diagBasis]
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact congrArg _ (Subsingleton.elim x _)
  rw [← h]
  exact (diagBasis (of 2 : TLCat R δ) (of 0)).span_eq

end TLCat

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

/-- The power of the determinant in an object. -/
def det (X : TLDetCat R δ) : ℤ := (X.obj.deg - X.strands) / 2

@[simp]
theorem strands_mk (n : ℕ) (a : ℤ) : (mk n a : TLDetCat R δ).strands = n := (rfl)

@[simp]
theorem det_mk (n : ℕ) (a : ℤ) : (mk n a : TLDetCat R δ).det = a := by
  simp [det]

/-- Every object is `(n, a)` for its number of strands `n` and its power `a`. -/
@[simp]
theorem mk_strands_det (X : TLDetCat R δ) : mk X.strands X.det = X := by
  obtain ⟨⟨⟨n⟩, d⟩, h⟩ := X
  have h' : 2 ∣ d - (n : ℤ) := even_iff_two_dvd.mp h
  simp only [mk, strands, det, ObjectProperty.FullSubcategory.mk.injEq,
    HomogeneousObject.mk.injEq]
  exact ⟨trivial, by rw [Int.mul_ediv_cancel' h']; ring⟩

/-- The degree of the homogeneous object underlying `(n, a)` is `n + 2 * a`. -/
theorem obj_deg (X : TLDetCat R δ) : X.obj.deg = X.strands + 2 * X.det :=
  (congrArg (fun Y : TLDetCat R δ => Y.obj.deg) (mk_strands_det X)).symm

/-- Two objects are equal if they have the same number of strands and the same power. -/
@[ext]
theorem ext {X Y : TLDetCat R δ} (h₁ : X.strands = Y.strands) (h₂ : X.det = Y.det) : X = Y := by
  rw [← mk_strands_det X, ← mk_strands_det Y, h₁, h₂]

@[simp]
theorem mk_inj {n m : ℕ} {a b : ℤ} : (mk n a : TLDetCat R δ) = mk m b ↔ n = m ∧ a = b :=
  ⟨fun h => ⟨by simpa using congrArg strands h, by simpa using congrArg det h⟩, by
    rintro ⟨rfl, rfl⟩
    rfl⟩

/-- The objects of the category are the pairs in `ℕ × ℤ`. -/
def objEquiv : TLDetCat R δ ≃ ℕ × ℤ where
  toFun X := (X.strands, X.det)
  invFun p := mk p.1 p.2
  left_inv := mk_strands_det
  right_inv p := by simp

@[simp]
theorem objEquiv_apply (X : TLDetCat R δ) : objEquiv X = (X.strands, X.det) := (rfl)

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
theorem det_tensorObj (X Y : TLDetCat R δ) : (X ⊗ Y).det = X.det + Y.det := by
  rw [← mk_strands_det X, ← mk_strands_det Y, mk_tensor_mk, det_mk, det_mk, det_mk]

@[simp]
theorem strands_tensorUnit : (𝟙_ (TLDetCat R δ)).strands = 0 := (rfl)

@[simp]
theorem det_tensorUnit : (𝟙_ (TLDetCat R δ)).det = 0 := by
  rw [tensorUnit_eq, det_mk]

/-- The morphisms `(n, a) ⟶ (m, b)` with `n + 2 * a = m + 2 * b` are those from `of n` to `of m`. -/
noncomputable def homLinearEquiv {n m : ℕ} {a b : ℤ} (h : (n : ℤ) + 2 * a = m + 2 * b) :
    ((mk n a : TLDetCat R δ) ⟶ mk m b) ≃ₗ[R] ((TLCat.of n : TLCat R δ) ⟶ TLCat.of m) where
  toFun f := f.hom.hom
  invFun g := ObjectProperty.homMk (HomogeneousObject.homMk g h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem homLinearEquiv_apply {n m : ℕ} {a b : ℤ} (h : (n : ℤ) + 2 * a = m + 2 * b)
    (f : (mk n a : TLDetCat R δ) ⟶ mk m b) : homLinearEquiv h f = f.hom.hom := (rfl)

@[simp]
theorem homLinearEquiv_symm_apply_hom_hom {n m : ℕ} {a b : ℤ}
    (h : (n : ℤ) + 2 * a = m + 2 * b) (f : (TLCat.of n : TLCat R δ) ⟶ TLCat.of m) :
    ((homLinearEquiv h).symm f).hom.hom = f := (rfl)

/-- There is only the zero morphism `(n, a) ⟶ (m, b)` when `n + 2 * a ≠ m + 2 * b`. -/
theorem subsingleton_hom {n m : ℕ} {a b : ℤ} (h : (n : ℤ) + 2 * a ≠ m + 2 * b) :
    Subsingleton ((mk n a : TLDetCat R δ) ⟶ mk m b) :=
  ⟨fun f g => ObjectProperty.hom_ext _ ((HomogeneousObject.subsingleton_hom h).elim f.hom g.hom)⟩

/-- The endomorphisms of `(n, a)` are those of `of n`. -/
noncomputable def endAlgEquiv (n : ℕ) (a : ℤ) :
    End (mk n a : TLDetCat R δ) ≃ₐ[R] End (TLCat.of n : TLCat R δ) :=
  AlgEquiv.ofLinearEquiv
    { toFun f := End.of f.asHom.hom.hom
      invFun g := End.of (ObjectProperty.homMk (HomogeneousObject.homMk g.asHom rfl))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl } fun _ _ => rfl

@[simp]
theorem endAlgEquiv_apply (n : ℕ) (a : ℤ) (f : End (mk n a : TLDetCat R δ)) :
    endAlgEquiv n a f = End.of f.asHom.hom.hom := (rfl)

@[simp]
theorem endAlgEquiv_symm_apply_asHom_hom_hom (n : ℕ) (a : ℤ)
    (g : End (TLCat.of n : TLCat R δ)) :
    ((endAlgEquiv n a).symm g).asHom.hom.hom = g.asHom := (rfl)

/-- The endomorphisms of the power `(0, a)` of the determinant are the scalars. -/
noncomputable def endZeroAlgEquiv (a : ℤ) : End (mk 0 a : TLDetCat R δ) ≃ₐ[R] R :=
  (endAlgEquiv 0 a).trans TLCat.endZeroAlgEquiv

@[simp]
theorem endZeroAlgEquiv_symm_apply (a : ℤ) (r : R) :
    (endZeroAlgEquiv a).symm r = algebraMap R (End (mk 0 a : TLDetCat R δ)) r :=
  (endZeroAlgEquiv a).symm.commutes r

/-- The cap `(2, a) ⟶ (0, a + 1)`. -/
noncomputable def cap (a : ℤ) : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1) :=
  (homLinearEquiv (by push_cast; ring)).symm TLCat.cap

/-- The cup `(0, a + 1) ⟶ (2, a)`. -/
noncomputable def cup (a : ℤ) : (mk 0 (a + 1) : TLDetCat R δ) ⟶ mk 2 a :=
  (homLinearEquiv (by push_cast; ring)).symm TLCat.cup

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
  rw [cap, ← LinearEquiv.coe_toLinearMap, ← Set.image_singleton, ← Submodule.map_span,
    TLCat.span_cap, Submodule.map_top, LinearEquiv.range]

/-- A closed circle evaluates to `δ` in every degree. -/
@[simp]
theorem cup_comp_cap (a : ℤ) :
    cup a ≫ cap a = δ • 𝟙 (mk 0 (a + 1) : TLDetCat R δ) :=
  ObjectProperty.hom_ext _ <| HomogeneousObject.hom_ext <|
    (congrArg₂ (· ≫ ·) (cup_hom_hom a) (cap_hom_hom a)).trans TLCat.cup_comp_cap

/-- `(0, a) ⊗ (0, -a)` is the unit object. -/
theorem mk_zero_tensor_mk_zero_neg (a : ℤ) :
    (mk 0 a ⊗ mk 0 (-a) : TLDetCat R δ) = 𝟙_ (TLDetCat R δ) := by
  rw [mk_tensor_mk, tensorUnit_eq, add_neg_cancel]

/-- `(0, -a) ⊗ (0, a)` is the unit object. -/
theorem mk_zero_neg_tensor_mk_zero (a : ℤ) :
    (mk 0 (-a) ⊗ mk 0 a : TLDetCat R δ) = 𝟙_ (TLDetCat R δ) := by
  rw [mk_tensor_mk, tensorUnit_eq, neg_add_cancel]

variable (R δ) in
/-- The functor to the Temperley–Lieb category that forgets the power of the determinant. It is
faithful and monoidal. -/
noncomputable abbrev forget : TLDetCat R δ ⥤ TLCat R δ :=
  (isDetGraded R δ).ι ⋙ HomogeneousObject.forget _ ℤ

/-- The forgetful functor sends `(n, a)` to `of n`. -/
theorem forget_obj (X : TLDetCat R δ) : (forget R δ).obj X = TLCat.of X.strands := rfl

/-- Over a nontrivial ring the forgetful functor is not full: the cap `of 2 ⟶ of 0` is not the image
of a morphism `(2, 0) ⟶ (0, 0)`. -/
theorem not_full_forget [Nontrivial R] : ¬ (forget R δ).Full := by
  intro hF
  have h₀ : (TLCat.cap : (TLCat.of 2 : TLCat R δ) ⟶ TLCat.of 0) = 0 := by
    obtain ⟨f, hf⟩ := (forget R δ).map_surjective (X := mk 2 0) (Y := mk 0 0) TLCat.cap
    have := subsingleton_hom (R := R) (δ := δ) (n := 2) (m := 0) (a := 0) (b := 0) (by simp)
    rw [← hf, Subsingleton.elim f 0, Functor.map_zero]
    -- The objects `(forget R δ).obj (mk n a)` and `of n` agree by definition.
    rfl
  rw [TLCat.cap_eq_diagBasis] at h₀
  exact (TLCat.diagBasis _ _).ne_zero _ h₀

end TLDetCat

end TauCeti
