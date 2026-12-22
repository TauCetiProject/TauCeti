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
`(n, a) ⊗ (m, b) = (n + m, a + b)`. It models tensor products of the standard representation of
`GL₂` with powers of the determinant: the cap is a morphism `(2, a) ⟶ (0, a + 1)`.

We define it as the monoidal full subcategory of the homogeneous objects `(of n, d)` of
`TLCat R δ`, with degrees `d : ℤ`, on those with `d` congruent to `n` modulo `2`; the object
`(n, a)` is `(of n, n + 2 * a)`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

variable (R : Type u) [CommRing R] (δ : R)

/-- The homogeneous objects `(of n, d)` of `TLCat R δ` for which `d - n` is even. -/
@[expose]
def isDetGraded : ObjectProperty (HomogeneousObject (TLCat R δ) ℤ) :=
  fun X => Even (X.deg - X.obj.as)

instance : (isDetGraded R δ).IsMonoidal where
  prop_unit := by simp [isDetGraded]
  prop_tensor X Y hX hY := by
    have h : Even (X.deg + Y.deg - ((X.obj.as + Y.obj.as : ℕ) : ℤ)) := by
      have := Even.add hX hY
      grind
    exact h

/-- The **determinant-graded Temperley–Lieb category**. -/
abbrev TLDetCat : Type := (isDetGraded R δ).FullSubcategory

namespace TLDetCat

variable {R δ}

/-- The object `(n, a)`: `n` strands and the `a`-th power of the determinant. -/
@[expose, simps]
def mk (n : ℕ) (a : ℤ) : TLDetCat R δ where
  obj := ⟨TLCat.of n, n + 2 * a⟩
  property := by simp [isDetGraded]

/-- The number of strands of an object. -/
@[expose]
def strands (X : TLDetCat R δ) : ℕ := X.obj.obj.as

/-- The power of the determinant in an object. -/
@[expose]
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

/-- The objects of the category are the pairs in `ℕ × ℤ`. -/
@[expose, simps]
def objEquiv : TLDetCat R δ ≃ ℕ × ℤ where
  toFun X := (X.strands, X.det)
  invFun p := mk p.1 p.2
  left_inv := mk_strands_det
  right_inv p := by simp

/-- The tensor product is `(n, a) ⊗ (m, b) = (n + m, a + b)`. -/
theorem mk_tensor_mk (n m : ℕ) (a b : ℤ) :
    (mk n a ⊗ mk m b : TLDetCat R δ) = mk (n + m) (a + b) := by
  refine ObjectProperty.FullSubcategory.ext (HomogeneousObject.ext rfl ?_)
  -- The degree of a tensor product is the sum of the degrees, by definition.
  change ((n : ℤ) + 2 * a) + (m + 2 * b) = ((n + m : ℕ) : ℤ) + 2 * (a + b)
  push_cast
  ring

theorem tensorUnit_eq : 𝟙_ (TLDetCat R δ) = mk 0 0 := by
  refine ObjectProperty.FullSubcategory.ext (HomogeneousObject.ext rfl ?_)
  simp [mk]

/-- The morphisms `(n, a) ⟶ (m, b)` with `n + 2 * a = m + 2 * b` are those from `of n` to `of m`. -/
@[expose, simps]
noncomputable def homEquiv {n m : ℕ} {a b : ℤ} (h : (n : ℤ) + 2 * a = m + 2 * b) :
    ((mk n a : TLDetCat R δ) ⟶ mk m b) ≃ₗ[R] ((TLCat.of n : TLCat R δ) ⟶ TLCat.of m) where
  toFun f := f.hom.hom
  invFun f := ObjectProperty.homMk (HomogeneousObject.homMk f h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- There is only the zero morphism `(n, a) ⟶ (m, b)` when `n + 2 * a ≠ m + 2 * b`. -/
theorem subsingleton_hom {n m : ℕ} {a b : ℤ} (h : (n : ℤ) + 2 * a ≠ m + 2 * b) :
    Subsingleton ((mk n a : TLDetCat R δ) ⟶ mk m b) :=
  ⟨fun f g => ObjectProperty.hom_ext _ ((HomogeneousObject.subsingleton_hom h).elim f.hom g.hom)⟩

/-- The endomorphisms of `(n, a)` are those of `of n`. -/
@[expose, simps! apply]
noncomputable def endAlgEquiv (n : ℕ) (a : ℤ) :
    End (mk n a : TLDetCat R δ) ≃ₐ[R] End (TLCat.of n : TLCat R δ) :=
  AlgEquiv.ofLinearEquiv
    { toFun f := End.of f.asHom.hom.hom
      invFun g := End.of ((homEquiv rfl).symm g.asHom)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl } fun _ _ => rfl

/-- The endomorphisms of the power `(0, a)` of the determinant are the scalars. -/
noncomputable def endZeroAlgEquiv (a : ℤ) : End (mk 0 a : TLDetCat R δ) ≃ₐ[R] R :=
  (endAlgEquiv 0 a).trans TLCat.endZeroAlgEquiv

@[simp]
theorem endZeroAlgEquiv_symm_apply (a : ℤ) (r : R) :
    (endZeroAlgEquiv a).symm r = algebraMap R (End (mk 0 a : TLDetCat R δ)) r :=
  (endZeroAlgEquiv a).symm.commutes r

/-- The cap `(2, a) ⟶ (0, a + 1)`. -/
@[expose]
noncomputable def cap (a : ℤ) : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1) :=
  (homEquiv (by push_cast; ring)).symm TLCat.cap

/-- The cup `(0, a + 1) ⟶ (2, a)`. -/
@[expose]
noncomputable def cup (a : ℤ) : (mk 0 (a + 1) : TLDetCat R δ) ⟶ mk 2 a :=
  (homEquiv (by push_cast; ring)).symm TLCat.cup

@[simp]
theorem cap_hom_hom (a : ℤ) :
    (cap a : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1)).hom.hom = TLCat.cap := (rfl)

@[simp]
theorem cup_hom_hom (a : ℤ) :
    (cup a : (mk 0 (a + 1) : TLDetCat R δ) ⟶ mk 2 a).hom.hom = TLCat.cup := (rfl)

/-- Every morphism `(2, a) ⟶ (0, a + 1)` is a multiple of the cap. -/
theorem span_cap (a : ℤ) :
    Submodule.span R {(cap a : (mk 2 a : TLDetCat R δ) ⟶ mk 0 (a + 1))} = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f => Submodule.mem_span_singleton.mpr ?_
  have : Subsingleton (PlanarMatching (2 + 0)) := PlanarMatching.subsingleton_of_le_two le_rfl
  let b := TLCat.diagBasis (TLCat.of 2 : TLCat R δ) (TLCat.of 0)
  refine ⟨b.repr f.hom.hom TLDiagram.cap.matching,
    ObjectProperty.hom_ext _ (HomogeneousObject.hom_ext ?_)⟩
  have h := (Fintype.sum_subsingleton (fun x => b.repr f.hom.hom x • b x)
    TLDiagram.cap.matching).symm.trans (b.sum_repr f.hom.hom)
  exact (congrArg (b.repr f.hom.hom TLDiagram.cap.matching • ·) TLCat.cap_eq_diagBasis).trans h

/-- A closed circle evaluates to `δ` in every degree. -/
@[simp]
theorem cup_comp_cap (a : ℤ) :
    cup a ≫ cap a = δ • 𝟙 (mk 0 (a + 1) : TLDetCat R δ) :=
  ObjectProperty.hom_ext _ (HomogeneousObject.hom_ext TLCat.cup_comp_cap)

/-- A closed circle to the right of an object `X` also evaluates to `δ`. -/
theorem whiskerLeft_cup_comp_cap (X : TLDetCat R δ) (a : ℤ) :
    X ◁ (cup a ≫ cap a) = δ • 𝟙 (X ⊗ mk 0 (a + 1)) := by
  rw [cup_comp_cap, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]

/-- A closed circle to the left of an object `X` also evaluates to `δ`. -/
theorem cup_comp_cap_whiskerRight (X : TLDetCat R δ) (a : ℤ) :
    (cup a ≫ cap a) ▷ X = δ • 𝟙 (mk 0 (a + 1) ⊗ X) := by
  rw [cup_comp_cap, MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- The object `(0, a)` is invertible, with inverse `(0, -a)`. -/
theorem mk_zero_tensor_mk_zero_neg (a : ℤ) :
    (mk 0 a ⊗ mk 0 (-a) : TLDetCat R δ) = 𝟙_ (TLDetCat R δ) := by
  rw [mk_tensor_mk, tensorUnit_eq, add_neg_cancel]

/-- The object `(0, a)` is invertible, with inverse `(0, -a)`. -/
theorem mk_zero_neg_tensor_mk_zero (a : ℤ) :
    (mk 0 (-a) ⊗ mk 0 a : TLDetCat R δ) = 𝟙_ (TLDetCat R δ) := by
  rw [mk_tensor_mk, tensorUnit_eq, neg_add_cancel]

variable (R δ) in
/-- The functor to the Temperley–Lieb category that forgets the power of the determinant. It is
faithful and monoidal. -/
noncomputable abbrev forget : TLDetCat R δ ⥤ TLCat R δ :=
  (isDetGraded R δ).ι ⋙ HomogeneousObject.forget _ ℤ

/-- The forgetful functor sends the cap to the cap. -/
theorem forget_map_cap (a : ℤ) : (forget R δ).map (cap a) = TLCat.cap := cap_hom_hom a

/-- The forgetful functor sends the cup to the cup. -/
theorem forget_map_cup (a : ℤ) : (forget R δ).map (cup a) = TLCat.cup := cup_hom_hom a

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
