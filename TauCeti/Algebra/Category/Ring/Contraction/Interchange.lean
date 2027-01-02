/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Contraction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.CategoryTheory.Functor.EpiMono
import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Exchange of variables for `NF` and `LF`

For a functor `F` from rings to an abelian category and an additive monoid `M`, the contraction of
the functor `R ↦ F(R[M])` is `R ↦ LF(R[M])`, because `R[M][T;T⁻¹] ≅ R[T;T⁻¹][M]` compatibly with
the two charts. For `M = ℕ` this gives the interchange `L(NF) ≅ N(LF)` of the two
constructions. It identifies, for instance, `NK₋₁` with the contraction of `NK₀`.

## Main definitions

* `CategoryTheory.Functor.addMonoidAlgebraComm`: the natural isomorphism `F(R[M][N]) ≅ F(R[N][M])`.
* `CategoryTheory.Functor.contractionAddMonoidAlgebraIso`: the contraction of `R ↦ F(R[M])` is
  `R ↦ LF(R[M])`.
* `CategoryTheory.Functor.contractionNilPartIso`, `TauCeti.nilPartCompContractionIso`: the
  isomorphism `L(NF) ≅ N(LF)`, for one functor and naturally in the functor.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145 (2013),
  Chapter III, Section 4.
-/

public section

noncomputable section

open CategoryTheory Limits RingCat

universe u v w

variable {A : Type w} [Category.{v} A]

namespace CategoryTheory.Functor

/-! ### Exchanging variables -/

section Comm

variable (F : RingCat.{u} ⥤ A) (M N : Type) [AddMonoid M] [AddMonoid N]

/-- The natural isomorphism `F(R[M][N]) ≅ F(R[N][M])`. -/
def addMonoidAlgebraComm :
    addMonoidAlgebraFunctor M ⋙ addMonoidAlgebraFunctor N ⋙ F ≅
      addMonoidAlgebraFunctor N ⋙ addMonoidAlgebraFunctor M ⋙ F :=
  isoWhiskerRight (RingCat.addMonoidAlgebraComm M N) F

@[simp]
theorem addMonoidAlgebraComm_hom_app (R : RingCat.{u}) :
    (F.addMonoidAlgebraComm M N).hom.app R =
      F.map ((RingCat.addMonoidAlgebraComm M N).hom.app R) :=
  (rfl)

@[simp]
theorem addMonoidAlgebraComm_inv_app (R : RingCat.{u}) :
    (F.addMonoidAlgebraComm M N).inv.app R =
      F.map ((RingCat.addMonoidAlgebraComm M N).inv.app R) :=
  (rfl)

/-- The inverse of an exchange of variables is the exchange in the other order. -/
theorem addMonoidAlgebraComm_symm :
    (F.addMonoidAlgebraComm M N).symm = F.addMonoidAlgebraComm N M := by
  ext R
  rw [Iso.symm_hom, addMonoidAlgebraComm_inv_app, addMonoidAlgebraComm_hom_app,
    ← RingCat.addMonoidAlgebraComm_symm, Iso.symm_inv]

/-- Exchanging variables turns the constants for `R ↦ F(R[M])` into those for `F`. -/
@[reassoc (attr := simp)]
theorem toPolynomial_addMonoidAlgebraComm_hom :
    (addMonoidAlgebraFunctor M ⋙ F).toPolynomial ≫ (F.addMonoidAlgebraComm ℕ M).hom =
      whiskerLeft (addMonoidAlgebraFunctor M) F.toPolynomial := by
  ext R
  simpa using congrArg F.map
    (map_addMonoidAlgebraC_app_comp_addMonoidAlgebraComm_hom_app M ℕ R)

/-- Exchanging variables turns the constants for `F` at `R[M]` into those for `R ↦ F(R[M])`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_toPolynomial_addMonoidAlgebraComm_hom :
    whiskerLeft (addMonoidAlgebraFunctor M) F.toPolynomial ≫ (F.addMonoidAlgebraComm M ℕ).hom =
      (addMonoidAlgebraFunctor M ⋙ F).toPolynomial := by
  rw [← F.toPolynomial_addMonoidAlgebraComm_hom, Category.assoc, ← F.addMonoidAlgebraComm_symm ℕ M,
    Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

/-- Exchanging variables turns evaluation at zero for `F` at `R[M]` into that for
`R ↦ F(R[M])`. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraComm_hom_whiskerLeft_evalPolynomial :
    (F.addMonoidAlgebraComm ℕ M).hom ≫ whiskerLeft (addMonoidAlgebraFunctor M) F.evalPolynomial =
      (addMonoidAlgebraFunctor M ⋙ F).evalPolynomial := by
  ext R
  simpa using congrArg F.map
    (addMonoidAlgebraComm_hom_app_comp_polynomialConstantCoeff_app M R)

/-- Exchanging variables turns evaluation at zero for `R ↦ F(R[M])` into that for `F`. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraComm_hom_evalPolynomial :
    (F.addMonoidAlgebraComm M ℕ).hom ≫ (addMonoidAlgebraFunctor M ⋙ F).evalPolynomial =
      whiskerLeft (addMonoidAlgebraFunctor M) F.evalPolynomial := by
  rw [← F.addMonoidAlgebraComm_hom_whiskerLeft_evalPolynomial, ← F.addMonoidAlgebraComm_symm ℕ M,
    Iso.symm_hom, Iso.inv_hom_id_assoc]

variable {N} in
/-- The exchange of variables `F(R[N][M]) ≅ F(R[M][N])` is natural in the inner monoid `N`. In
particular it turns the charts for `R ↦ F(R[M])` into those for `F`. -/
@[reassoc]
theorem whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom {N' : Type} [AddMonoid N']
    (g : N →+ N') :
    whiskerRight (addMonoidAlgebraMap g) (addMonoidAlgebraFunctor M ⋙ F) ≫
        (F.addMonoidAlgebraComm N' M).hom =
      (F.addMonoidAlgebraComm N M).hom ≫
        whiskerLeft (addMonoidAlgebraFunctor M) (whiskerRight (addMonoidAlgebraMap g) F) := by
  ext R
  simpa using congrArg F.map
    (map_addMonoidAlgebraMap_app_comp_addMonoidAlgebraComm_hom_app M g R)

end Comm

open TauCeti

variable [Abelian A]

/-! ### Exchanging the contraction with a monoid algebra extension -/

section Comm

variable (F : RingCat.{u} ⥤ A) {G : RingCat.{u} ⥤ A} (M : Type) [AddMonoid M]

/-- A chart for `F`, applied to `R[M]`, vanishes in the contraction of `R ↦ F(R[M])`. -/
private theorem whiskerLeft_chart_comp_inv_contractionπ (g : ℕ →+ ℤ)
    (hg : Functor.whiskerRight (addMonoidAlgebraMap g) (addMonoidAlgebraFunctor M ⋙ F) ≫
      contractionπ (addMonoidAlgebraFunctor M ⋙ F) = 0) :
    Functor.whiskerLeft (addMonoidAlgebraFunctor M)
        (Functor.whiskerRight (addMonoidAlgebraMap g) F) ≫
      (F.addMonoidAlgebraComm ℤ M).inv ≫ contractionπ (addMonoidAlgebraFunctor M ⋙ F) = 0 := by
  rw [← cancel_epi (F.addMonoidAlgebraComm ℕ M).hom, comp_zero,
    ← F.whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom_assoc, Iso.hom_inv_id_assoc, hg]

/-- A chart for `R ↦ F(R[M])` vanishes in `LF(R[M])` after the exchange of variables. -/
private theorem chart_comp_hom_whiskerLeft_contractionπ (g : ℕ →+ ℤ)
    (hg : Functor.whiskerRight (addMonoidAlgebraMap g) F ≫ contractionπ F = 0) :
    Functor.whiskerRight (addMonoidAlgebraMap g) (addMonoidAlgebraFunctor M ⋙ F) ≫
      (F.addMonoidAlgebraComm ℤ M).hom ≫
        Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F) = 0 := by
  rw [F.whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom_assoc, ← Functor.whiskerLeft_comp,
    hg, Functor.whiskerLeft_zero, comp_zero]

/-- The sequence defining `LF(R[M])` is exact. -/
private theorem exact_whiskerLeft_contractionπ :
    (ShortComplex.mk (Functor.whiskerLeft (addMonoidAlgebraFunctor M) (laurentSequence F).g)
      (Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F)) (by
        rw [← Functor.whiskerLeft_comp, laurentSequence_g_contractionπ,
          Functor.whiskerLeft_zero])).Exact :=
  -- By definition, `whiskeringLeft` sends `α` to `whiskerLeft _ α` (`whiskeringLeft_obj_map`).
  (exact_laurentSequence_g_contractionπ F).map
    ((Functor.whiskeringLeft _ _ A).obj (addMonoidAlgebraFunctor M))

private theorem whiskerLeft_laurentSequence_g_comp :
    Functor.whiskerLeft (addMonoidAlgebraFunctor M) (laurentSequence F).g ≫
      (F.addMonoidAlgebraComm ℤ M).inv ≫ contractionπ (addMonoidAlgebraFunctor M ⋙ F) = 0 := by
  rw [laurentSequence_g_eq, Functor.whiskerLeft_sub, Functor.whiskerLeft_comp,
    Functor.whiskerLeft_comp, Preadditive.sub_comp, Category.assoc, Category.assoc,
    whiskerLeft_chart_comp_inv_contractionπ F M _ polynomialToLaurent_contractionπ,
    whiskerLeft_chart_comp_inv_contractionπ F M _ polynomialToLaurentInv_contractionπ,
    comp_zero, comp_zero, sub_zero]

/-- The inverse of the exchange of variables for the contraction. -/
private def contractionAddMonoidAlgebraInv :
    addMonoidAlgebraFunctor M ⋙ (contraction A).obj F ⟶
      (contraction A).obj (addMonoidAlgebraFunctor M ⋙ F) :=
  (exact_whiskerLeft_contractionπ F M).desc
    ((F.addMonoidAlgebraComm ℤ M).inv ≫ contractionπ (addMonoidAlgebraFunctor M ⋙ F))
    (whiskerLeft_laurentSequence_g_comp F M)

private theorem whiskerLeft_contractionπ_inv :
    Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F) ≫
        contractionAddMonoidAlgebraInv F M =
      (F.addMonoidAlgebraComm ℤ M).inv ≫ contractionπ (addMonoidAlgebraFunctor M ⋙ F) :=
  (exact_whiskerLeft_contractionπ F M).g_desc _ _

/-- **Exchange of variables for the contraction**: applied to the functor `R ↦ F(R[M])`, it gives
`R ↦ LF(R[M])`. -/
def contractionAddMonoidAlgebraIso :
    (contraction A).obj (addMonoidAlgebraFunctor M ⋙ F) ≅
      addMonoidAlgebraFunctor M ⋙ (contraction A).obj F where
  hom := contractionDesc ((F.addMonoidAlgebraComm ℤ M).hom ≫
      Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F))
    (chart_comp_hom_whiskerLeft_contractionπ F M _ polynomialToLaurent_contractionπ)
    (chart_comp_hom_whiskerLeft_contractionπ F M _ polynomialToLaurentInv_contractionπ)
  inv := contractionAddMonoidAlgebraInv F M
  hom_inv_id := by
    rw [← cancel_epi (contractionπ _), contractionπ_contractionDesc_assoc, Category.assoc,
      whiskerLeft_contractionπ_inv, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F)),
      ← Category.assoc, whiskerLeft_contractionπ_inv, Category.assoc,
      contractionπ_contractionDesc, Iso.inv_hom_id_assoc, Category.comp_id]

@[reassoc (attr := simp)]
theorem contractionπ_contractionAddMonoidAlgebraIso_hom :
    contractionπ (addMonoidAlgebraFunctor M ⋙ F) ≫ (contractionAddMonoidAlgebraIso F M).hom =
      (F.addMonoidAlgebraComm ℤ M).hom ≫
        Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F) :=
  contractionπ_contractionDesc _ _ _

@[reassoc (attr := simp)]
theorem whiskerLeft_contractionπ_contractionAddMonoidAlgebraIso_inv :
    Functor.whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F) ≫
        (contractionAddMonoidAlgebraIso F M).inv =
      (F.addMonoidAlgebraComm ℤ M).inv ≫ contractionπ (addMonoidAlgebraFunctor M ⋙ F) :=
  whiskerLeft_contractionπ_inv F M

variable {F} in
/-- The exchange of variables for the contraction is natural in the functor. -/
@[reassoc]
theorem contractionAddMonoidAlgebraIso_hom_naturality (α : F ⟶ G) :
    (contraction A).map (Functor.whiskerLeft (addMonoidAlgebraFunctor M) α) ≫
        (contractionAddMonoidAlgebraIso G M).hom =
      (contractionAddMonoidAlgebraIso F M).hom ≫
        Functor.whiskerLeft (addMonoidAlgebraFunctor M) ((contraction A).map α) := by
  rw [← cancel_epi (contractionπ _), contractionπ_naturality_assoc,
    contractionπ_contractionAddMonoidAlgebraIso_hom,
    contractionπ_contractionAddMonoidAlgebraIso_hom_assoc, ← Functor.whiskerLeft_comp,
    contractionπ_naturality, Functor.whiskerLeft_comp]
  ext R
  simp

/-- The exchange of variables for the contraction turns the map induced by `F(R) → F(R[X])` into
the corresponding map of `LF`. -/
@[reassoc (attr := simp)]
theorem map_toPolynomial_contractionAddMonoidAlgebraIso_hom :
    (contraction A).map F.toPolynomial ≫ (contractionAddMonoidAlgebraIso F ℕ).hom =
      ((contraction A).obj F).toPolynomial := by
  rw [← cancel_epi (contractionπ _), contractionπ_naturality_assoc,
    contractionπ_contractionAddMonoidAlgebraIso_hom,
    F.whiskerLeft_toPolynomial_addMonoidAlgebraComm_hom_assoc, Functor.toPolynomial_naturality]

/-- The exchange of variables for the contraction turns evaluation at zero for `LF` into the map
induced by evaluation at zero `F(R[X]) → F(R)`. -/
@[reassoc (attr := simp)]
theorem contractionAddMonoidAlgebraIso_hom_evalPolynomial :
    (contractionAddMonoidAlgebraIso F ℕ).hom ≫ ((contraction A).obj F).evalPolynomial =
      (contraction A).map F.evalPolynomial := by
  rw [← cancel_epi (contractionπ _), contractionπ_contractionAddMonoidAlgebraIso_hom_assoc,
    Functor.evalPolynomial_naturality, F.addMonoidAlgebraComm_hom_evalPolynomial_assoc,
    contractionπ_naturality]

end Comm

/-! ### The interchange of `N` and `L` -/

section Interchange

variable (F : RingCat.{u} ⥤ A)

@[reassoc]
private theorem toPolynomial_contractionAddMonoidAlgebraIso_inv :
    ((contraction A).obj F).toPolynomial ≫ (contractionAddMonoidAlgebraIso F ℕ).inv =
      (contraction A).map F.toPolynomial := by
  rw [Iso.comp_inv_eq, map_toPolynomial_contractionAddMonoidAlgebraIso_hom]

/-- **The interchange of `N` and `L`**: the contraction of `NF` is the `N`-part of `LF`. -/
def contractionNilPartIso :
    (contraction A).obj ((nilPart A).obj F) ≅ (nilPart A).obj ((contraction A).obj F) where
  hom := (contraction A).map (nilPartι F) ≫ (contractionAddMonoidAlgebraIso F ℕ).hom ≫
    nilPartπ ((contraction A).obj F)
  inv := nilPartι ((contraction A).obj F) ≫ (contractionAddMonoidAlgebraIso F ℕ).inv ≫
    (contraction A).map (nilPartπ F)
  hom_inv_id := by
    simp [nilPartπ_nilPartι_assoc, toPolynomial_contractionAddMonoidAlgebraIso_inv_assoc,
      ← Functor.map_comp]
  inv_hom_id := by
    simp only [Category.assoc, ← Functor.map_comp_assoc, nilPartπ_nilPartι]
    simp

/-- On classes, the interchange of `N` and `L` is the exchange of variables
`F(R[T;T⁻¹][X]) ≅ F(R[X][T;T⁻¹])`. -/
@[reassoc (attr := simp)]
theorem map_nilPartπ_contractionNilPartIso_hom :
    (contraction A).map (nilPartπ F) ≫ (contractionNilPartIso F).hom =
      (contractionAddMonoidAlgebraIso F ℕ).hom ≫ nilPartπ ((contraction A).obj F) := by
  simp only [contractionNilPartIso, ← Functor.map_comp_assoc, nilPartπ_nilPartι]
  simp

/-- On classes, the inverse of the interchange of `N` and `L` is the exchange of variables
`F(R[X][T;T⁻¹]) ≅ F(R[T;T⁻¹][X])`. -/
@[reassoc (attr := simp)]
theorem nilPartπ_contractionNilPartIso_inv :
    nilPartπ ((contraction A).obj F) ≫ (contractionNilPartIso F).inv =
      (contractionAddMonoidAlgebraIso F ℕ).inv ≫ (contraction A).map (nilPartπ F) := by
  rw [Iso.comp_inv_eq, Category.assoc, map_nilPartπ_contractionNilPartIso_hom,
    Iso.inv_hom_id_assoc]

/-- In terms of the inclusions of `NF(R)` in `F(R[X])` and of `N(LF)(R)` in `LF(R[X])`, the
interchange of `N` and `L` is the exchange of variables for the contraction. -/
@[reassoc (attr := simp)]
theorem contractionNilPartIso_hom_nilPartι :
    (contractionNilPartIso F).hom ≫ nilPartι ((contraction A).obj F) =
      (contraction A).map (nilPartι F) ≫ (contractionAddMonoidAlgebraIso F ℕ).hom := by
  rw [← cancel_epi ((contraction A).map (nilPartπ F)),
    map_nilPartπ_contractionNilPartIso_hom_assoc, nilPartπ_nilPartι, ← Functor.map_comp_assoc,
    nilPartπ_nilPartι]
  simp

/-- In terms of the inclusions of `NF(R)` in `F(R[X])` and of `N(LF)(R)` in `LF(R[X])`, the inverse
of the interchange of `N` and `L` is the inverse exchange of variables for the contraction. -/
@[reassoc (attr := simp)]
theorem contractionNilPartIso_inv_map_nilPartι :
    (contractionNilPartIso F).inv ≫ (contraction A).map (nilPartι F) =
      nilPartι ((contraction A).obj F) ≫ (contractionAddMonoidAlgebraIso F ℕ).inv := by
  rw [Iso.inv_comp_eq, contractionNilPartIso_hom_nilPartι_assoc, Iso.hom_inv_id, Category.comp_id]

end Interchange

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory.Functor

variable [Abelian A] (F : RingCat.{u} ⥤ A)

variable (A) in
/-- **The interchange of `N` and `L`**, as a natural isomorphism. -/
def nilPartCompContractionIso :
    nilPart.{u} A ⋙ contraction A ≅ contraction A ⋙ nilPart A :=
  NatIso.ofComponents contractionNilPartIso fun {F G} α ↦ by
    have h := contractionAddMonoidAlgebraIso_hom_naturality ℕ α
    have h' := nilPartπ_naturality ((contraction A).map α)
    simp only [contractionNilPartIso, Functor.comp_map, Category.assoc, h']
    rw [← Functor.map_comp_assoc, nilPartι_naturality, Functor.map_comp_assoc, reassoc_of% h]

@[simp]
theorem nilPartCompContractionIso_hom_app :
    (nilPartCompContractionIso A).hom.app F = (contractionNilPartIso F).hom :=
  (rfl)

@[simp]
theorem nilPartCompContractionIso_inv_app :
    (nilPartCompContractionIso A).inv.app F = (contractionNilPartIso F).inv :=
  (rfl)

end TauCeti
