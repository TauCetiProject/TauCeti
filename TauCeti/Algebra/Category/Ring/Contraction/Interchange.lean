/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Contraction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exchange of variables for `NF` and `LF`

For a functor `F` from rings to an abelian category and an additive monoid `M`, the contraction of
the functor `R ↦ F(R[M])` is `R ↦ LF(R[M])`, because `R[M][T;T⁻¹] ≅ R[T;T⁻¹][M]` compatibly with
the two charts. This is natural in `M`. For `M = ℕ` it gives the interchange `L(NF) ≅ N(LF)` of the
two constructions. It identifies, for instance, `NK₋₁` with the contraction of `NK₀`.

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
  simpa [toPolynomial_app] using congrArg F.map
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
theorem addMonoidAlgebraComm_hom_whiskerLeft_polynomialConstantCoeff :
    (F.addMonoidAlgebraComm ℕ M).hom ≫
        whiskerLeft (addMonoidAlgebraFunctor M) F.polynomialConstantCoeff =
      (addMonoidAlgebraFunctor M ⋙ F).polynomialConstantCoeff := by
  ext R
  simpa [polynomialConstantCoeff_app] using congrArg F.map
    (addMonoidAlgebraComm_hom_app_comp_polynomialConstantCoeff_app M R)

/-- Exchanging variables turns evaluation at zero for `R ↦ F(R[M])` into that for `F`. -/
@[reassoc (attr := simp)]
theorem addMonoidAlgebraComm_hom_polynomialConstantCoeff :
    (F.addMonoidAlgebraComm M ℕ).hom ≫ (addMonoidAlgebraFunctor M ⋙ F).polynomialConstantCoeff =
      whiskerLeft (addMonoidAlgebraFunctor M) F.polynomialConstantCoeff := by
  rw [← F.addMonoidAlgebraComm_hom_whiskerLeft_polynomialConstantCoeff,
    ← F.addMonoidAlgebraComm_symm ℕ M, Iso.symm_hom, Iso.inv_hom_id_assoc]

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

variable {N} in
/-- The exchange of variables `F(R[M][N]) ≅ F(R[N][M])` is natural in the outer monoid `N`. In
particular it turns the charts for `F` at `R[M]` into those for `R ↦ F(R[M])`. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom {N' : Type}
    [AddMonoid N'] (g : N →+ N') :
    whiskerLeft (addMonoidAlgebraFunctor M) (whiskerRight (addMonoidAlgebraMap g) F) ≫
        (F.addMonoidAlgebraComm M N').hom =
      (F.addMonoidAlgebraComm M N).hom ≫
        whiskerRight (addMonoidAlgebraMap g) (addMonoidAlgebraFunctor M ⋙ F) := by
  rw [← F.addMonoidAlgebraComm_symm N' M, ← F.addMonoidAlgebraComm_symm N M, Iso.symm_hom,
    Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom]

end Comm

open TauCeti

variable [Abelian A]

/-! ### Exchanging the contraction with a monoid algebra extension -/

section Comm

variable (F : RingCat.{u} ⥤ A) {G : RingCat.{u} ⥤ A} (M : Type) [AddMonoid M]

/-- **Exchange of variables for the contraction**: applied to the functor `R ↦ F(R[M])`, it gives
`R ↦ LF(R[M])`. Restriction along `R ↦ R[M]` preserves the cokernel that defines `LF`, and the
exchange of variables identifies the two Laurent sequences. -/
def contractionAddMonoidAlgebraIso :
    (contraction A).obj (addMonoidAlgebraFunctor M ⋙ F) ≅
      addMonoidAlgebraFunctor M ⋙ (contraction A).obj F :=
  let W := (whiskeringLeft _ _ A).obj (addMonoidAlgebraFunctor.{u} M)
  have := preservesBinaryBiproducts_of_preservesBiproducts W
  CokernelCofork.mapIsoOfIsColimit
    (exact_laurentSequence_g_contractionπ (addMonoidAlgebraFunctor M ⋙ F)).gIsCokernel
    (CokernelCofork.mapIsColimit _ (exact_laurentSequence_g_contractionπ F).gIsCokernel W)
    (Arrow.isoMk
      (biprod.mapIso (F.addMonoidAlgebraComm ℕ M) (F.addMonoidAlgebraComm ℕ M) ≪≫
        (W.mapBiprod (polynomialFunctor ⋙ F) (polynomialFunctor ⋙ F)).symm)
      (F.addMonoidAlgebraComm ℤ M)
      (by
        apply biprod.hom_ext'
        all_goals
          simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, mapBiprod_inv, Category.assoc,
            biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc_assoc,
            biprod.inr_desc_assoc, Arrow.mk_hom, CommSq.shortComplex'_g, ← W.map_comp,
            biprod.inl_desc, biprod.inr_desc, W.map_neg]
          simp [W, whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom]))

@[reassoc (attr := simp)]
theorem contractionπ_contractionAddMonoidAlgebraIso_hom :
    contractionπ (addMonoidAlgebraFunctor M ⋙ F) ≫ (contractionAddMonoidAlgebraIso F M).hom =
      (F.addMonoidAlgebraComm ℤ M).hom ≫
        whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F) :=
  -- By definition, `whiskeringLeft` sends `α` to `whiskerLeft _ α` (`whiskeringLeft_obj_map`).
  CokernelCofork.π_mapOfIsColimit
    ((CokernelCofork.ofπ _ (laurentSequence_g_contractionπ (F := F))).map
      ((whiskeringLeft _ _ A).obj (addMonoidAlgebraFunctor.{u} M)))
    (exact_laurentSequence_g_contractionπ (addMonoidAlgebraFunctor M ⋙ F)).gIsCokernel _

@[reassoc (attr := simp)]
theorem whiskerLeft_contractionπ_contractionAddMonoidAlgebraIso_inv :
    whiskerLeft (addMonoidAlgebraFunctor M) (contractionπ F) ≫
        (contractionAddMonoidAlgebraIso F M).inv =
      (F.addMonoidAlgebraComm ℤ M).inv ≫ contractionπ (addMonoidAlgebraFunctor M ⋙ F) := by
  rw [Iso.comp_inv_eq, Category.assoc, contractionπ_contractionAddMonoidAlgebraIso_hom,
    Iso.inv_hom_id_assoc]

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

variable {M} in
/-- The exchange of variables for the contraction is natural in the monoid. In particular, it turns
the maps induced by the two charts `F(R[X]) ⇉ F(R[T;T⁻¹])` into the charts of `LF`. -/
@[reassoc]
theorem map_whiskerRight_addMonoidAlgebraMap_contractionAddMonoidAlgebraIso_hom {N : Type}
    [AddMonoid N] (g : M →+ N) :
    (contraction A).map (whiskerRight (addMonoidAlgebraMap g) F) ≫
        (contractionAddMonoidAlgebraIso F N).hom =
      (contractionAddMonoidAlgebraIso F M).hom ≫
        whiskerRight (addMonoidAlgebraMap g) ((contraction A).obj F) := by
  rw [← cancel_epi (contractionπ _), contractionπ_naturality_assoc,
    contractionπ_contractionAddMonoidAlgebraIso_hom,
    contractionπ_contractionAddMonoidAlgebraIso_hom_assoc,
    whiskerLeft_whiskerRight_addMonoidAlgebraMap_addMonoidAlgebraComm_hom_assoc,
    whiskerLeft_comp_whiskerRight]

/-- The exchange of variables for the contraction turns the map induced by `F(R) → F(R[X])` into
the corresponding map of `LF`. -/
@[reassoc (attr := simp)]
theorem map_toPolynomial_contractionAddMonoidAlgebraIso_hom :
    (contraction A).map F.toPolynomial ≫ (contractionAddMonoidAlgebraIso F ℕ).hom =
      ((contraction A).obj F).toPolynomial := by
  rw [← cancel_epi (contractionπ _), contractionπ_naturality_assoc,
    contractionπ_contractionAddMonoidAlgebraIso_hom,
    F.whiskerLeft_toPolynomial_addMonoidAlgebraComm_hom_assoc, Functor.toPolynomial_naturality]

/-- The inverse exchange of variables for the contraction turns the map `LF(R) → LF(R[X])` into the
map induced by `F(R) → F(R[X])`. -/
@[reassoc (attr := simp)]
theorem toPolynomial_contractionAddMonoidAlgebraIso_inv :
    ((contraction A).obj F).toPolynomial ≫ (contractionAddMonoidAlgebraIso F ℕ).inv =
      (contraction A).map F.toPolynomial := by
  rw [Iso.comp_inv_eq, map_toPolynomial_contractionAddMonoidAlgebraIso_hom]

/-- The exchange of variables for the contraction turns evaluation at zero for `LF` into the map
induced by evaluation at zero `F(R[X]) → F(R)`. -/
@[reassoc (attr := simp)]
theorem contractionAddMonoidAlgebraIso_hom_polynomialConstantCoeff :
    (contractionAddMonoidAlgebraIso F ℕ).hom ≫ ((contraction A).obj F).polynomialConstantCoeff =
      (contraction A).map F.polynomialConstantCoeff := by
  rw [← cancel_epi (contractionπ _), contractionπ_contractionAddMonoidAlgebraIso_hom_assoc,
    Functor.polynomialConstantCoeff_naturality,
    F.addMonoidAlgebraComm_hom_polynomialConstantCoeff_assoc,
    contractionπ_naturality]

/-- The inverse exchange of variables for the contraction turns the map induced by evaluation at
zero `F(R[X]) → F(R)` into evaluation at zero for `LF`. -/
@[reassoc (attr := simp)]
theorem contractionAddMonoidAlgebraIso_inv_map_polynomialConstantCoeff :
    (contractionAddMonoidAlgebraIso F ℕ).inv ≫ (contraction A).map F.polynomialConstantCoeff =
      ((contraction A).obj F).polynomialConstantCoeff := by
  rw [Iso.inv_comp_eq, contractionAddMonoidAlgebraIso_hom_polynomialConstantCoeff]

end Comm

/-! ### The interchange of `N` and `L` -/

section Interchange

variable (F : RingCat.{u} ⥤ A)

/-- **The interchange of `N` and `L`**: the contraction of `NF` is the `N`-part of `LF`. -/
def contractionNilPartIso :
    (contraction A).obj ((nilPart A).obj F) ≅ (nilPart A).obj ((contraction A).obj F) where
  hom := (contraction A).map (nilPartι F) ≫ (contractionAddMonoidAlgebraIso F ℕ).hom ≫
    nilPartπ ((contraction A).obj F)
  inv := nilPartι ((contraction A).obj F) ≫ (contractionAddMonoidAlgebraIso F ℕ).inv ≫
    (contraction A).map (nilPartπ F)
  hom_inv_id := by
    simp [nilPartπ_nilPartι_assoc, ← Functor.map_comp]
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
