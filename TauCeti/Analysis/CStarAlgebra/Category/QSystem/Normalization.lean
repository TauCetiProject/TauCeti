/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.QSystem.Connected
public import TauCeti.CategoryTheory.Dagger.Frobenius.Category

/-!
# The unit-isometric and the separable normalization of standard Q-systems

Let `C` be a C*-tensor category, and write `m` and `i` for the multiplication and the unit of a
dagger Frobenius object `Q`, and `d` for its intrinsic dimension. There are two normalizations of a
dagger Frobenius object whose self-duality with copairing `m†i` is standard:

* the *separable* one, `m m† = 1`, in which `Q` is a Q-system, and `i†i = d` if the endomorphisms of
  the tensor unit are scalars;
* the *unit-isometric* one, `i†i = 1` and `m m† = d`.

Multiplying `i` by `√d` and `m` by `(√d)⁻¹` takes the second to the first, and leaves the pairing
`i†m` unchanged (`TauCeti.rescale_mul_comp_dagger_rescale_one`). On morphisms `f : P ⟶ Q`, which
preserve the multiplications, the units and the involutions, the conversion multiplies `f` by the
square root of `d Q / d P`. If the tensor unit is nonzero with scalar endomorphisms, this is an
equivalence of categories, whose inverse is the reciprocal rescaling.

The rescalings do not change the underlying object of `Q`, so they preserve the dimension of
`Hom(𝟙_ C, Q)`, and in particular connectedness. For connected `Q` standardness is automatic, and
`m m† = d` follows from `i†i = 1`.

## Main declarations

* `TauCeti.DaggerFrobenius.IsStandardQSystem`,
  `TauCeti.DaggerFrobenius.IsUnitIsometricQSystem`: the nonzero standard Q-systems, and the standard
  dagger Frobenius objects in the unit-isometric normalization.
* `TauCeti.DaggerFrobenius.IsStandardQSystem.of_surjective`,
  `TauCeti.DaggerFrobenius.IsUnitIsometricQSystem.of_surjective`: a nonzero connected Q-system, and
  a connected dagger Frobenius object with isometric unit, have these properties.
* `TauCeti.CStarCategory.sqrtIntrinsicDimensionUnit`: the invertible scalar `√d`, for an object of
  positive intrinsic dimension `d`, with its value
  (`TauCeti.CStarCategory.val_sqrtIntrinsicDimensionUnit`) and its square
  (`TauCeti.CStarCategory.sqrtIntrinsicDimensionUnit_mul_self`). It is `1` if `d` is not positive.
* `TauCeti.DaggerFrobenius.IsUnitIsometricQSystem.rescale`,
  `TauCeti.DaggerFrobenius.IsStandardQSystem.rescale_inv`: the conversions on objects, for a nonzero
  tensor unit, respectively a tensor unit with scalar endomorphisms.
* `TauCeti.DaggerFrobenius.normalizationEquivalence`: the equivalence of the two categories, for a
  nonzero tensor unit with scalar endomorphisms.
* `TauCeti.DaggerFrobenius.normalizationEquivalence_functor_map_hom_hom`,
  `TauCeti.DaggerFrobenius.normalizationEquivalence_inverse_map_hom_hom`: it multiplies
  `f : P ⟶ Q` by the square root of `d Q / d P`, and its inverse by that of `d P / d Q`.
* `TauCeti.DaggerFrobenius.rescaleFunctor_sqrtIntrinsicDimensionUnit_map_hom`,
  `TauCeti.DaggerFrobenius.rescaleFunctor_sqrtIntrinsicDimensionUnit_inv_map_hom`: the same
  formulas for the rescaling functors on all dagger Frobenius objects.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Definition 3.2 and Remark 3.10, for standardness and its
  relation to the dimension.
* C. Jones and D. Penneys, *Q-systems and compact W*-algebra objects*, arXiv:1707.02155,
  Definition 2.14, for the morphisms.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalCategory C]

namespace CStarCategory

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [CStarCategory C]

open scoped Classical in
/-- The square root of the intrinsic dimension of `X`, as an invertible complex number. It is `1` by
convention when the intrinsic dimension is not positive, for example when `X` is a zero object. -/
noncomputable def sqrtIntrinsicDimensionUnit (X : C) : ℂˣ :=
  if h : 0 < intrinsicDimension X then RCLike.ofRealSqrtUnit ℂ h else 1

variable {X : C}

/-- If the intrinsic dimension is positive, `sqrtIntrinsicDimensionUnit` is its square root. -/
theorem sqrtIntrinsicDimensionUnit_of_pos (h : 0 < intrinsicDimension X) :
    sqrtIntrinsicDimensionUnit X = RCLike.ofRealSqrtUnit ℂ h :=
  dite_eq_left h

/-- If the intrinsic dimension is not positive, `sqrtIntrinsicDimensionUnit` is `1`. -/
theorem sqrtIntrinsicDimensionUnit_of_not_pos (h : ¬0 < intrinsicDimension X) :
    sqrtIntrinsicDimensionUnit X = 1 :=
  dite_eq_right h

/-- The complex number underlying `sqrtIntrinsicDimensionUnit X` is `√d` when the intrinsic
dimension `d` of `X` is positive. For `d = 0` it is `1` and not `√0`. -/
@[simp]
theorem val_sqrtIntrinsicDimensionUnit (h : 0 < intrinsicDimension X) :
    (sqrtIntrinsicDimensionUnit X : ℂ) = √(intrinsicDimension X) := by
  rw [sqrtIntrinsicDimensionUnit_of_pos h, RCLike.val_ofRealSqrtUnit,
    RCLike.ofReal_eq_complex_ofReal]

/-- The square of `sqrtIntrinsicDimensionUnit X` is the intrinsic dimension of `X` when this is
positive. -/
theorem sqrtIntrinsicDimensionUnit_mul_self (h : 0 < intrinsicDimension X) :
    (sqrtIntrinsicDimensionUnit X : ℂ) * sqrtIntrinsicDimensionUnit X = intrinsicDimension X := by
  rw [sqrtIntrinsicDimensionUnit_of_pos h, RCLike.ofRealSqrtUnit_mul_self,
    RCLike.ofReal_eq_complex_ofReal]

/-- The scalar `sqrtIntrinsicDimensionUnit X` is self-adjoint. -/
@[simp]
theorem star_sqrtIntrinsicDimensionUnit :
    star (sqrtIntrinsicDimensionUnit X) = sqrtIntrinsicDimensionUnit X := by
  by_cases h : 0 < intrinsicDimension X
  · rw [sqrtIntrinsicDimensionUnit_of_pos h, RCLike.star_ofRealSqrtUnit]
  · rw [sqrtIntrinsicDimensionUnit_of_not_pos h, star_one]

/-- For objects `X` and `Y` of positive intrinsic dimension, the quotient of the scalars
`sqrtIntrinsicDimensionUnit` is the square root of the quotient of the dimensions. -/
theorem val_sqrtIntrinsicDimensionUnit_mul_val_inv {Y : C} (hX : 0 < intrinsicDimension X)
    (hY : 0 < intrinsicDimension Y) :
    (sqrtIntrinsicDimensionUnit Y : ℂ) * ↑(sqrtIntrinsicDimensionUnit X)⁻¹ =
      √(intrinsicDimension Y / intrinsicDimension X) := by
  rw [Real.sqrt_div hY.le]
  simp [hX, hY, div_eq_mul_inv]

end CStarCategory

open CStarCategory

namespace DaggerFrobenius

variable [DaggerMonoidalCategory C]

/-! ### The two normalizations -/

/-- A dagger Frobenius object is a *standard Q-system* when it is nonzero, its multiplication `m`
satisfies `m m† = 1`, and its self-duality with copairing `m†i` is standard. -/
structure IsStandardQSystem (Q : DaggerFrobenius C) : Prop where
  /-- The underlying object is nonzero. -/
  not_isZero : ¬IsZero Q.X
  /-- The multiplication is a coisometry. -/
  isQSystem : IsQSystem Q.X
  /-- The self-duality is a standard solution of the conjugate equations. -/
  isStandard : (DaggerFrobeniusObj.exactPairing Q.X).IsStandard

/-- A dagger Frobenius object is in the *unit-isometric* normalization when its multiplication `m`
and unit `i` satisfy `i†i = 1` and `m m† = d`, where `d` is its intrinsic dimension, and its
self-duality with copairing `m†i` is standard. -/
structure IsUnitIsometricQSystem (Q : DaggerFrobenius C) : Prop where
  /-- The unit is an isometry. -/
  one_comp_dagger_one : η[Q.X] ≫ dagger η[Q.X] = 𝟙 (𝟙_ C)
  /-- The multiplication satisfies `m m† = d`. -/
  dagger_mul_comp_mul : dagger μ[Q.X] ≫ μ[Q.X] = (intrinsicDimension Q.X : ℂ) • 𝟙 Q.X
  /-- The self-duality is a standard solution of the conjugate equations. -/
  isStandard : (DaggerFrobeniusObj.exactPairing Q.X).IsStandard

omit [DaggerPreadditive C] [DaggerLinear ℂ C] in
/-- A dagger Frobenius object with isometric unit is nonzero if the tensor unit is. -/
theorem IsUnitIsometricQSystem.not_isZero {Q : DaggerFrobenius C} (h : IsUnitIsometricQSystem Q)
    (hC₀ : ¬IsZero (𝟙_ C)) : ¬IsZero Q.X := fun hQ =>
  hC₀ <| (IsZero.iff_id_eq_zero _).2 <| by
    rw [← h.one_comp_dagger_one, hQ.eq_of_tgt η[Q.X] 0, zero_comp]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A nonzero dagger Frobenius object has positive intrinsic dimension, since it is its own dual. -/
theorem intrinsicDimension_X_pos {Q : DaggerFrobenius C} (hQ : ¬IsZero Q.X) :
    0 < intrinsicDimension Q.X :=
  have : HasRightDual Q.X := @HasRightDual.mk _ _ _ Q.X Q.X (DaggerFrobeniusObj.exactPairing Q.X)
  intrinsicDimension_pos hQ

/-- A nonzero connected Q-system is a standard Q-system. -/
theorem IsStandardQSystem.of_surjective {Q : DaggerFrobenius C} [hs : IsQSystem Q.X]
    (hQ₀ : ¬IsZero Q.X) (hQ : Function.Surjective fun c : ℂ => c • η[Q.X]) :
    IsStandardQSystem Q :=
  ⟨hQ₀, hs, isStandard_exactPairing_of_surjective Q.X hQ⟩

/-- A connected dagger Frobenius object whose unit is an isometry is in the unit-isometric
normalization. -/
theorem IsUnitIsometricQSystem.of_surjective {Q : DaggerFrobenius C}
    (hi : η[Q.X] ≫ dagger η[Q.X] = 𝟙 (𝟙_ C)) (hQ : Function.Surjective fun c : ℂ => c • η[Q.X]) :
    IsUnitIsometricQSystem Q :=
  have hs := isStandard_exactPairing_of_surjective Q.X hQ
  ⟨hi, dagger_mul_comp_mul_eq_intrinsicDimension_smul_id_of_isStandard hs hi
    (dagger_mul_comp_mul_eq_norm_sq_smul_id Q.X hQ), hs⟩

/-! ### The conversions -/

/-- If the tensor unit is nonzero, rescaling by `√d` takes the unit-isometric to the separable
normalization. -/
theorem IsUnitIsometricQSystem.rescale {Q : DaggerFrobenius C} (h : IsUnitIsometricQSystem Q)
    (hC₀ : ¬IsZero (𝟙_ C)) : IsStandardQSystem (Q.rescale (sqrtIntrinsicDimensionUnit Q.X)) where
  not_isZero := h.not_isZero hC₀
  isQSystem := by
    rw [sqrtIntrinsicDimensionUnit_of_pos (intrinsicDimension_X_pos (h.not_isZero hC₀))]
    exact DaggerFrobeniusObj.isQSystem_rescale_sqrt Q.X _ h.dagger_mul_comp_mul
  isStandard := (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff Q.X _).2 h.isStandard

/-- If the endomorphisms of the tensor unit are scalars, rescaling by `(√d)⁻¹` takes the separable
to the unit-isometric normalization. -/
theorem IsStandardQSystem.rescale_inv {Q : DaggerFrobenius C} (h : IsStandardQSystem Q)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    IsUnitIsometricQSystem (Q.rescale (sqrtIntrinsicDimensionUnit Q.X)⁻¹) where
  one_comp_dagger_one := by
    have := h.isQSystem
    rw [sqrtIntrinsicDimensionUnit_of_pos (intrinsicDimension_X_pos h.not_isZero)]
    exact rescale_sqrt_inv_one_comp_dagger_eq_id Q.X _
      (one_comp_dagger_one_eq_intrinsicDimension_smul_id_of_isStandard hC h.isStandard)
  dagger_mul_comp_mul := by
    have := h.isQSystem
    rw [sqrtIntrinsicDimensionUnit_of_pos (intrinsicDimension_X_pos h.not_isZero)]
    exact IsQSystem.dagger_rescale_sqrt_inv_mul_comp_rescale_sqrt_inv_mul Q.X _
  isStandard := (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff Q.X _).2 h.isStandard

/-- Two scalars that agree when the source and target of a morphism have positive intrinsic
dimension have the same effect on it, since otherwise the morphism is zero. -/
private theorem smul_hom_congr {P Q : DaggerFrobenius C} (f : P ⟶ Q) {a b : ℂ}
    (h : 0 < intrinsicDimension P.X → 0 < intrinsicDimension Q.X → a = b) :
    a • f.hom = b • f.hom := by
  by_cases hP : IsZero P.X
  · exact hP.eq_of_src _ _
  by_cases hQ : IsZero Q.X
  · exact hQ.eq_of_tgt _ _
  rw [h (intrinsicDimension_X_pos hP) (intrinsicDimension_X_pos hQ)]

/-- Rescaling by `√d` multiplies a morphism `f : P ⟶ Q` by the square root of `d Q / d P`. If `P` or
`Q` is zero, then `f` is zero and both sides vanish. -/
theorem rescaleFunctor_sqrtIntrinsicDimensionUnit_map_hom {P Q : DaggerFrobenius C} (f : P ⟶ Q) :
    ((rescaleFunctor fun Q : DaggerFrobenius C => sqrtIntrinsicDimensionUnit Q.X).map f).hom =
      (√(intrinsicDimension Q.X / intrinsicDimension P.X) : ℂ) • f.hom :=
  (rescaleFunctor_map_hom _ f).trans <|
    smul_hom_congr f val_sqrtIntrinsicDimensionUnit_mul_val_inv

/-- Rescaling by `(√d)⁻¹` multiplies a morphism `f : P ⟶ Q` by the square root of `d P / d Q`. If
`P` or `Q` is zero, then `f` is zero and both sides vanish. -/
theorem rescaleFunctor_sqrtIntrinsicDimensionUnit_inv_map_hom {P Q : DaggerFrobenius C}
    (f : P ⟶ Q) :
    ((rescaleFunctor fun Q : DaggerFrobenius C => (sqrtIntrinsicDimensionUnit Q.X)⁻¹).map f).hom =
      (√(intrinsicDimension P.X / intrinsicDimension Q.X) : ℂ) • f.hom :=
  (rescaleFunctor_map_hom _ f).trans <| smul_hom_congr f fun hP hQ => by
    rw [inv_inv, mul_comm, val_sqrtIntrinsicDimensionUnit_mul_val_inv hQ hP]

variable (C) in
/-- **The two normalizations of standard Q-systems are equivalent.** If the tensor unit is nonzero
with scalar endomorphisms, rescaling by `√d` is an equivalence from the category of standard dagger
Frobenius objects in the unit-isometric normalization to that of standard Q-systems.

It is exposed because the types of the values on morphisms, and of the components of the unit and
the counit, mention the values on objects. -/
@[expose, implicit_reducible]
noncomputable def normalizationEquivalence (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hC₀ : ¬IsZero (𝟙_ C)) :
    ObjectProperty.FullSubcategory (IsUnitIsometricQSystem (C := C)) ≌
      ObjectProperty.FullSubcategory (IsStandardQSystem (C := C)) :=
  rescaleEquivalence _ _ (fun Q => sqrtIntrinsicDimensionUnit Q.X) (fun _ _ => rfl)
    (fun _ h => h.rescale hC₀) fun _ h => h.rescale_inv hC

section

variable (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) (hC₀ : ¬IsZero (𝟙_ C))

/-- The functor of `normalizationEquivalence` is rescaling by `√d`. -/
theorem normalizationEquivalence_functor : (normalizationEquivalence C hC hC₀).functor =
    ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ rescaleFunctor fun Q => sqrtIntrinsicDimensionUnit Q.X)
      fun Q => Q.property.rescale hC₀ :=
  rescaleEquivalence_functor ..

/-- The inverse of `normalizationEquivalence` is rescaling by `(√d)⁻¹`. -/
theorem normalizationEquivalence_inverse : (normalizationEquivalence C hC hC₀).inverse =
    ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ rescaleFunctor fun Q => (sqrtIntrinsicDimensionUnit Q.X)⁻¹)
      fun Q => Q.property.rescale_inv hC :=
  rescaleEquivalence_inverse ..

@[simp]
theorem normalizationEquivalence_functor_obj_obj
    (Q : ObjectProperty.FullSubcategory (IsUnitIsometricQSystem (C := C))) :
    ((normalizationEquivalence C hC hC₀).functor.obj Q).obj =
      Q.obj.rescale (sqrtIntrinsicDimensionUnit Q.obj.X) :=
  rescaleEquivalence_functor_obj_obj ..

@[simp]
theorem normalizationEquivalence_inverse_obj_obj
    (Q : ObjectProperty.FullSubcategory (IsStandardQSystem (C := C))) :
    ((normalizationEquivalence C hC hC₀).inverse.obj Q).obj =
      Q.obj.rescale (sqrtIntrinsicDimensionUnit Q.obj.X)⁻¹ :=
  rescaleEquivalence_inverse_obj_obj ..

/-- The functor of `normalizationEquivalence` multiplies `f : P ⟶ Q` by the square root of
`d Q / d P`. -/
@[simp]
theorem normalizationEquivalence_functor_map_hom_hom
    {P Q : ObjectProperty.FullSubcategory (IsUnitIsometricQSystem (C := C))} (f : P ⟶ Q) :
    ((normalizationEquivalence C hC hC₀).functor.map f).hom.hom =
      (√(intrinsicDimension Q.obj.X / intrinsicDimension P.obj.X) : ℂ) • f.hom.hom :=
  rescaleFunctor_sqrtIntrinsicDimensionUnit_map_hom f.hom

/-- The inverse of `normalizationEquivalence` multiplies `f : P ⟶ Q` by the square root of
`d P / d Q`. -/
@[simp]
theorem normalizationEquivalence_inverse_map_hom_hom
    {P Q : ObjectProperty.FullSubcategory (IsStandardQSystem (C := C))} (f : P ⟶ Q) :
    ((normalizationEquivalence C hC hC₀).inverse.map f).hom.hom =
      (√(intrinsicDimension P.obj.X / intrinsicDimension Q.obj.X) : ℂ) • f.hom.hom :=
  rescaleFunctor_sqrtIntrinsicDimensionUnit_inv_map_hom f.hom

@[simp]
theorem normalizationEquivalence_unitIso_hom_app_hom_hom
    (Q : ObjectProperty.FullSubcategory (IsUnitIsometricQSystem (C := C))) :
    ((normalizationEquivalence C hC hC₀).unitIso.hom.app Q).hom.hom = 𝟙 Q.obj.X :=
  rescaleEquivalence_unitIso_hom_app_hom_hom ..

@[simp]
theorem normalizationEquivalence_unitIso_inv_app_hom_hom
    (Q : ObjectProperty.FullSubcategory (IsUnitIsometricQSystem (C := C))) :
    ((normalizationEquivalence C hC hC₀).unitIso.inv.app Q).hom.hom = 𝟙 Q.obj.X :=
  rescaleEquivalence_unitIso_inv_app_hom_hom ..

@[simp]
theorem normalizationEquivalence_counitIso_hom_app_hom_hom
    (Q : ObjectProperty.FullSubcategory (IsStandardQSystem (C := C))) :
    ((normalizationEquivalence C hC hC₀).counitIso.hom.app Q).hom.hom = 𝟙 Q.obj.X :=
  rescaleEquivalence_counitIso_hom_app_hom_hom ..

@[simp]
theorem normalizationEquivalence_counitIso_inv_app_hom_hom
    (Q : ObjectProperty.FullSubcategory (IsStandardQSystem (C := C))) :
    ((normalizationEquivalence C hC hC₀).counitIso.inv.app Q).hom.hom = 𝟙 Q.obj.X :=
  rescaleEquivalence_counitIso_inv_app_hom_hom ..

end

end DaggerFrobenius

end TauCeti
