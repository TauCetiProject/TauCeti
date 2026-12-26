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
* `TauCeti.CStarCategory.sqrtDimensionUnit`: the invertible scalar `√d`.
* `TauCeti.DaggerFrobenius.IsUnitIsometricQSystem.rescale`,
  `TauCeti.DaggerFrobenius.IsStandardQSystem.rescale_inv`: the conversions on objects, for a nonzero
  tensor unit, respectively a tensor unit with scalar endomorphisms.
* `TauCeti.DaggerFrobenius.normalizationEquivalence`: the equivalence of the two categories, for a
  nonzero tensor unit with scalar endomorphisms.
* `TauCeti.DaggerFrobenius.rescaleFunctor_sqrtDimensionUnit_map_hom`,
  `TauCeti.DaggerFrobenius.rescaleFunctor_sqrtDimensionUnit_inv_map_hom`: the scalars on morphisms
  between nonzero objects.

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
convention when the intrinsic dimension is not positive. -/
noncomputable def sqrtDimensionUnit (X : C) : ℂˣ :=
  if h : 0 < intrinsicDimension X then Complex.ofRealSqrtUnit h else 1

/-- If the intrinsic dimension is positive, `sqrtDimensionUnit` is its square root. -/
theorem sqrtDimensionUnit_of_pos {X : C} (h : 0 < intrinsicDimension X) :
    sqrtDimensionUnit X = Complex.ofRealSqrtUnit h :=
  dite_eq_left h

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
    (hC₀ : ¬IsZero (𝟙_ C)) : IsStandardQSystem (Q.rescale (sqrtDimensionUnit Q.X)) where
  not_isZero := h.not_isZero hC₀
  isQSystem := by
    rw [sqrtDimensionUnit_of_pos (intrinsicDimension_pos Q.X (h.not_isZero hC₀))]
    exact DaggerFrobeniusObj.isQSystem_rescale_sqrt Q.X _ h.dagger_mul_comp_mul
  isStandard := (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff Q.X _).2 h.isStandard

/-- If the endomorphisms of the tensor unit are scalars, rescaling by `(√d)⁻¹` takes the separable
to the unit-isometric normalization. -/
theorem IsStandardQSystem.rescale_inv {Q : DaggerFrobenius C} (h : IsStandardQSystem Q)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    IsUnitIsometricQSystem (Q.rescale (sqrtDimensionUnit Q.X)⁻¹) where
  one_comp_dagger_one := by
    have := h.isQSystem
    rw [sqrtDimensionUnit_of_pos (intrinsicDimension_pos Q.X h.not_isZero)]
    exact rescale_sqrt_inv_one_comp_dagger_eq_id Q.X _
      (one_comp_dagger_one_eq_intrinsicDimension_smul_id_of_isStandard hC h.isStandard)
  dagger_mul_comp_mul := by
    have := h.isQSystem
    rw [sqrtDimensionUnit_of_pos (intrinsicDimension_pos Q.X h.not_isZero)]
    exact IsQSystem.dagger_rescale_sqrt_inv_mul_comp_rescale_sqrt_inv_mul Q.X _
  isStandard := (DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff Q.X _).2 h.isStandard

/-- Rescaling by `√d` multiplies a morphism `f : P ⟶ Q` between nonzero dagger Frobenius objects by
the square root of `d Q / d P`. -/
theorem rescaleFunctor_sqrtDimensionUnit_map_hom {P Q : DaggerFrobenius C} (hP : ¬IsZero P.X)
    (hQ : ¬IsZero Q.X) (f : P ⟶ Q) :
    ((rescaleFunctor fun Q : DaggerFrobenius C => sqrtDimensionUnit Q.X).map f).hom =
      (√(intrinsicDimension Q.X / intrinsicDimension P.X) : ℂ) • f.hom := by
  rw [rescaleFunctor_map_hom, sqrtDimensionUnit_of_pos (intrinsicDimension_pos P.X hP),
    sqrtDimensionUnit_of_pos (intrinsicDimension_pos Q.X hQ), Units.val_inv_eq_inv_val,
    Complex.val_ofRealSqrtUnit, Complex.val_ofRealSqrtUnit,
    Real.sqrt_div (intrinsicDimension_pos Q.X hQ).le, Complex.ofReal_div, div_eq_mul_inv]

/-- Rescaling by `(√d)⁻¹` multiplies a morphism `f : P ⟶ Q` between nonzero dagger Frobenius objects
by the square root of `d P / d Q`. -/
theorem rescaleFunctor_sqrtDimensionUnit_inv_map_hom {P Q : DaggerFrobenius C}
    (hP : ¬IsZero P.X) (hQ : ¬IsZero Q.X) (f : P ⟶ Q) :
    ((rescaleFunctor fun Q : DaggerFrobenius C => (sqrtDimensionUnit Q.X)⁻¹).map f).hom =
      (√(intrinsicDimension P.X / intrinsicDimension Q.X) : ℂ) • f.hom := by
  rw [rescaleFunctor_map_hom, sqrtDimensionUnit_of_pos (intrinsicDimension_pos P.X hP),
    sqrtDimensionUnit_of_pos (intrinsicDimension_pos Q.X hQ), inv_inv, Units.val_inv_eq_inv_val,
    Complex.val_ofRealSqrtUnit, Complex.val_ofRealSqrtUnit,
    Real.sqrt_div (intrinsicDimension_pos P.X hP).le, Complex.ofReal_div, div_eq_inv_mul]

variable (C) in
/-- **The two normalizations of standard Q-systems are equivalent.** If the tensor unit is nonzero
with scalar endomorphisms, rescaling by `√d` is an equivalence from the category of standard dagger
Frobenius objects in the unit-isometric normalization to that of standard Q-systems. -/
noncomputable def normalizationEquivalence (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hC₀ : ¬IsZero (𝟙_ C)) :
    ObjectProperty.FullSubcategory (IsUnitIsometricQSystem (C := C)) ≌
      ObjectProperty.FullSubcategory (IsStandardQSystem (C := C)) :=
  rescaleEquivalence _ _ (fun Q => sqrtDimensionUnit Q.X) (fun _ _ => rfl)
    (fun _ h => h.rescale hC₀) fun _ h => h.rescale_inv hC

/-- The functor of `normalizationEquivalence` is rescaling by `√d`. -/
theorem normalizationEquivalence_functor (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hC₀ : ¬IsZero (𝟙_ C)) : (normalizationEquivalence C hC hC₀).functor =
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ rescaleFunctor fun Q => sqrtDimensionUnit Q.X)
        fun Q => Q.property.rescale hC₀ :=
  rescaleEquivalence_functor ..

/-- The inverse of `normalizationEquivalence` is rescaling by `(√d)⁻¹`. -/
theorem normalizationEquivalence_inverse (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hC₀ : ¬IsZero (𝟙_ C)) : (normalizationEquivalence C hC hC₀).inverse =
      ObjectProperty.lift _
        (ObjectProperty.ι _ ⋙ rescaleFunctor fun Q => (sqrtDimensionUnit Q.X)⁻¹)
        fun Q => Q.property.rescale_inv hC :=
  rescaleEquivalence_inverse ..

end DaggerFrobenius

end TauCeti
