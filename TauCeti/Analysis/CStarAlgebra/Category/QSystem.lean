/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Basic
public import TauCeti.Analysis.Complex.Sqrt.OfReal
public import TauCeti.CategoryTheory.Dagger.QSystem.Rescale
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Q-systems in C*-tensor categories

In a C*-tensor category the Frobenius equations of a Q-system are a consequence of the other axioms:
a monoid object `Q` with multiplication `m` is a Q-system exactly when `m m† = 1`.

Consequently a monoid object with `m m† = d` for some `d > 0` becomes a Q-system after rescaling by
`√d`, without assuming the Frobenius equations. In the other direction, if the endomorphisms of the
tensor unit are scalars, then a nonzero Q-system with unit `i` has `i†i = d` for the scalar
`d = ‖i‖ ^ 2 ≥ 1`, by `TauCeti.CStarCategory.self_comp_dagger_eq_norm_sq_smul_id`. The lemmas
`TauCeti.rescale_sqrt_inv_one_comp_dagger_eq_id` and
`TauCeti.IsQSystem.dagger_rescale_sqrt_inv_mul_comp_rescale_sqrt_inv_mul` then rescale it to have
isometric unit and `m m† = d`.

The copairing `m†i` bounds the intrinsic dimension of a dagger Frobenius object `Q` by
`(‖i‖ ‖m‖) ^ 2`, and by `‖i‖ ^ 2` for a Q-system. If the self-duality with this copairing is
standard then it computes the intrinsic dimension, so the two bounds are equalities, the first when
`m m†` is a scalar.

The invertible scalar `√d` is `Complex.ofRealSqrtUnit`.

## Main declarations

* `TauCeti.DaggerFrobeniusObj.isQSystem_rescale_sqrt`,
  `TauCeti.rescale_sqrt_one_comp_dagger_rescale_sqrt_one`: from the unit-isometric convention
  `i†i = 1`, `m m† = d` to the separable one `i†i = d`, `m m† = 1`.
* `TauCeti.IsQSystem.dagger_rescale_sqrt_inv_mul_comp_rescale_sqrt_inv_mul`,
  `TauCeti.rescale_sqrt_inv_one_comp_dagger_eq_id`: from the separable to the unit-isometric
  convention.
* `TauCeti.CStarCategory.isQSystem_iff`: the Frobenius equations follow from `m m† = 1`.
* `TauCeti.CStarCategory.isQSystem_rescale_sqrt`: they also follow from `m m† = d`, after rescaling.
* `TauCeti.CStarCategory.norm_mul_eq_one`: the multiplication of a nonzero Q-system has norm `1`.
* `TauCeti.CStarCategory.one_le_norm_one`: the unit of a nonzero Q-system has norm at least `1`.
* `TauCeti.CStarCategory.intrinsicDimension_le_norm_one_mul_norm_mul_sq`,
  `TauCeti.CStarCategory.intrinsicDimension_le_norm_one_sq`: the bounds for intrinsic dimension.
* `TauCeti.CStarCategory.intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_isStandard`,
  `TauCeti.CStarCategory.intrinsicDimension_eq_norm_one_sq_of_isStandard`: these bounds are
  equalities when the self-duality is standard, and in the first case `m m†` is a scalar.
* `TauCeti.CStarCategory.one_comp_dagger_one_eq_intrinsicDimension_smul_id_of_isStandard`:
  `i†i = d` for the intrinsic dimension `d` of a Q-system whose self-duality is standard, if the
  endomorphisms of the tensor unit are scalars.
* `TauCeti.CStarCategory.dagger_mul_comp_mul_eq_intrinsicDimension_smul_id_of_isStandard`:
  `m m† = d` for the intrinsic dimension `d` of a dagger Frobenius object whose self-duality is
  standard, if `i†i = 1` and `m m†` is a scalar.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Lemma 3.7 and Remark 3.10.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

universe v u

namespace TauCeti

/-! ### The separable and the unit-isometric conventions -/

section Sqrt

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] [Preadditive C]
  [Linear ℂ C] [DaggerLinear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (Q : C) [h : MonObj Q] {d : ℝ} (hd : 0 < d)

/-- From the unit-isometric to the separable convention: a dagger Frobenius object with `m m† = d`,
rescaled by `√d`, is a Q-system. -/
theorem DaggerFrobeniusObj.isQSystem_rescale_sqrt [DaggerFrobeniusObj Q]
    (hm : dagger μ[Q] ≫ μ[Q] = (d : ℂ) • 𝟙 Q) :
    @IsQSystem _ _ _ _ Q (h.rescale (Complex.ofRealSqrtUnit hd)) :=
  DaggerFrobeniusObj.isQSystem_rescale Q _ (by rw [hm, Complex.star_ofRealSqrtUnit_mul_self])

/-- From the unit-isometric to the separable convention: if `i†i = 1`, then after rescaling by `√d`
one has `i†i = d`. -/
theorem rescale_sqrt_one_comp_dagger_rescale_sqrt_one (hi : η[Q] ≫ dagger η[Q] = 𝟙 (𝟙_ C)) :
    (h.rescale (Complex.ofRealSqrtUnit hd)).one ≫
        dagger (h.rescale (Complex.ofRealSqrtUnit hd)).one =
      (d : ℂ) • 𝟙 (𝟙_ C) := by
  rw [rescale_one_comp_dagger_rescale_one, hi, mul_comm, Complex.star_ofRealSqrtUnit_mul_self]

/-- From the separable to the unit-isometric convention: a Q-system rescaled by `(√d)⁻¹` has
`m m† = d`. -/
theorem IsQSystem.dagger_rescale_sqrt_inv_mul_comp_rescale_sqrt_inv_mul [IsQSystem Q] :
    dagger (h.rescale (Complex.ofRealSqrtUnit hd)⁻¹).mul ≫
        (h.rescale (Complex.ofRealSqrtUnit hd)⁻¹).mul =
      (d : ℂ) • 𝟙 Q := by
  rw [IsQSystem.dagger_rescale_inv_mul_comp_rescale_inv_mul, Complex.star_ofRealSqrtUnit_mul_self]

/-- From the separable to the unit-isometric convention: if `i†i = d`, then after rescaling by
`(√d)⁻¹` the unit is an isometry. -/
theorem rescale_sqrt_inv_one_comp_dagger_eq_id (hi : η[Q] ≫ dagger η[Q] = (d : ℂ) • 𝟙 (𝟙_ C)) :
    (h.rescale (Complex.ofRealSqrtUnit hd)⁻¹).one ≫
        dagger (h.rescale (Complex.ofRealSqrtUnit hd)⁻¹).one =
      𝟙 (𝟙_ C) :=
  rescale_inv_one_comp_dagger_eq_id Q _ (by rw [hi, Complex.star_ofRealSqrtUnit_mul_self])

end Sqrt

namespace CStarCategory

/-! ### Q-systems in C*-tensor categories -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section

variable [DaggerMonoidalCategory C] (Q : C) [h : MonObj Q]

omit [MonoidalLinear ℂ C] in
/-- In a C*-tensor category, a monoid object is a Q-system exactly when its multiplication `m`
satisfies `m m† = 1`: the Frobenius equations follow. -/
theorem isQSystem_iff : IsQSystem Q ↔ dagger μ[Q] ≫ μ[Q] = 𝟙 Q :=
  ⟨fun _ => IsQSystem.dagger_mul_comp_mul Q,
    IsQSystem.of_dagger_mul_comp_mul Q fun _ => dagger_comp_self_eq_zero.1⟩

/-- From the unit-isometric to the separable convention: a monoid object of a C*-tensor category
with `m m† = d` for some `d > 0`, rescaled by `√d`, is a Q-system. The Frobenius equations are not
assumed. -/
theorem isQSystem_rescale_sqrt {d : ℝ} (hd : 0 < d)
    (hm : dagger μ[Q] ≫ μ[Q] = (d : ℂ) • 𝟙 Q) :
    @IsQSystem _ _ _ _ Q (h.rescale (Complex.ofRealSqrtUnit hd)) :=
  @IsQSystem.of_dagger_mul_comp_mul _ _ _ _ Q (h.rescale _) _ _ _ _
    (fun _ => dagger_comp_self_eq_zero.1)
    (dagger_rescale_mul_comp_rescale_mul_eq_id Q _
      (by rw [hm, Complex.star_ofRealSqrtUnit_mul_self]))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- The multiplication of a nonzero Q-system has norm `1`. -/
theorem norm_mul_eq_one [IsQSystem Q] (hQ : ¬IsZero Q) : ‖μ[Q]‖ = 1 := by
  have h1 := norm_dagger_comp_self μ[Q]
  rw [IsQSystem.dagger_mul_comp_mul, norm_id hQ] at h1
  nlinarith [norm_nonneg μ[Q]]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerMonoidalCategory C] in
/-- The multiplication of a nonzero monoid object has nonzero norm. -/
theorem norm_mul_ne_zero (hQ : ¬IsZero Q) : ‖μ[Q]‖ ≠ 0 := by
  rwa [Ne, CStarCategory.norm_eq_zero, MonObj.mul_eq_zero_iff]

/-- The unit of a nonzero Q-system has norm at least `1`. -/
theorem one_le_norm_one [IsQSystem Q] (hQ : ¬IsZero Q) : 1 ≤ ‖η[Q]‖ := by
  calc
    1 = ‖(λ_ Q).inv ≫ η[Q] ▷ Q ≫ μ[Q]‖ := by rw [MonObj.one_mul, Iso.inv_hom_id, norm_id hQ]
    _ = ‖η[Q] ▷ Q ≫ μ[Q]‖ := (isUnitary_leftUnitor_inv Q).norm_comp_left _
    _ ≤ ‖η[Q] ▷ Q‖ * ‖μ[Q]‖ := norm_comp_le _ _
    _ ≤ ‖η[Q]‖ * 1 :=
      mul_le_mul (norm_whiskerRight_le _ Q) (norm_mul_eq_one Q hQ).le (norm_nonneg _)
        (norm_nonneg _)
    _ = ‖η[Q]‖ := mul_one _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The intrinsic dimension of a dagger Frobenius object with multiplication `m` and unit `i` is at
most `(‖i‖ ‖m‖) ^ 2`. This bound does not change when `Q` is rescaled. -/
theorem intrinsicDimension_le_norm_one_mul_norm_mul_sq [DaggerFrobeniusObj Q] :
    intrinsicDimension Q ≤ (‖η[Q]‖ * ‖μ[Q]‖) ^ 2 := by
  have h := (DaggerFrobeniusObj.exactPairing
    Q).intrinsicDimension_le_norm_coevaluation_mul_norm_evaluation
  rw [DaggerFrobeniusObj.exactPairing_coevaluation,
    DaggerFrobeniusObj.exactPairing_evaluation] at h
  have h1 : ‖η[Q] ≫ dagger μ[Q]‖ ≤ ‖η[Q]‖ * ‖μ[Q]‖ := by
    simpa only [norm_dagger] using norm_comp_le η[Q] (dagger μ[Q])
  have h2 : ‖μ[Q] ≫ dagger η[Q]‖ ≤ ‖η[Q]‖ * ‖μ[Q]‖ := by
    simpa only [norm_dagger, mul_comm] using norm_comp_le μ[Q] (dagger η[Q])
  rw [sq]
  exact h.trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The intrinsic dimension of a Q-system with unit `i` is at most `‖i‖ ^ 2`. -/
theorem intrinsicDimension_le_norm_one_sq [IsQSystem Q] :
    intrinsicDimension Q ≤ ‖η[Q]‖ ^ 2 := by
  by_cases hQ : IsZero Q
  · rw [intrinsicDimension_eq_zero_of_isZero hQ]
    positivity
  · simpa [norm_mul_eq_one Q hQ] using intrinsicDimension_le_norm_one_mul_norm_mul_sq Q

/-! ### Standard dagger Frobenius objects -/

/-- The intrinsic dimension of a nonzero dagger Frobenius object is positive. -/
theorem intrinsicDimension_pos [DaggerFrobeniusObj Q] (hQ : ¬IsZero Q) : 0 < intrinsicDimension Q :=
  have : HasRightDual Q := @HasRightDual.mk _ _ _ Q Q (DaggerFrobeniusObj.exactPairing Q)
  zero_lt_one.trans_le (one_le_intrinsicDimension hQ)

variable {Q}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Let `Q` be a dagger Frobenius object with multiplication `m` and unit `i` whose self-duality is
standard, and suppose that `m m†` is a scalar. Then `Q` has intrinsic dimension
`(‖i‖ ‖m‖) ^ 2`. -/
theorem intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_isStandard [DaggerFrobeniusObj Q]
    (hs : (DaggerFrobeniusObj.exactPairing Q).IsStandard) {c : ℂ}
    (hm : dagger μ[Q] ≫ μ[Q] = c • 𝟙 Q) :
    intrinsicDimension Q = (‖η[Q]‖ * ‖μ[Q]‖) ^ 2 := by
  have hm' : dagger μ[Q] ≫ dagger (dagger μ[Q]) = (‖μ[Q]‖ : ℂ) ^ 2 • 𝟙 Q := by
    rw [dagger_dagger, dagger_comp_self_eq_norm_sq_smul_id_of_eq_smul hm]
  rw [hs.intrinsicDimension_eq_norm_coevaluation_sq, DaggerFrobeniusObj.exactPairing_coevaluation,
    norm_comp_sq_of_comp_dagger_eq_smul_id hm']
  simp [mul_pow, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The intrinsic dimension of a Q-system with unit `i` whose self-duality is standard is
`‖i‖ ^ 2`. -/
theorem intrinsicDimension_eq_norm_one_sq_of_isStandard [IsQSystem Q]
    (hs : (DaggerFrobeniusObj.exactPairing Q).IsStandard) :
    intrinsicDimension Q = ‖η[Q]‖ ^ 2 := by
  by_cases hQ : IsZero Q
  · rw [intrinsicDimension_eq_zero_of_isZero hQ, hQ.eq_of_tgt η[Q] 0]
    simp
  · simpa [norm_mul_eq_one Q hQ] using
      intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_isStandard hs (c := 1) (by simp)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- If the endomorphisms of the tensor unit are scalars, then a Q-system with unit `i` whose
self-duality is standard has `i†i = d`, where `d` is its intrinsic dimension. -/
theorem one_comp_dagger_one_eq_intrinsicDimension_smul_id_of_isStandard [IsQSystem Q]
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))
    (hs : (DaggerFrobeniusObj.exactPairing Q).IsStandard) :
    η[Q] ≫ dagger η[Q] = (intrinsicDimension Q : ℂ) • 𝟙 (𝟙_ C) := by
  rw [self_comp_dagger_eq_norm_sq_smul_id _ hC, intrinsicDimension_eq_norm_one_sq_of_isStandard hs]
  norm_cast

omit [MonoidalLinear ℂ C] in
/-- Let `Q` be a dagger Frobenius object with multiplication `m` and unit `i` whose self-duality is
standard. If `i†i = 1` and `m m†` is a scalar, then that scalar is the intrinsic dimension of
`Q`. -/
theorem dagger_mul_comp_mul_eq_intrinsicDimension_smul_id_of_isStandard [DaggerFrobeniusObj Q]
    (hs : (DaggerFrobeniusObj.exactPairing Q).IsStandard) (hi : η[Q] ≫ dagger η[Q] = 𝟙 (𝟙_ C))
    {c : ℂ} (hm : dagger μ[Q] ≫ μ[Q] = c • 𝟙 Q) :
    dagger μ[Q] ≫ μ[Q] = (intrinsicDimension Q : ℂ) • 𝟙 Q := by
  by_cases h₀ : IsZero (𝟙_ C)
  · exact (MonObj.one_eq_zero_iff.1 (h₀.eq_of_src η[Q] 0)).eq_of_src _ _
  · have hi' : ‖η[Q]‖ ^ 2 = 1 := by rw [← norm_self_comp_dagger, hi, norm_id h₀]
    rw [dagger_comp_self_eq_norm_sq_smul_id_of_eq_smul hm,
      intrinsicDimension_eq_norm_one_mul_norm_mul_sq_of_isStandard hs hm, mul_pow, hi', one_mul]
    norm_cast

end

end CStarCategory

end TauCeti
