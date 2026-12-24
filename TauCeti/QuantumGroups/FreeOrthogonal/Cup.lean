/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.Category.Antilinear
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.CategoryTheory.Dagger.SignedCup
public import TauCeti.CategoryTheory.Dagger.Standard
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.QuantumGroups.FreeOrthogonal.Admissible

/-!
# The signed cup of a free orthogonal quantum group

Let `F` be an `n × n` matrix with `F * F.map star = c • 1` for a real `c ≠ 0`, where `F.map star` is
the entrywise conjugate of `F`. These are the matrices for which the free orthogonal quantum group
`O_F^+` is defined, and its fundamental representation on `ℂⁿ` is self-conjugate through the
vector

`E(1) = ∑ᵢⱼ F_ji eᵢ ⊗ eⱼ`.

This file studies `E` as a morphism `Matrix.cup F : 𝟙 ⟶ X ⊗ X` in the category of
finite-dimensional Hilbert spaces, for `X = EuclideanSpace 𝕜 n`. It is the cup `LinearMap.cup` of
the conjugate-linear map `x ↦ F (conj x)`, `Matrix.toEuclideanConjLin F`, whose composite with
itself is `F * F.map star`. Inserting `E` to the right of
`X` and contracting the first two factors against `E†` acts on `X` as the matrix `F * F.map star`
(`Matrix.whiskerLeft_cup_comp_dagger_cup`); so when `F * F.map star = c • 1` this zigzag is `c`
times the identity, `(E* ⊗ 1)(1 ⊗ E) = c 1`. Consequently the normalized cup `E / √|c|` is a signed
cup whose zigzag sign is the sign of `c` (`Matrix.isSignedCup_smul_cup`). It is the coevaluation of
the self-duality `IsSignedCup.exactPairing`, whose norm product is `‖E‖² / |c|`; in the
representation category of `O_F^+`, where `E` is an intertwiner, this bounds the intrinsic
dimension of the fundamental representation. This bound is at least `n`, with equality
exactly when `F` is a scalar multiple of a unitary matrix (`Matrix.card_le_norm_smul_cup_sq`,
`Matrix.norm_smul_cup_sq_eq_card_iff`).

For example `F = [[0, 1], [-2, 0]]` has `F * F.map star = -2 • 1`, so its cup `-2 e₀ ⊗ e₁ + e₁ ⊗ e₀`
has squared norm `5`, and the normalized cup has zigzag sign `-1` and norm product `5 / 2 > 2`.

For an exact pairing whose coevaluation is a signed cup `F.cup`,
`Matrix.isStandard_iff_of_isSignedCup` characterizes standardness by
`(F.conjTranspose * F).transpose = F * F.conjTranspose`. The criterion quantifies over
all endomorphisms in the finite-dimensional Hilbert category.

## Main declarations

* `Matrix.toEuclideanConjLin`: the conjugate-linear map `x ↦ F (conj x)`.
* `Matrix.cupVector`, `Matrix.cup`: the vector `E(1)` and the morphism `E`.
* `Matrix.whiskerLeft_cup_comp_dagger_cup`: the zigzag of `E` is the operator of `F * F.map star`.
* `Matrix.isSignedCup_smul_cup`: `E / √|c|` has zigzag sign the sign of `c`.
* `Matrix.isStandard_iff_of_isSignedCup`: standardness is equality of the two Gram matrices
  after transposing the first.
* `Matrix.norm_cup_sq`: `‖E‖² = ∑ᵢⱼ ‖F_ij‖²`.
* `Matrix.card_le_norm_smul_cup_sq`, `Matrix.norm_smul_cup_sq_eq_card_iff`: the norm product of
  the normalized cup is at least `n`, with equality exactly for scalar multiples of unitaries.

## References

* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244, Proposition 1 and Lemma 1.
* S. Malacarne, *Woronowicz's Tannaka–Krein duality and free orthogonal quantum groups*,
  Math. Scand. 122 (2018), 151–160, §2 and Lemma 2.1.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.5.
  Their sign parameter for a self-conjugate object is the negative of the zigzag sign used here.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct TauCeti

universe u

namespace Matrix

section ConjLin

variable {𝕜 : Type*} [RCLike 𝕜] {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The conjugate-linear map `x ↦ F (conj x)` of a matrix `F`, where `conj` conjugates each
coordinate. -/
def toEuclideanConjLin (F : Matrix m n 𝕜) : EuclideanSpace 𝕜 n →ₗ⋆[𝕜] EuclideanSpace 𝕜 m :=
  (toEuclideanLin F).comp (EuclideanSpace.basisFun n 𝕜).conjugation.toLinearEquiv.toLinearMap

omit [Fintype m] [DecidableEq m] in
/-- The conjugate-linear map of `F` conjugates the coordinates and then applies `F`. -/
theorem toEuclideanConjLin_apply (F : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    F.toEuclideanConjLin x =
      toEuclideanLin F ((EuclideanSpace.basisFun n 𝕜).conjugation x) := (rfl)

omit [Fintype m] [DecidableEq m] in
/-- On a coordinate vector the conjugate-linear map of `F` agrees with `F`. -/
theorem toEuclideanConjLin_single_one (F : Matrix m n 𝕜) (i : n) :
    F.toEuclideanConjLin (EuclideanSpace.single i 1) =
      toEuclideanLin F (EuclideanSpace.single i 1) := by
  rw [toEuclideanConjLin_apply, ← EuclideanSpace.basisFun_apply, OrthonormalBasis.conjugation_basis]

/-- The composite of the conjugate-linear maps of `F` and `G` is the linear map of
`F * G.map star`. -/
theorem toEuclideanConjLin_toEuclideanConjLin (F : Matrix l m 𝕜) (G : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    F.toEuclideanConjLin (G.toEuclideanConjLin x) = toEuclideanLin (F * G.map star) x := by
  ext i
  simp only [toEuclideanConjLin_apply, toLpLin_apply, mulVec, dotProduct,
    EuclideanSpace.basisFun_conjugation_apply, star_sum, star_mul', star_star, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_apply, Matrix.map_apply, mul_assoc]
  exact Finset.sum_comm

end ConjLin

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The vector `∑ᵢⱼ F_ji eᵢ ⊗ eⱼ` in `𝕜ⁿ ⊗ 𝕜ⁿ` attached to a square matrix `F`. When
`F * F.map star = c • 1` for real `c ≠ 0`, this is the vector `E(1)` through which the
fundamental representation
of the free orthogonal quantum group `O_F^+` is self-conjugate. It is the vector of the
conjugate-linear map `x ↦ F (conj x)`. -/
abbrev cupVector (F : Matrix n n 𝕜) : EuclideanSpace 𝕜 n ⊗[𝕜] EuclideanSpace 𝕜 n :=
  F.toEuclideanConjLin.cupVector

/-- The cup vector is the double sum of the matrix coefficients in the tensor basis. -/
theorem cupVector_def (F : Matrix n n 𝕜) :
    F.cupVector = ∑ i, ∑ j, EuclideanSpace.single i (F j i) ⊗ₜ EuclideanSpace.single j 1 := by
  have h (i : n) : toEuclideanLin F (EuclideanSpace.single i 1) =
      ∑ j, F j i • EuclideanSpace.single j (1 : 𝕜) := by
    ext k
    simp [Pi.single_apply]
  have hs (i j : n) :
      EuclideanSpace.single i (F j i) = F j i • EuclideanSpace.single i (1 : 𝕜) := by
    ext k
    simp
  rw [cupVector, LinearMap.cupVector_eq_sum _ (EuclideanSpace.basisFun n 𝕜)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, toEuclideanConjLin_single_one, h, tmul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hs, smul_tmul]

/-- The inner product of `Matrix.cupVector F` with an elementary tensor `x ⊗ y` is
`∑ᵢⱼ conj (F_ji) xᵢ yⱼ`. -/
theorem inner_cupVector_tmul (F : Matrix n n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    inner 𝕜 F.cupVector (x ⊗ₜ y) = ∑ i, ∑ j, star (F j i) * x i * y j := by
  simp only [cupVector_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.inner_single_left, mul_assoc]

/-- The squared norm of `Matrix.cupVector F` is the squared Hilbert–Schmidt norm of `F`. -/
theorem norm_cupVector_sq (F : Matrix n n 𝕜) :
    ‖F.cupVector‖ ^ 2 = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner 𝕜, Finset.sum_comm]
  nth_rw 2 [cupVector_def]
  simp only [inner_sum, inner_cupVector_tmul, PiLp.single_apply]
  simp [RCLike.star_def, RCLike.conj_mul]

/-- The zero matrix has zero cup vector. -/
@[simp] theorem cupVector_zero : (0 : Matrix n n 𝕜).cupVector = 0 := by
  have hz (i : n) : EuclideanSpace.single i (0 : 𝕜) = 0 :=
    (PiLp.single_eq_zero_iff 2 i).2 rfl
  simp [cupVector_def, hz]

/-- Acting on the first factor of a matrix cup computes the trace against `Fᴴ F`,
with the transpose determined by the convention `F_ji eᵢ ⊗ eⱼ`. -/
theorem inner_cupVector_map_left (F : Matrix n n 𝕜)
    (f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) :
    inner 𝕜 F.cupVector (TensorProduct.map f LinearMap.id F.cupVector) =
      (F.conjTranspose * F * (Matrix.toEuclideanLin.symm f).transpose).trace := by
  obtain ⟨A, rfl⟩ := Matrix.toEuclideanLin.surjective f
  rw [LinearEquiv.symm_apply_apply]
  nth_rw 2 [cupVector_def]
  simp only [map_sum, map_tmul, LinearMap.id_apply, inner_sum, inner_cupVector_tmul,
    toEuclideanLin_apply_single_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.trace]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.diag_apply, Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Acting on the second factor of a matrix cup computes the trace against `F Fᴴ`. -/
theorem inner_cupVector_map_right (F : Matrix n n 𝕜)
    (f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) :
    inner 𝕜 F.cupVector (TensorProduct.map LinearMap.id f F.cupVector) =
      (F * F.conjTranspose * Matrix.toEuclideanLin.symm f).trace := by
  obtain ⟨A, rfl⟩ := Matrix.toEuclideanLin.surjective f
  rw [LinearEquiv.symm_apply_apply]
  nth_rw 2 [cupVector_def]
  simp only [map_sum, map_tmul, LinearMap.id_apply, inner_sum, inner_cupVector_tmul,
    toEuclideanLin_apply_single_apply, PiLp.single_apply, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.trace]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diag_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

variable {𝕜 : Type u} [RCLike 𝕜] {n : Type u} [Fintype n] [DecidableEq n]

/-- The cup `E : 𝟙 ⟶ X ⊗ X` of a square matrix `F`, for `X = 𝕜ⁿ` in the category of
finite-dimensional Hilbert spaces: it sends `1` to `Matrix.cupVector F = ∑ᵢⱼ F_ji eᵢ ⊗ eⱼ`. It is
the cup of the conjugate-linear map `x ↦ F (conj x)`. -/
abbrev cup (F : Matrix n n 𝕜) :
    𝟙_ (FDHilbertCat.{u, u} 𝕜) ⟶
      FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ⊗ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) :=
  LinearMap.cup (X := FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n))
    (Y := FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n)) F.toEuclideanConjLin

/-- The cup of the zero matrix is the zero morphism. -/
@[simp] theorem cup_zero : (0 : Matrix n n 𝕜).cup = 0 := by
  ext1
  simp

/-- The left closure of a matrix cup is its inner product with the action on the
first tensor factor. -/
theorem cup_whiskerRight_dagger_cup_apply (F : Matrix n n 𝕜)
    (f : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :
    (InducedCategory.Hom.hom (F.cup ≫ ObjectProperty.homMk f ▷
        FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ≫ dagger F.cup) : 𝕜 →L[𝕜] 𝕜) 1 =
      inner 𝕜 F.cupVector (TensorProduct.map f.toLinearMap LinearMap.id F.cupVector) := by
  have h : f.rTensor (EuclideanSpace 𝕜 n) F.cupVector =
      TensorProduct.map f.toLinearMap LinearMap.id F.cupVector := by
    rw [ContinuousLinearMap.rTensor_apply, LinearMap.rTensor_def]
  rw [LinearMap.cup_comp_comp_dagger_cup, FDHilbertCat.whiskerRight_hom, HilbertCat.hom_eq,
    ObjectProperty.smul_hom, ObjectProperty.FullSubcategory.id_hom, HilbertCat.id_eq_id,
    ObjectProperty.homMk_hom, ← h]
  -- The scalar multiple `c • id` of the identity of `𝕜` sends `1` to `c * 1`.
  exact mul_one _

/-- The right closure of a matrix cup is its inner product with the action on the
second tensor factor. -/
theorem cup_whiskerLeft_dagger_cup_apply (F : Matrix n n 𝕜)
    (f : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :
    (InducedCategory.Hom.hom (F.cup ≫ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ◁
        ObjectProperty.homMk f ≫ dagger F.cup) : 𝕜 →L[𝕜] 𝕜) 1 =
      inner 𝕜 F.cupVector (TensorProduct.map LinearMap.id f.toLinearMap F.cupVector) := by
  have h : f.lTensor (EuclideanSpace 𝕜 n) F.cupVector =
      TensorProduct.map LinearMap.id f.toLinearMap F.cupVector := by
    rw [ContinuousLinearMap.lTensor_apply, LinearMap.lTensor_def]
  rw [LinearMap.cup_comp_comp_dagger_cup, FDHilbertCat.whiskerLeft_hom, HilbertCat.hom_eq,
    ObjectProperty.smul_hom, ObjectProperty.FullSubcategory.id_hom, HilbertCat.id_eq_id,
    ObjectProperty.homMk_hom, ← h]
  -- The scalar multiple `c • id` of the identity of `𝕜` sends `1` to `c * 1`.
  exact mul_one _

/-- The squared norm of the cup of `F` is the squared Hilbert–Schmidt norm of `F`. -/
theorem norm_cup_sq (F : Matrix n n 𝕜) : ‖F.cup‖ ^ 2 = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  rw [LinearMap.norm_cup, norm_cupVector_sq]

/-- Inserting the cup `E` of `F` to the right of `X = 𝕜ⁿ` and contracting the first two factors
against `E†` acts on `X` as the matrix `F * F.map star`, up to the unitors. -/
theorem whiskerLeft_cup_comp_dagger_cup (F : Matrix n n 𝕜) :
    FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ◁ F.cup ≫ (α_ _ _ _).inv ≫
        dagger F.cup ▷ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) =
      (ρ_ _).hom ≫ ObjectProperty.homMk (toEuclideanCLM (n := n) (𝕜 := 𝕜) (F * F.map star)) ≫
        (λ_ _).inv := by
  have h : LinearMap.toContinuousLinearMap (F.toEuclideanConjLin.comp F.toEuclideanConjLin) =
      toEuclideanCLM (n := n) (𝕜 := 𝕜) (F * F.map star) :=
    ContinuousLinearMap.ext fun x ↦ F.toEuclideanConjLin_toEuclideanConjLin F x
  rw [LinearMap.whiskerLeft_cup_comp_dagger_cup, ← h]

/-- If `F * F.map star = c • 1`, the cup `E` of `F` satisfies `(E* ⊗ 1)(1 ⊗ E) = c 1`, with the
associator and unitors inserted. -/
theorem whiskerLeft_cup_comp_dagger_cup_of_mul_map_star_eq (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) :
    FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ◁ F.cup ≫ (α_ _ _ _).inv ≫
        dagger F.cup ▷ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) =
      (c : 𝕜) • ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [whiskerLeft_cup_comp_dagger_cup, hF, map_smul, map_one]
  have : (ObjectProperty.homMk ((c : 𝕜) • (1 : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)) :
      FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n) ⟶ FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n)) =
      (c : 𝕜) • 𝟙 _ := by
    ext1
    rw [ObjectProperty.smul_hom,
      ObjectProperty.FullSubcategory.id_hom, HilbertCat.id_eq_id, ObjectProperty.homMk_hom,
      ContinuousLinearMap.one_def]
  rw [this, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

/-- If `F * F.map star = c • 1` with `c ≠ 0`, the normalized cup `E / √|c|` of `F` is a signed cup
whose zigzag sign `s` is the sign of `c`, so it is the coevaluation of a signed self-duality of
`𝕜ⁿ`. -/
theorem isSignedCup_smul_cup (F : Matrix n n 𝕜) {c : ℝ} (hF : F * F.map star = (c : 𝕜) • 1)
    (hc : c ≠ 0) {s : ℤˣ} (hs : ((s : ℤ) : ℝ) * |c| = c) :
    IsSignedCup s ((((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup) := by
  rw [isSignedCup_iff, dagger_smul, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    smul_smul, whiskerLeft_cup_comp_dagger_cup_of_mul_map_star_eq F hF, smul_smul,
    ← Int.cast_smul_eq_zsmul 𝕜]
  refine congrArg (· • _) ?_
  have hc' : 0 < |c| := abs_pos.2 hc
  have h : (Real.sqrt |c|)⁻¹ * (Real.sqrt |c|)⁻¹ * c = ((s : ℤ) : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt hc'.le, inv_mul_eq_div, div_eq_iff hc'.ne']
    exact hs.symm
  rw [RCLike.star_def, RCLike.conj_ofReal]
  exact_mod_cast h

/-- The squared norm of the normalized cup `E / √|c|` of `F` is `∑ᵢⱼ ‖F_ij‖² / |c|`. When
`F * F.map star = c • 1` for real `c ≠ 0`, the evaluation of the signed self-duality has the
same norm, so this is its norm product. -/
theorem norm_smul_cup_sq (F : Matrix n n 𝕜) (c : ℝ) :
    ‖(((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup‖ ^ 2 = (∑ i, ∑ j, ‖F i j‖ ^ 2) / |c| := by
  rw [norm_smul, mul_pow, norm_cup_sq, RCLike.norm_ofReal, abs_inv, inv_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg c), inv_mul_eq_div]

/-- If `F * F.map star = c • 1` with `c ≠ 0`, the squared norm of the normalized cup `E / √|c|` of
`F` is at least `n`. -/
theorem card_le_norm_smul_cup_sq (F : Matrix n n 𝕜) {c : ℝ} (hF : F * F.map star = (c : 𝕜) • 1)
    (hc : c ≠ 0) :
    (Fintype.card n : ℝ) ≤ ‖(((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup‖ ^ 2 := by
  rw [norm_smul_cup_sq, le_div_iff₀ (abs_pos.2 hc)]
  exact F.card_mul_abs_le_sum_norm_sq hF

/-- If `F * F.map star = c • 1` with `c ≠ 0`, the squared norm of the normalized cup `E / √|c|` of
`F` is `n` exactly when `F` is a scalar multiple of a unitary matrix. -/
theorem norm_smul_cup_sq_eq_card_iff (F : Matrix n n 𝕜) {c : ℝ}
    (hF : F * F.map star = (c : 𝕜) • 1) (hc : c ≠ 0) :
    ‖(((Real.sqrt |c|)⁻¹ : ℝ) : 𝕜) • F.cup‖ ^ 2 = Fintype.card n ↔
      ∃ r : 𝕜, ∃ U ∈ Matrix.unitaryGroup n 𝕜, F = r • U := by
  rw [norm_smul_cup_sq, div_eq_iff (abs_ne_zero.2 hc)]
  exact F.sum_norm_sq_eq_card_mul_abs_iff hF

/-- A signed matrix cup is standard exactly when its two Gram operators agree,
with the transpose forced by the convention used for `Matrix.cupVector`. -/
theorem isStandard_iff_of_isSignedCup (F : Matrix n n 𝕜) {s : ℤˣ}
    (hs : IsSignedCup s F.cup)
    (P : ExactPairing (FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n))
      (FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n)))
    (hη : @ExactPairing.coevaluation (FDHilbertCat 𝕜) _ _ _ _ P = F.cup) :
    P.IsStandard ↔ (F.conjTranspose * F).transpose = F * F.conjTranspose := by
  let X := FDHilbertCat.of 𝕜 (EuclideanSpace 𝕜 n)
  let : ExactPairing X X := P
  have hε := (IsSignedCup.iff_evaluation_eq hη).mp hs
  have hrhs (f : X ⟶ X) :
      dagger (ε_ X X) ≫ X ◁ f ≫ ε_ X X = F.cup ≫ X ◁ f ≫ dagger F.cup := by
    rw [hε]
    simp only [dagger_zsmul, dagger_dagger, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
  have htr (A : Matrix n n 𝕜) :
      (F.conjTranspose * F * A.transpose).trace =
        ((F.conjTranspose * F).transpose * A).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact Matrix.trace_mul_comm _ _
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    let f := (Matrix.toEuclideanLin A).toContinuousLinearMap
    have hc := (ExactPairing.isStandard_iff P).mp h (ObjectProperty.homMk f)
    rw [hη, hrhs] at hc
    have hv := congrArg (fun g : 𝟙_ (FDHilbertCat 𝕜) ⟶ 𝟙_ (FDHilbertCat 𝕜) =>
      (InducedCategory.Hom.hom g : 𝕜 →L[𝕜] 𝕜) 1) hc
    rw [cup_whiskerRight_dagger_cup_apply, cup_whiskerLeft_dagger_cup_apply,
      inner_cupVector_map_left, inner_cupVector_map_right] at hv
    simpa only [f, LinearMap.coe_toContinuousLinearMap, LinearEquiv.symm_apply_apply,
      htr] using hv
  · intro h
    apply (ExactPairing.isStandard_iff P).mpr
    intro f
    rw [hη, hrhs]
    ext
    let g := (InducedCategory.Hom.hom f : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)
    have hf : (ObjectProperty.homMk g : X ⟶ X) = f := by
      ext1
      rfl
    have hl := cup_whiskerRight_dagger_cup_apply F g
    have hr := cup_whiskerLeft_dagger_cup_apply F g
    rw [hf] at hl hr
    rw [hl, hr, inner_cupVector_map_left, inner_cupVector_map_right, htr, h]

end Matrix
