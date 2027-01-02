/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Algebra.Ring.GeomSum

/-!
# Multiplication operators in seminormed algebras

This file identifies the underlying linear maps of bounded left and right multiplication
and evaluates their powers. These identities connect the bounded-operator API with the
algebraic multiplication maps and allow power-series calculations on multiplication operators.
Writing `L_x = mul 𝕜 R x` and `R_x = (mul 𝕜 R).flip x`, it records the composition rules
`L_{xy} = L_x ∘ L_y` (`ContinuousLinearMap.mul_apply_mul`) and `R_{xy} = R_y ∘ R_x`
(`ContinuousLinearMap.flip_mul_apply_mul`), the commutation of `L_x` with `R_y`
(`ContinuousLinearMap.commute_mul_apply_flip_mul_apply`), the operator norm of `R_x`, which is
at most `‖x‖` (`ContinuousLinearMap.opNorm_mul_flip_apply_le`) and equals `‖x‖` when `‖1‖ = 1`
(`ContinuousLinearMap.opNorm_mul_flip_apply_of_normOneClass`), and the bound `2 * ‖x‖` on the
commutator operator `L_x - R_x` (`ContinuousLinearMap.opNorm_mul_sub_flip_le`). Mathlib's
`ContinuousLinearMap.opNorm_mul_apply` is the corresponding statement for `L_x`, and Mathlib's
`ContinuousLinearMap.opNorm_mul_flip_apply` gives the same equality for C⋆-rings instead.
It also records the norm of a difference of scalar-to-vector maps, notes that every subsingleton
seminormed algebra is regular, and shows that left multiplication in a regular normed algebra is
faithful (`RegularNormedAlgebra.faithfulSMul`). On the field itself, `c • mul 𝕜 𝕜` is invertible
exactly when `c ≠ 0` (`ContinuousLinearMap.isInvertible_smul_mul_iff`), and in a normed division
algebra multiplication by `z ≠ 0` has inverse multiplication by `z⁻¹`
(`ContinuousLinearMap.isInvertible_mul_apply`, `ContinuousLinearMap.inverse_mul_apply`), and
likewise for right multiplication (`ContinuousLinearMap.isInvertible_flip_mul_apply`,
`ContinuousLinearMap.inverse_flip_mul_apply`).
For unital algebras we also specialize bounded two-sided multiplication `mulLeftRight` when one
factor is `1`, bundle the left regular representation as a unital algebra homomorphism, and give its
inverse norm bound without assuming that the identity has norm one.
In a seminormed algebra acting on itself, the scalar multiplication `lsmul 𝕜 R` is
multiplication (`ContinuousLinearMap.lsmul_eq_mul`).
A scalar map `T : 𝕜 →L[𝕜] 𝕜` acts on any normed space as multiplication by `T 1`
(`ContinuousLinearMap.scalarSMulL`), with the same operator norm.
The two-point operator `TauCeti.powSlope 𝕜 a x n` varies continuously with `(a, x)`
(`TauCeti.continuous_powSlope`) and sends `x - a` to `xⁿ - aⁿ` (`TauCeti.powSlope_sub`).
Finally, exponentiating bounded left or right multiplication by `x` gives multiplication by
`exp x`, over any nontrivially normed field of characteristic zero and without completeness.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜]

/-- The operator norm of a difference of scalar-to-vector maps is the norm of the difference
of their defining vectors. -/
@[simp]
theorem norm_toSpanSingleton_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (a b : E) : ‖toSpanSingleton 𝕜 a - toSpanSingleton 𝕜 b‖ = ‖a - b‖ := by
  simpa only [map_sub, toSpanSingletonLIE_apply] using
    (toSpanSingletonLIE 𝕜 E).norm_map (a - b)

section NonUnital

variable [NonUnitalSeminormedRing R] [NormedSpace 𝕜 R]
  [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

/-- The underlying linear map of bounded left multiplication is algebraic left multiplication. -/
@[simp]
theorem toLinearMap_mul_eq_mulLeft (x : R) :
    (mul 𝕜 R x).toLinearMap = LinearMap.mulLeft 𝕜 x := by
  ext y
  simp

/-- The underlying linear map of bounded right multiplication is algebraic right multiplication. -/
@[simp]
theorem toLinearMap_flip_mul_eq_mulRight (x : R) :
    ((mul 𝕜 R).flip x).toLinearMap = LinearMap.mulRight 𝕜 x := by
  ext y
  simp

/-- Bounded left multiplication by a product is the composite of the left multiplications by the
factors, in the same order: `L_{xy} = L_x ∘ L_y`. This is the bounded form of
`LinearMap.mulLeft_mul`, and `map_mul` of `NonUnitalAlgHom.Lmul` stated as a composite. -/
theorem mul_apply_mul (x y : R) :
    mul 𝕜 R (x * y) = (mul 𝕜 R x).comp (mul 𝕜 R y) :=
  map_mul (NonUnitalAlgHom.Lmul 𝕜 R) x y

/-- Bounded right multiplication by a product is the composite of the right multiplications by the
factors, in the reverse order: `R_{xy} = R_y ∘ R_x`. This is the bounded form of
`LinearMap.mulRight_mul`. -/
theorem flip_mul_apply_mul (x y : R) :
    (mul 𝕜 R).flip (x * y) = ((mul 𝕜 R).flip y).comp ((mul 𝕜 R).flip x) := by
  ext z
  simp [mul_assoc]

/-- Bounded left and right multiplications commute, by associativity. This is the bounded form of
`LinearMap.commute_mulLeft_right`. -/
theorem commute_mul_apply_flip_mul_apply (x y : R) :
    Commute (mul 𝕜 R x) ((mul 𝕜 R).flip y) :=
  ContinuousLinearMap.ext fun z ↦ by simp [mul_assoc]

/-- The operator norm of bounded right multiplication by `x` is at most `‖x‖`. This is the
right-multiplication counterpart of Mathlib's `ContinuousLinearMap.opNorm_mul_apply_le`. -/
@[simp]
theorem opNorm_mul_flip_apply_le (x : R) : ‖(mul 𝕜 R).flip x‖ ≤ ‖x‖ :=
  opNorm_le_bound _ (norm_nonneg x) fun y ↦ by simpa [mul_comm ‖x‖] using norm_mul_le y x

/-- The commutator operator `y ↦ x * y - y * x` has operator norm at most `2 * ‖x‖`. -/
theorem opNorm_mul_sub_flip_le (x : R) : ‖mul 𝕜 R x - (mul 𝕜 R).flip x‖ ≤ 2 * ‖x‖ :=
  (norm_sub_le _ _).trans <| by
    linarith [opNorm_mul_apply_le 𝕜 R x, opNorm_mul_flip_apply_le (𝕜 := 𝕜) x]

/-- Every subsingleton seminormed algebra is trivially regular, since both the algebra and its
bounded endomorphism ring are subsingletons. -/
instance _root_.RegularNormedAlgebra.of_subsingleton [Subsingleton R] :
    RegularNormedAlgebra 𝕜 R where
  isometry_mul' := isometry_subsingleton

end NonUnital

variable (𝕜) in
/-- Left multiplication in a regular normed algebra is faithful. -/
theorem _root_.RegularNormedAlgebra.faithfulSMul [NonUnitalNormedRing R]
    [NormedSpace 𝕜 R] [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R] [RegularNormedAlgebra 𝕜 R] :
    FaithfulSMul R R where
  eq_of_smul_eq_smul h := (isometry_mul 𝕜 R).injective <| by
    ext c
    simpa [smul_eq_mul] using h c

section Unital

variable [SeminormedRing R] [NormedSpace 𝕜 R]
  [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

/-- Specializing the left factor of bounded two-sided multiplication `mulLeftRight 𝕜 R` to `1`
gives the flipped (right-multiplication) operator `(mul 𝕜 R).flip`. -/
@[simp]
theorem mulLeftRight_one : mulLeftRight 𝕜 R (1 : R) = (mul 𝕜 R).flip := by
  ext y x
  simp

/-- Specializing the right factor of `mulLeftRight 𝕜 R` to `1` gives bounded left multiplication
by `x`. -/
@[simp]
theorem mulLeftRight_one_right (x : R) : mulLeftRight 𝕜 R x 1 = mul 𝕜 R x := by
  ext z
  simp

/-- A power of bounded left multiplication acts by the corresponding algebra power. -/
-- Simplify before the generic operator-power rule rewrites the application as an iterate.
@[simp↓]
theorem mul_pow_apply (x y : R) (n : ℕ) :
    ((mul 𝕜 R x) ^ n) y = x ^ n * y := by
  -- Transport the linear-map power identity through the explicit bundling boundary.
  rw [← coe_coe, toLinearMap_pow, toLinearMap_mul_eq_mulLeft,
    LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]

/-- A power of bounded right multiplication acts by the corresponding algebra power. -/
@[simp↓]
theorem flip_mul_pow_apply (x y : R) (n : ℕ) :
    (((mul 𝕜 R).flip x) ^ n) y = y * x ^ n := by
  -- Transport the linear-map power identity through the explicit bundling boundary.
  rw [← coe_coe, toLinearMap_pow, toLinearMap_flip_mul_eq_mulRight,
    LinearMap.pow_mulRight, LinearMap.mulRight_apply]

/-- Evaluation at the identity bounds an element by its left multiplication operator,
without normalizing the norm of the identity. -/
theorem norm_le_opNorm_mul_apply_mul_norm_one (x : R) :
    ‖x‖ ≤ ‖mul 𝕜 R x‖ * ‖(1 : R)‖ := by
  simpa only [mul_apply', mul_one] using (mul 𝕜 R x).le_opNorm (1 : R)

/-- In a seminormed algebra whose identity has norm one, the operator norm of bounded right
multiplication by `x` is `‖x‖`. Mathlib's `ContinuousLinearMap.opNorm_mul_flip_apply` proves the
same equality for C⋆-rings, which need not be unital. -/
@[simp]
theorem opNorm_mul_flip_apply_of_normOneClass [NormOneClass R] (x : R) :
    ‖(mul 𝕜 R).flip x‖ = ‖x‖ :=
  (opNorm_mul_flip_apply_le x).antisymm <| by
    simpa using ((mul 𝕜 R).flip x).le_opNorm (1 : R)

end Unital

/-- In a seminormed algebra acting on itself, scalar multiplication as a continuous bilinear map
is multiplication. -/
theorem lsmul_eq_mul [SeminormedRing R] [NormedAlgebra 𝕜 R] :
    (lsmul 𝕜 R : R →L[𝕜] R →L[𝕜] R) = mul 𝕜 R := by
  ext
  simp

section ScalarSMul

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜 E) in
/-- A scalar map `T : 𝕜 →L[𝕜] 𝕜` acting on `E` as multiplication by `T 1`. -/
noncomputable def scalarSMulL : (𝕜 →L[𝕜] 𝕜) →L[𝕜] E →L[𝕜] E :=
  (lsmul 𝕜 𝕜).comp (apply 𝕜 𝕜 (1 : 𝕜))

/-- Unfolding `ContinuousLinearMap.scalarSMulL`. -/
@[simp]
theorem scalarSMulL_apply_apply (T : 𝕜 →L[𝕜] 𝕜) (v : E) : scalarSMulL 𝕜 E T v = T 1 • v :=
  (rfl)

/-- The scalar map `T` and its action on a nontrivial space have the same operator norm. -/
@[simp]
theorem norm_scalarSMulL_apply [NontrivialTopology E] (T : 𝕜 →L[𝕜] 𝕜) :
    ‖scalarSMulL 𝕜 E T‖ = ‖T‖ := by
  have h : scalarSMulL 𝕜 E T = T 1 • ContinuousLinearMap.id 𝕜 E := by
    ext v
    simp
  rw [h, norm_smul, norm_id, mul_one, ← norm_toSpanSingleton (𝕜 := 𝕜) (T 1)]
  congr 1
  ext
  simp

end ScalarSMul

/-- On the field itself, the bilinear map `(v, w) ↦ c v w`, viewed as a map into the dual, is
invertible exactly when `c ≠ 0`. -/
@[simp]
theorem isInvertible_smul_mul_iff {c : 𝕜} : (c • mul 𝕜 𝕜).IsInvertible ↔ c ≠ 0 := by
  refine ⟨fun h hc ↦ ?_, fun hc ↦ .of_inverse (g := c⁻¹ • apply 𝕜 𝕜 (1 : 𝕜)) ?_ ?_⟩
  · exact one_ne_zero (h.injective (a₁ := 1) (a₂ := 0) (by simp [hc]))
  all_goals ext; simp [hc]

section DivisionRing

variable {R : Type*} [NormedDivisionRing R] [NormedAlgebra 𝕜 R]

/-- Multiplication by a nonzero element of a normed division algebra is an invertible operator. -/
theorem isInvertible_mul_apply {z : R} (hz : z ≠ 0) : (mul 𝕜 R z).IsInvertible :=
  .of_inverse (g := mul 𝕜 R z⁻¹) (by ext; simp [hz]) (by ext; simp [hz])

/-- The inverse of multiplication by `z` is multiplication by `z⁻¹`. This also holds for `z = 0`,
where both sides vanish. -/
@[simp]
theorem inverse_mul_apply (z : R) : (mul 𝕜 R z).inverse = mul 𝕜 R z⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact inverse_eq (by ext; simp [hz]) (by ext; simp [hz])

/-- Right multiplication by a nonzero element of a normed division algebra is an invertible
operator. -/
theorem isInvertible_flip_mul_apply {z : R} (hz : z ≠ 0) : ((mul 𝕜 R).flip z).IsInvertible :=
  .of_inverse (g := (mul 𝕜 R).flip z⁻¹) (by ext; simp [hz])
    (by ext; simp [hz])

/-- The inverse of right multiplication by `z` is right multiplication by `z⁻¹`. This also holds
for `z = 0`, where both sides vanish. -/
@[simp]
theorem inverse_flip_mul_apply (z : R) : ((mul 𝕜 R).flip z).inverse = (mul 𝕜 R).flip z⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact inverse_eq (by ext; simp [hz]) (by ext; simp [hz])

end DivisionRing

end ContinuousLinearMap

namespace AlgHom

variable (𝕜 R : Type*) [NontriviallyNormedField 𝕜] [SeminormedRing R]
  [NormedAlgebra 𝕜 R]

/-- The unital left regular representation by bounded operators. This is the unital
version of `NonUnitalAlgHom.Lmul`. -/
noncomputable def Lmul : R →ₐ[𝕜] R →L[𝕜] R :=
  { NonUnitalAlgHom.Lmul 𝕜 R with
    map_one' := by ext x; simp
    commutes' := fun c ↦ by ext x; simp [Algebra.algebraMap_eq_smul_one] }

/-- The left regular representation has the usual continuous multiplication map as its
underlying function. -/
@[simp]
theorem coe_Lmul : ⇑(Lmul 𝕜 R) = ContinuousLinearMap.mul 𝕜 R := (rfl)

/-- The left regular representation is faithful, as can be seen by evaluation at one. -/
theorem Lmul_injective : Function.Injective (Lmul 𝕜 R) := by
  intro x y h
  simpa using DFunLike.congr_fun h (1 : R)

end AlgHom

namespace TauCeti

section PowSlope

open Finset

variable (𝕜 : Type*) {𝔸 : Type*} [NontriviallyNormedField 𝕜] [SeminormedRing 𝔸]
  [NormedAlgebra 𝕜 𝔸]

/-- The two-point slope of the power map in a seminormed algebra. The powers of `x`
act on the left and the powers of `a` on the right. -/
noncomputable def powSlope (a x : 𝔸) (n : ℕ) : 𝔸 →L[𝕜] 𝔸 :=
  ∑ j ∈ range n, ContinuousLinearMap.mulLeftRight 𝕜 𝔸 (x ^ j) (a ^ (n - 1 - j))

/-- The power slope as a sum of left and right multiplication operators. -/
theorem powSlope_def (a x : 𝔸) (n : ℕ) :
    powSlope 𝕜 a x n =
      ∑ j ∈ range n, ContinuousLinearMap.mulLeftRight 𝕜 𝔸 (x ^ j) (a ^ (n - 1 - j)) :=
  (rfl)

/-- Evaluating the power slope inserts the direction between the two powers. -/
theorem powSlope_apply (a x v : 𝔸) (n : ℕ) :
    powSlope 𝕜 a x n v = ∑ j ∈ range n, x ^ j * v * a ^ (n - 1 - j) := by
  simp [powSlope_def]

/-- The power slope is jointly continuous in both points in the operator norm. -/
theorem continuous_powSlope (n : ℕ) :
    Continuous fun p : 𝔸 × 𝔸 ↦ powSlope 𝕜 p.1 p.2 n := by
  unfold powSlope
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((ContinuousLinearMap.mulLeftRight 𝕜 𝔸).continuous.comp
    (continuous_snd.pow j)).clm_apply (continuous_fst.pow (n - 1 - j))

/-- Applying the slope to the increment gives the exact difference of powers. -/
@[simp]
theorem powSlope_sub (a x : 𝔸) (n : ℕ) :
    powSlope 𝕜 a x n (x - a) = x ^ n - a ^ n := by
  rw [powSlope_apply, sum_range_pow_mul_sub_mul_pow]

end PowSlope

open NormedSpace

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedRing R]
  [NormedAlgebra 𝕜 R]

/-- Exponentiating the bounded left-multiplication operator gives the operator of left
multiplication by the algebra exponential. Completeness is not needed: evaluation at `1` is a
continuous left inverse of `ContinuousLinearMap.mul 𝕜 R`, so the exponential series of `x` and of
its left multiplication operator are summable together, and both sides are the junk value `0`
otherwise. -/
theorem exp_mulLeft (x : R) :
    exp (ContinuousLinearMap.mul 𝕜 R x) = ContinuousLinearMap.mul 𝕜 R (exp x) := by
  have hinv : Function.LeftInverse (ContinuousLinearMap.apply 𝕜 R (1 : R))
      (ContinuousLinearMap.mul 𝕜 R) := fun z => by simp
  simp only [exp_eq_tsum 𝕜]
  rw [hinv.map_tsum _ (ContinuousLinearMap.mul 𝕜 R).continuous
    (ContinuousLinearMap.apply 𝕜 R (1 : R)).continuous]
  refine tsum_congr fun n => ?_
  ext z
  simp [ContinuousLinearMap.mul_pow_apply]

/-- Exponentiating the bounded right-multiplication operator gives the operator of right
multiplication by the algebra exponential. As for `TauCeti.exp_mulLeft`, completeness is not
needed. -/
theorem exp_mulRight (x : R) :
    exp ((ContinuousLinearMap.mul 𝕜 R).flip x) =
      (ContinuousLinearMap.mul 𝕜 R).flip (exp x) := by
  have hinv : Function.LeftInverse (ContinuousLinearMap.apply 𝕜 R (1 : R))
      (ContinuousLinearMap.mul 𝕜 R).flip := fun z => by simp
  simp only [exp_eq_tsum 𝕜]
  rw [hinv.map_tsum _ (ContinuousLinearMap.mul 𝕜 R).flip.continuous
    (ContinuousLinearMap.apply 𝕜 R (1 : R)).continuous]
  refine tsum_congr fun n => ?_
  ext z
  simp [ContinuousLinearMap.flip_mul_pow_apply]

/-- Exponentiating the bounded left-multiplication operator gives left multiplication by the
algebra exponential. -/
@[simp]
theorem exp_mulLeft_apply (x y : R) :
    exp (ContinuousLinearMap.mul 𝕜 R x) y = exp x * y := by
  rw [exp_mulLeft, ContinuousLinearMap.mul_apply']

/-- Exponentiating the bounded right-multiplication operator gives right multiplication by the
algebra exponential. -/
@[simp]
theorem exp_mulRight_apply (x y : R) :
    exp ((ContinuousLinearMap.mul 𝕜 R).flip x) y = y * exp x := by
  rw [exp_mulRight, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

end TauCeti
