/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Normed.Operator.LoweringExponential

/-!
# Exponentiating the commutator operator

In a real Banach algebra, exponentiating the continuous commutator operator
`y ↦ x * y - y * x` gives conjugation by `exp x`. This is the Banach-algebra shadow of the Lie-group
identity `Ad (lieExp X) = exp (ad X)`. The underlying linear map of the bounded commutator is
Mathlib's `LieAlgebra.ad` for the associative-ring Lie bracket. The commutator itself works in
compatible nonunital seminormed algebras over any nontrivially normed field; the identification
with `LieAlgebra.ad` uses a unital seminormed algebra. Neither requires completeness. The proof of
the conjugation identity uses the exponentials of bounded left and right multiplication,
`TauCeti.exp_mulLeft_apply` and `TauCeti.exp_mulRight_apply`, which are proved with the other
multiplication-operator identities in `TauCeti/Analysis/Normed/Operator/Mul.lean`.

## Main definitions

* `TauCeti.Lie.continuousCommutator`: the continuous commutator operator associated to an algebra
  element.

## Main results

* `TauCeti.Lie.exp_continuousCommutator_apply`: its operator exponential acts by conjugation.
* `TauCeti.Lie.exp_continuousCommutator`: the corresponding equality of bounded operators.
* `TauCeti.Lie.exp_neg_smul_mul_mul_exp_smul_of_commutator_eq_smul`: conjugation by `exp (-t x)`
  multiplies an eigenvector of `ad x` of eigenvalue `c` by `e^{-t c}`.
* `TauCeti.Lie.hasSum_iterate_continuousCommutator`: the adjoint series
  `∑ₙ (n!)⁻¹ • (ad x)ⁿ y` sums to `exp x * y * exp (-x)`.
* `TauCeti.Lie.exp_mul_mul_exp_neg_eq_cos_smul_add_sin_smul`: conjugation by `exp x` rotates a pair
  of elements on which the commutator with `x` acts as an infinitesimal rotation.
* `TauCeti.Lie.exp_smul_mul_mul_exp_neg_smul_eq_neg`: at half the period this conjugation is `-1`.
* `TauCeti.Lie.apply_exp_apply_eq_exp_mul_mul_exp_neg`: a bounded operator intertwining `A` with
  the commutator by `x` carries `exp A` to conjugation by `exp x`.
* `TauCeti.Lie.eventually_forall_mul_sub_mul_mem_of_exp_mul_mul_exp_neg_sub_mem`: for `x` near `0`,
  if conjugation by `exp x` minus the identity maps `S` into a closed `T ≤ S`, so does the
  commutator with `x`.
* `TauCeti.Lie.continuousCommutator_toLinearMap`: its underlying linear map is Mathlib's
  `LieAlgebra.ad`.
-/

public section

noncomputable section

namespace TauCeti.Lie

open NormedSpace
open scoped Nat Topology

section NonUnital

variable (𝕜 : Type*) {R : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing R] [NormedSpace 𝕜 R]
  [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

/-- The continuous-linear family of endomorphisms `y ↦ x * y - y * x`. -/
def continuousCommutator : R →L[𝕜] R →L[𝕜] R :=
  ContinuousLinearMap.mul 𝕜 R - (ContinuousLinearMap.mul 𝕜 R).flip

@[simp]
theorem continuousCommutator_apply (x y : R) :
    continuousCommutator 𝕜 x y = x * y - y * x := by
  simp [continuousCommutator]

end NonUnital

section AlgebraicAdjoint

variable (𝕜 : Type*) {R : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedRing R] [NormedAlgebra 𝕜 R]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The continuous commutator is the bounded realization of Mathlib's algebraic adjoint map for
the ring-commutator bracket supplied by `LieRing.ofAssociativeRing`. Callers who restate the
right-hand side should enable that instance locally. -/
theorem continuousCommutator_toLinearMap (x : R) :
    (continuousCommutator 𝕜 x).toLinearMap = LieAlgebra.ad 𝕜 R x := by
  rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right]
  ext y
  simp [continuousCommutator]

end AlgebraicAdjoint

section Complete

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Exponentiating the continuous commutator operator gives conjugation by the algebra
exponential. -/
@[simp]
theorem exp_continuousCommutator_apply (x y : R) :
    exp (continuousCommutator ℝ x) y = exp x * y * exp (-x) := by
  let L := ContinuousLinearMap.mul ℝ R x
  let R' := (ContinuousLinearMap.mul ℝ R).flip x
  have hcomm : Commute L R' := by
    ext z
    simp only [L, R', mul_apply_eq_comp, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, mul_assoc]
  have hcommutator : continuousCommutator ℝ x = L - R' := by
    rw [continuousCommutator, sub_apply]
  rw [hcommutator, sub_eq_add_neg, exp_add_of_commute hcomm.neg_right,
    mul_apply_eq_comp]
  have hneg : -R' = (ContinuousLinearMap.mul ℝ R).flip (-x) := by
    simpa only [R'] using (map_neg (ContinuousLinearMap.mul ℝ R).flip x).symm
  rw [hneg, exp_mulRight_apply, exp_mulLeft_apply, mul_assoc]

/-- Exponentiating the continuous commutator gives the bounded conjugation operator. -/
theorem exp_continuousCommutator (x : R) :
    exp (continuousCommutator ℝ x) =
      ContinuousLinearMap.mulLeftRight ℝ R (exp x) (exp (-x)) := by
  ext y
  simp

/-- **Conjugation by `exp (-t x)` scales the eigenvectors of `ad x`**: if `x * y - y * x = c • y`,
then `exp (-t x) * y * exp (t x) = e^{-t c} y`. -/
theorem exp_neg_smul_mul_mul_exp_smul_of_commutator_eq_smul {x y : R} {c : ℝ}
    (h : x * y - y * x = c • y) (t : ℝ) :
    exp ((-t) • x) * y * exp (t • x) = Real.exp (-t * c) • y := by
  have hy : continuousCommutator ℝ ((-t) • x) y = (-t * c) • y := by
    rw [map_smul, smul_apply, continuousCommutator_apply, h, smul_smul]
  have hexp := ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hy
  rwa [exp_continuousCommutator_apply, neg_smul, neg_neg, ← neg_smul, ← Real.exp_eq_exp_ℝ] at hexp

/-- **The adjoint series**: `exp x * y * exp (-x)` is the sum of the series
`∑ₙ (n!)⁻¹ • (ad x)ⁿ y`, where `ad x` is the commutator operator `z ↦ x * z - z * x`. -/
theorem hasSum_iterate_continuousCommutator (x y : R) :
    HasSum (fun n ↦ (n !⁻¹ : ℝ) • (continuousCommutator ℝ x)^[n] y) (exp x * y * exp (-x)) := by
  have h := (ContinuousLinearMap.apply ℝ R y).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (continuousCommutator ℝ x))
  rw [ContinuousLinearMap.apply_apply, exp_continuousCommutator_apply] at h
  convert h using 2 with n
  rw [ContinuousLinearMap.apply_apply, smul_apply, FunLike.coe_pow_eq_iterate]

/-- **Conjugation by an exponential rotates a pair of elements.** If the commutator with `x` acts on
`y` and `z` as `a` times a quarter turn, that is `x * y - y * x = a • z` and
`x * z - z * x = -(a • y)`, then `exp x * y * exp (-x) = cos a • y + sin a • z`. -/
theorem exp_mul_mul_exp_neg_eq_cos_smul_add_sin_smul {x y z : R} {a : ℝ}
    (hy : x * y - y * x = a • z) (hz : x * z - z * x = -(a • y)) :
    exp x * y * exp (-x) = Real.cos a • y + Real.sin a • z := by
  rw [← continuousCommutator_apply ℝ] at hy hz
  rw [← exp_continuousCommutator_apply]
  exact ContinuousLinearMap.exp_apply_eq_cos_smul_add_sin_smul _ hy hz

/-- **Half a period of an infinitesimal rotation is `-1`.** If `x * y - y * x = a • z` and
`x * z - z * x = -(b • y)` with `a * b > 0`, then conjugation by `exp ((π / √(a * b)) • x)` sends
`y` to `-y`. -/
theorem exp_smul_mul_mul_exp_neg_smul_eq_neg {x y z : R} {a b : ℝ} (hab : 0 < a * b)
    (hy : x * y - y * x = a • z) (hz : x * z - z * x = -(b • y)) :
    exp ((Real.pi / √(a * b)) • x) * y * exp (-((Real.pi / √(a * b)) • x)) = -y := by
  rw [← continuousCommutator_apply ℝ] at hy hz
  rw [← exp_continuousCommutator_apply, map_smul]
  exact ContinuousLinearMap.exp_pi_div_sqrt_smul_apply_eq_neg _ hab hy hz

/-- **Intertwiners of the commutator carry exponentials to conjugations.** If a bounded operator
`ι : E → R` intertwines `A` with the commutator `y ↦ x * y - y * x`, then
`ι (exp A v) = exp x * ι v * exp (-x)`. For the inclusion of a subspace of `R` invariant under the
commutator, this computes the exponential of the restricted commutator. -/
theorem apply_exp_apply_eq_exp_mul_mul_exp_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ι : E →L[ℝ] R) {A : E →L[ℝ] E} {x : R}
    (h : ∀ v, ι (A v) = x * ι v - ι v * x) (v : E) :
    ι (exp A v) = exp x * ι v * exp (-x) := by
  have hA : ι.comp A = (continuousCommutator ℝ x).comp ι := by
    ext1 w
    simp [h]
  rw [← exp_continuousCommutator_apply, ← ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_exp_of_comp_eq ι hA, ContinuousLinearMap.comp_apply]

variable (R) in
/-- For `x` near `0` in a real Banach algebra and subspaces `T ≤ S` with `T` closed, if
`y ↦ exp x * y * exp (-x) - y` maps `S` into `T`, then so does the commutator
`y ↦ x * y - y * x`. -/
theorem eventually_forall_mul_sub_mul_mem_of_exp_mul_mul_exp_neg_sub_mem :
    ∀ᶠ x : R in 𝓝 0, ∀ S T : Submodule ℝ R, IsClosed (T : Set R) → T ≤ S →
      (∀ y ∈ S, exp x * y * exp (-x) - y ∈ T) → ∀ y ∈ S, x * y - y * x ∈ T := by
  have hcomm : Filter.Tendsto (continuousCommutator ℝ (R := R)) (𝓝 0) (𝓝 0) := by
    simpa using (continuousCommutator ℝ (R := R)).continuous.tendsto 0
  filter_upwards [hcomm.eventually
    (ContinuousLinearMap.eventually_forall_apply_mem_of_exp_apply_sub_mem (𝕜 := ℝ) R)]
    with x hx S T hT hTS
  simpa only [exp_continuousCommutator_apply, continuousCommutator_apply] using hx S T hT hTS

end Complete

end TauCeti.Lie
