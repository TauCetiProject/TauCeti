/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.QuarterPinching
public import TauCeti.Geometry.Manifold.Complex.Ball.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The curvature of the complex unit ball

Let `g` be the complex hyperbolic metric of the open unit ball of a finite-dimensional complex inner
product space `E` (`TauCeti.ComplexUnitBall.riemannianMetric`), `ω` its Kähler form
(`TauCeti.ComplexUnitBall.kahlerForm`), so that `ω(u, v) = g(i u, v)`, and `n = dim_ℂ E`. This file
computes the curvature tensor of `g`:

`R(u, v)w = -(1/2) • (g(v, w) u - g(u, w) v + ω(v, w) i u - ω(u, w) i v - 2 ω(u, v) i w)`,

and draws the following consequences.

* The sectional curvature of the plane spanned by `u` and `v` is
  `-1/2 - (3/2) ω(u, v)² / (‖u‖² ‖v‖² - g(u, v)²)`. It is `-2` on complex lines, that is, the
  holomorphic sectional curvature is constant and equal to `-2`; it is `-1/2` exactly on the planes
  on which `ω` vanishes; and it lies in `[-2, -1/2]`.
* The Ricci tensor is `-(n + 1) g`, so the metric is Kähler–Einstein, and the scalar curvature is
  `-2 n (n + 1)`.
* The Ricci form `Ric(i u, v)` is `-i∂∂bar log det h`, where `h` is the matrix of the metric in an
  orthonormal basis of `E`. This interprets the determinant identity
  `TauCeti.ComplexUnitBall.ddbarSmoothForm_neg_log_det` as a statement about curvature.

The curvature convention is `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`, and the curvature is
that of Mathlib's Levi-Civita connection.

## Main results

* `TauCeti.ComplexUnitBall.curvatureTensor_eq`: the curvature tensor.
* `TauCeti.ComplexUnitBall.inner_curvatureTensor_eq_fubiniStudy`: its relation to the
  algebraic curvature tensor `TauCeti.FourTensor.fubiniStudy`.
* `TauCeti.ComplexUnitBall.sectionalCurvature_eq`: the sectional curvature.
* `TauCeti.ComplexUnitBall.sectionalCurvature_ofComplexManifold`: the holomorphic sectional
  curvature is `-2`.
* `TauCeti.ComplexUnitBall.neg_two_le_sectionalCurvature`,
  `TauCeti.ComplexUnitBall.sectionalCurvature_le_neg_half`: the sectional curvature lies in
  `[-2, -1/2]`.
* `TauCeti.ComplexUnitBall.exists_sectionalCurvature_eq_neg_half`: the value `-1/2` is attained in
  complex dimension at least two.
* `TauCeti.ComplexUnitBall.hasConstantSectionalCurvature_of_finrank_eq_one`: in complex dimension
  one the sectional curvature is `-2`.
* `TauCeti.ComplexUnitBall.ricciTensor_eq`, `TauCeti.ComplexUnitBall.scalarCurvature_eq`: the Ricci
  and scalar curvatures.
* `TauCeti.ComplexUnitBall.ricciTensor_ofComplexManifold_eq_eval₂_ddbarSmoothForm`: the Ricci form
  is `-i∂∂bar log det h`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Bundle Complex CovariantDerivative Manifold
open TauCeti.SmoothAlmostComplexStructure (ofComplexManifold)
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace TauCeti.ComplexUnitBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local notation "∇" => leviCivitaConnection 𝓘(ℝ, E) (ComplexUnitBall E)
local notation "J" => ofComplexManifold E (ComplexUnitBall E)
local notation "Ω" => (kahlerForm : SmoothTwoForm 𝓘(ℝ, E) (ComplexUnitBall E))

/-! ### The curvature tensor -/

omit [FiniteDimensional ℂ E] in
/-- The derivative of the coefficient `⟪y, v⟫ / (1 - ‖y‖²)` of the connection. -/
private theorem exists_hasFDerivAt_coeff (x : ComplexUnitBall E) (v : E) :
    ∃ L : E →L[ℝ] ℂ, HasFDerivAt (fun y : E ↦ (1 - ‖y‖ ^ 2 : ℂ)⁻¹ * inner ℂ y v) L (x : E) ∧
      ∀ u, L u = (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ * inner ℂ u v +
        (inner ℂ (x : E) u + inner ℂ u (x : E)) * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 *
          inner ℂ (x : E) v := by
  obtain ⟨L, hL, hLu⟩ := exists_hasFDerivAt_inv_one_sub_norm_sq x
  refine ⟨_, hL.mul ((hasFDerivAt_id (𝕜 := ℝ) (x : E)).inner ℂ (hasFDerivAt_const v (x : E))),
    fun u ↦ ?_⟩
  simp [hLu]
  ring

/-- The second covariant derivative `∇_u ∇_v w` of constant vector fields. -/
private theorem connection_connection_constantField (x : ComplexUnitBall E) (u v w : E) :
    ∇ (fun y ↦ ∇ (constantField w) y (constantField v y)) x (constantField u x) =
      constantField
        (((1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ * inner ℂ u v +
            (inner ℂ (x : E) u + inner ℂ u (x : E)) * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 *
              inner ℂ (x : E) v) • w +
          ((1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ * inner ℂ u w +
            (inner ℂ (x : E) u + inner ℂ u (x : E)) * (1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 *
              inner ℂ (x : E) w) • v +
          ((1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 * inner ℂ (x : E) v) •
            (inner ℂ (x : E) u • w + inner ℂ (x : E) w • u) +
          ((1 - ‖(x : E)‖ ^ 2 : ℂ)⁻¹ ^ 2 * inner ℂ (x : E) w) •
            (inner ℂ (x : E) u • v + inner ℂ (x : E) v • u)) x := by
  obtain ⟨Lv, hLv, hLvu⟩ := exists_hasFDerivAt_coeff x v
  obtain ⟨Lw, hLw, hLwu⟩ := exists_hasFDerivAt_coeff x w
  have heq : (fun y ↦ ∇ (constantField w) y (constantField v y)) =
      (fun y : ComplexUnitBall E ↦
        constantField (((1 - ‖(y : E)‖ ^ 2 : ℂ)⁻¹ * inner ℂ (y : E) v) • w) y) +
      fun y : ComplexUnitBall E ↦
        constantField (((1 - ‖(y : E)‖ ^ 2 : ℂ)⁻¹ * inner ℂ (y : E) w) • v) y := by
    funext y
    rw [leviCivitaConnection_constantField_apply]
    simp only [Pi.add_apply, constantField_def, ← map_add, smul_add, smul_smul]
  rw [heq, (∇).isCovariantDerivativeOnUniv.add (mdifferentiableAt_smul_constantField hLv w)
    (mdifferentiableAt_smul_constantField hLw v), add_apply,
    leviCivitaConnection_smul_constantField_apply hLv,
    leviCivitaConnection_smul_constantField_apply hLw, hLvu, hLwu]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [map_add, tangentSpaceCastModel_constantField]
  module

/-- **The curvature tensor of the complex unit ball in coordinates**: for the Levi form
`h = h_x` of the Kähler potential, `R(u, v)w = h(u, w) v - h(v, w) u + (h(u, v) - h(v, u)) w`. -/
theorem curvatureTensor_constantField (x : ComplexUnitBall E) (u v w : E) :
    (∇).curvatureTensor x (constantField u x) (constantField v x) (constantField w x) =
      constantField (manifoldLeviForm E kahlerPotential x u w • v -
        manifoldLeviForm E kahlerPotential x v w • u +
        (manifoldLeviForm E kahlerPotential x u v - manifoldLeviForm E kahlerPotential x v u) • w)
          x := by
  rw [(∇).curvatureTensor_apply x (contMDiff_constantField u) (contMDiff_constantField v)
    (contMDiff_constantField w), (∇).curvatureOperator_apply, mlieBracket_constantField, map_zero,
    sub_zero, connection_connection_constantField, connection_connection_constantField]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [map_sub, tangentSpaceCastModel_constantField, manifoldLeviForm_kahlerPotential_apply,
    div_eq_mul_inv, ← inv_pow]
  module

/-- **The curvature tensor of the complex unit ball**:
`R(u, v)w = -(1/2) • (g(v, w) u - g(u, w) v + ω(v, w) i u - ω(u, w) i v - 2 ω(u, v) i w)`, where `g`
is the complex hyperbolic metric and `ω(u, v) = g(i u, v)` its Kähler form. -/
theorem curvatureTensor_eq (x : ComplexUnitBall E) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    (∇).curvatureTensor x u v w = -(1 / 2 : ℝ) •
      (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v + (Ω).eval₂ x v w • J x u - (Ω).eval₂ x u w • J x v -
        (2 * (Ω).eval₂ x u v) • J x w) := by
  obtain ⟨a, rfl⟩ : ∃ a, constantField a x = u := ⟨_, constantField_tangentSpaceCastModel x u⟩
  obtain ⟨b, rfl⟩ : ∃ b, constantField b x = v := ⟨_, constantField_tangentSpaceCastModel x v⟩
  obtain ⟨c, rfl⟩ : ∃ c, constantField c x = w := ⟨_, constantField_tangentSpaceCastModel x w⟩
  -- The Levi form is `h = (g + i ω) / 2`.
  have h (a b : E) : manifoldLeviForm E kahlerPotential x a b =
      ((⟪constantField a x, constantField b x⟫_ℝ / 2 : ℝ) : ℂ) +
        (((Ω).eval₂ x (constantField a x) (constantField b x) / 2 : ℝ) : ℂ) * I := by
    rw [inner_constantField, eval₂_kahlerForm_constantField,
      mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, re_add_im]
  rw [curvatureTensor_constantField, h a c, h b c, h a b, h b a,
    (Ω).eval₂_swap x (constantField b x) (constantField a x),
    real_inner_comm (constantField a x) (constantField b x)]
  simp only [ofComplexManifold_constantField]
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  simp only [map_sub, map_add, map_smul, tangentSpaceCastModel_constantField,
    ← coe_smul (E := E)]
  push_cast
  module

/-- **The curvature of the complex unit ball in terms of the Fubini–Study tensor**: `g(R(u, v)z, w)`
is `1/2` times the algebraic curvature tensor `TauCeti.FourTensor.fubiniStudy` at `(u, v, z, w)`.
The sectional curvature of `fubiniStudy` on an orthonormal pair is its value at `(u, v, u, v)`, and
that of the ball is `g(R(u, v)v, u) = -g(R(u, v)u, v)`. So the sectional curvatures of the ball are
`-1/2` times those of `fubiniStudy`, whose holomorphic sectional curvature is `4`. -/
theorem inner_curvatureTensor_eq_fubiniStudy (x : ComplexUnitBall E)
    (u v z w : TangentSpace 𝓘(ℝ, E) x) :
    ⟪(∇).curvatureTensor x u v z, w⟫_ℝ =
      1 / 2 * FourTensor.fubiniStudy ((J).almostComplexStructureAt x) ![u, v, z, w] := by
  rw [curvatureTensor_eq, FourTensor.fubiniStudy_apply]
  simp only [real_inner_smul_left, inner_sub_left, inner_add_left, eval₂_kahlerForm_eq_inner,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  ring

/-! ### Sectional curvature -/

/-- The value `g(R(u, v)v, u)` of the curvature tensor of the ball on a pair of tangent vectors. -/
theorem inner_curvatureTensor_self (x : ComplexUnitBall E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    ⟪(∇).curvatureTensor x u v v, u⟫_ℝ =
      -(1 / 2) * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) - 3 / 2 * (Ω).eval₂ x u v ^ 2 := by
  rw [curvatureTensor_eq]
  simp only [real_inner_smul_left, inner_sub_left, inner_add_left, ← eval₂_kahlerForm_eq_inner,
    (Ω).eval₂_self, (Ω).eval₂_swap x v u, real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

/-- **The Kähler form is bounded by the area**: `ω(u, v)² ≤ ‖u‖² ‖v‖² - g(u, v)²`. -/
theorem eval₂_kahlerForm_sq_le (x : ComplexUnitBall E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (Ω).eval₂ x u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  -- `ω(u, v)` is unchanged when `v` is replaced by its component `w` orthogonal to `u`.
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [eval₂_kahlerForm_eq_inner]
    simp
  have hu' : 0 < ‖u‖ ^ 2 := by positivity
  set w := ‖u‖ ^ 2 • v - ⟪u, v⟫_ℝ • u with hw
  have hω : (Ω).eval₂ x u w = ‖u‖ ^ 2 * (Ω).eval₂ x u v := by
    simp only [eval₂_kahlerForm_eq_inner, hw, inner_sub_right, real_inner_smul_right]
    rw [← eval₂_kahlerForm_eq_inner x u u, (Ω).eval₂_self]
    ring
  have hnw : ‖w‖ ^ 2 = ‖u‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
    rw [hw, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have hCS := real_inner_mul_inner_self_le (J x u) w
  rw [← eval₂_kahlerForm_eq_inner, inner_ofComplexManifold_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hω, hnw] at hCS
  refine le_of_mul_le_mul_left ?_ (pow_pos hu' 2)
  linarith

/-- **The sectional curvature of the complex unit ball**: on the plane spanned by linearly
independent tangent vectors `u` and `v` it is
`-1/2 - (3/2) ω(u, v)² / (‖u‖² ‖v‖² - g(u, v)²)`. -/
theorem sectionalCurvature_eq (x : ComplexUnitBall E) {u v : TangentSpace 𝓘(ℝ, E) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v =
      -(1 / 2) - 3 / 2 * ((Ω).eval₂ x u v ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2)) := by
  have hdet := (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  rw [sectionalCurvature_apply, inner_curvatureTensor_self]
  rw [Matrix.real_det_gram_fin_two] at hdet ⊢
  simp only [real_inner_self_eq_norm_sq] at hdet ⊢
  field_simp

/-- The sectional curvature of the complex unit ball is at least `-2`. -/
theorem neg_two_le_sectionalCurvature (x : ComplexUnitBall E) {u v : TangentSpace 𝓘(ℝ, E) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    -2 ≤ (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v := by
  rw [sectionalCurvature_eq x huv]
  have := div_le_one_of_le₀ (eval₂_kahlerForm_sq_le x u v)
    ((sq_nonneg _).trans (eval₂_kahlerForm_sq_le x u v))
  linarith

/-- The sectional curvature of the complex unit ball is at most `-1/2`. -/
theorem sectionalCurvature_le_neg_half (x : ComplexUnitBall E) {u v : TangentSpace 𝓘(ℝ, E) x}
    (huv : LinearIndependent ℝ ![u, v]) :
    (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v ≤ -(1 / 2) := by
  rw [sectionalCurvature_eq x huv]
  have := div_nonneg (sq_nonneg ((Ω).eval₂ x u v))
    ((sq_nonneg _).trans (eval₂_kahlerForm_sq_le x u v))
  linarith

/-- The sectional curvature of the complex unit ball is `-1/2` exactly on the planes on which the
Kähler form vanishes. -/
theorem sectionalCurvature_eq_neg_half_iff (x : ComplexUnitBall E)
    {u v : TangentSpace 𝓘(ℝ, E) x} (huv : LinearIndependent ℝ ![u, v]) :
    (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v = -(1 / 2) ↔
      (Ω).eval₂ x u v = 0 := by
  have hdet := (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  rw [Matrix.real_det_gram_fin_two] at hdet
  simp only [real_inner_self_eq_norm_sq] at hdet
  rw [sectionalCurvature_eq x huv, sub_eq_self, mul_eq_zero_iff_left (by norm_num),
    div_eq_zero_iff, or_iff_left hdet.ne', sq_eq_zero_iff]

/-- **The bound `-1/2` is attained** in complex dimension at least two: every nonzero tangent vector
`u` lies in a plane of sectional curvature `-1/2`. -/
theorem exists_sectionalCurvature_eq_neg_half (hE : 2 ≤ Module.finrank ℂ E) (x : ComplexUnitBall E)
    {u : TangentSpace 𝓘(ℝ, E) x} (hu : u ≠ 0) :
    ∃ v : TangentSpace 𝓘(ℝ, E) x, LinearIndependent ℝ ![u, v] ∧
      (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x u v =
        -(1 / 2) := by
  classical
  -- Take `v ≠ 0` orthogonal to `u` and `i u`.
  have hW : (Submodule.span ℝ
      (({u, J x u} : Finset (TangentSpace 𝓘(ℝ, E) x)) : Set (TangentSpace 𝓘(ℝ, E) x)))ᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
    intro h
    have hle : Module.finrank ℝ (Submodule.span ℝ
        (({u, J x u} : Finset (TangentSpace 𝓘(ℝ, E) x)) : Set (TangentSpace 𝓘(ℝ, E) x))) ≤ 2 :=
      (finrank_span_finset_le_card _).trans Finset.card_le_two
    rw [h, finrank_top, TauCeti.finrank_tangentSpace, finrank_real_of_complex] at hle
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have huv : ⟪u, v⟫_ℝ = 0 := hv u (Submodule.subset_span (by simp))
  have hJuv : ⟪J x u, v⟫_ℝ = 0 := hv (J x u) (Submodule.subset_span (by simp))
  have hli : LinearIndependent ℝ ![u, v] :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (by simp [Fin.forall_fin_two, hu, hv0]) <| by
      simp [Pairwise, Fin.forall_fin_two, huv, real_inner_comm u v]
  exact ⟨v, hli, (sectionalCurvature_eq_neg_half_iff x hli).2
    ((eval₂_kahlerForm_eq_inner x u v).trans hJuv)⟩

/-- **The holomorphic sectional curvature of the complex unit ball is `-2`**: this is the sectional
curvature of the complex line spanned by a nonzero tangent vector `v`. -/
theorem sectionalCurvature_ofComplexManifold (x : ComplexUnitBall E) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : v ≠ 0) :
    (∇).sectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x v (J x v) = -2 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  have h0 : ⟪v, J x v⟫_ℝ = 0 := by
    rw [real_inner_comm, ← eval₂_kahlerForm_eq_inner, (Ω).eval₂_self]
  have h1 : ‖J x v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_ofComplexManifold_apply, real_inner_self_eq_norm_sq]
  rw [sectionalCurvature_apply, inner_curvatureTensor_self, Matrix.real_det_gram_fin_two,
    eval₂_kahlerForm_eq_inner]
  simp only [real_inner_self_eq_norm_sq, h0, h1]
  field_simp
  ring

/-- The unit ball of a complex line has constant sectional curvature `-2`. -/
theorem hasConstantSectionalCurvature_of_finrank_eq_one (h : Module.finrank ℂ E = 1) :
    (∇).HasConstantSectionalCurvature (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) (-2) := by
  rw [hasConstantSectionalCurvature_iff]
  intro x
  rw [hasSectionalCurvatureAt_iff]
  intro u v huv
  have hu : u ≠ 0 := huv.ne_zero 0
  obtain ⟨a, rfl⟩ : ∃ a, constantField a x = u := ⟨_, constantField_tangentSpaceCastModel x u⟩
  obtain ⟨b, rfl⟩ : ∃ b, constantField b x = v := ⟨_, constantField_tangentSpaceCastModel x v⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact hu (by rw [constantField_def, map_zero])
  obtain ⟨z, rfl⟩ := exists_smul_eq_of_finrank_eq_one h ha b
  -- The second vector is a real combination of `u` and `i u`.
  have hv : constantField (z • a) x =
      z.im • J x (constantField a x) + z.re • constantField a x := by
    rw [ofComplexManifold_constantField]
    simp only [constantField_def, ← map_smul, ← map_add]
    congr 1
    conv_lhs => rw [← re_add_im z, add_comm, add_smul, mul_smul, coe_smul, coe_smul]
  have hz : z.im ≠ 0 := fun hz ↦ by
    have := LinearIndependent.pair_iff.1 huv z.re (-1) (by rw [hv, hz]; module)
    norm_num at this
  rw [hv, sectionalCurvature_add_smul_right]
  have := (∇).sectionalCurvature_smul_smul (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) x
    (constantField a x) (J x (constantField a x)) 1 z.im one_ne_zero hz
  rw [one_smul] at this
  rw [this, sectionalCurvature_ofComplexManifold x hu]

/-! ### Ricci and scalar curvature -/

/-- **The Ricci tensor of the complex unit ball is `-(n + 1) g`**, where `n = dim_ℂ E`. -/
theorem ricciTensor_eq (x : ComplexUnitBall E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (∇).ricciTensor x u v = -(Module.finrank ℂ E + 1) * ⟪u, v⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  have hdim : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x))) : ℝ) =
      2 * Module.finrank ℂ E := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_real_of_complex]
    push_cast
    ring
  have hsum (a c : TangentSpace 𝓘(ℝ, E) x) : ∑ i, ⟪a, b i⟫_ℝ * ⟪b i, c⟫_ℝ = ⟪a, c⟫_ℝ :=
    b.sum_inner_mul_inner a c
  have hω (a c : TangentSpace 𝓘(ℝ, E) x) : (Ω).eval₂ x a c = -⟪a, J x c⟫_ℝ := by
    rw [(Ω).eval₂_swap, eval₂_kahlerForm_eq_inner, real_inner_comm]
  have hterm (i) : ⟪b i, (∇).curvatureTensor x (b i) u v⟫_ℝ =
      -(1 / 2) * (⟪u, v⟫_ℝ - ⟪v, b i⟫_ℝ * ⟪b i, u⟫_ℝ + ⟪J x v, b i⟫_ℝ * ⟪b i, J x u⟫_ℝ +
        2 * (⟪J x u, b i⟫_ℝ * ⟪b i, J x v⟫_ℝ)) := by
    have h1 : ⟪b i, b i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    have h2 : ⟪b i, J x (b i)⟫_ℝ = 0 := by
      rw [real_inner_comm, ← eval₂_kahlerForm_eq_inner, (Ω).eval₂_self]
    rw [curvatureTensor_eq]
    simp only [real_inner_smul_right, inner_sub_right, inner_add_right, h1, h2, hω (b i),
      real_inner_comm (b i)]
    ring
  rw [ricciTensor_apply, LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.flip_apply, hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, hsum, hsum, inner_ofComplexManifold_apply,
    inner_ofComplexManifold_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdim,
    real_inner_comm u v]
  ring

/-- **The scalar curvature of the complex unit ball is `-2 n (n + 1)`**, where `n = dim_ℂ E`. -/
@[simp]
theorem scalarCurvature_eq (x : ComplexUnitBall E) :
    (∇).scalarCurvature x = -2 * Module.finrank ℂ E * (Module.finrank ℂ E + 1) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  rw [(∇).scalarCurvature_eq_sum x b]
  simp only [ricciTensor_eq, real_inner_self_eq_norm_sq, b.norm_eq_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin,
    TauCeti.finrank_tangentSpace, finrank_real_of_complex]
  push_cast
  ring

/-- The Ricci form `Ric(i u, v)` of the complex unit ball is `-(n + 1) ω`, where `n = dim_ℂ E`. -/
theorem ricciTensor_ofComplexManifold (x : ComplexUnitBall E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (∇).ricciTensor x (J x u) v = -(Module.finrank ℂ E + 1) * (Ω).eval₂ x u v := by
  rw [ricciTensor_eq, eval₂_kahlerForm_eq_inner]

/-- **The Ricci form of the complex unit ball is `-i∂∂bar log det h`**, where `h` is the matrix of
the Levi form of the Kähler potential in an orthonormal basis of `E`. -/
theorem ricciTensor_ofComplexManifold_eq_eval₂_ddbarSmoothForm {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) (x : ComplexUnitBall E)
    (u v : TangentSpace 𝓘(ℝ, E) x) :
    (∇).ricciTensor x (J x u) v = (ddbarSmoothForm _ (contMDiff_neg_log_det b)).eval₂ x u v := by
  rw [ricciTensor_ofComplexManifold, ddbarSmoothForm_neg_log_det,
    Module.finrank_eq_card_basis b.toBasis, SmoothBundleForm.eval₂_neg,
    SmoothForm.eval₂_smul, smul_eq_mul, neg_mul]

end TauCeti.ComplexUnitBall
