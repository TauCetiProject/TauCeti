/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew

/-!
# Oriented Euclidean planes

The quarter turn `J = o.rightAngleRotation` of an oriented Euclidean plane carries the first vector
of every positively oriented orthonormal basis `(e₀, e₁)` to the second, `J e₀ = e₁`, and hence
`J e₁ = -e₀`. So in any such basis `J` is the standard quarter turn,
`J z = ⟪z, e₀⟫ e₁ - ⟪z, e₁⟫ e₀` (`Orientation.rightAngleRotation_eq_inner_smul_sub_inner_smul`).
The area form `ω(x, y)` is nonzero exactly when `x` is nonzero and `y` is not a multiple of `x`
(`Orientation.areaForm_ne_zero_iff`). A linear map `S` is symmetric exactly when `J S` is skew for
`ω` (`Orientation.areaForm_rightAngleRotation_add_areaForm_rightAngleRotation_eq_zero_iff`).

For unit vectors `a`, `b` the inner product and the area form `ω` are the cosine and the sine of
the angle from `a` to `b`: `√(1 - ⟪a, b⟫²) = |ω(a, b)|`, so `⟪a, b⟫ ∈ (-1, 1)` whenever
`ω(a, b) ≠ 0`.

For a unit vector `e`, the pair `(e, J e)` is a positively oriented orthonormal frame. Every vector
expands in it (`Orientation.eq_inner_smul_add_inner_smul`, the quarter-turn case of the expansion
in any orthonormal pair of a plane, `Orthonormal.eq_inner_smul_add_inner_smul`, whose coordinates
satisfy Parseval's identity `Orthonormal.inner_sq_add_inner_sq_eq_norm_sq`), an operator is
determined by its matrix entries in it (`Orientation.ext_inner_frame`), and the trace is the sum
of its diagonal entries (`Orientation.trace_eq_inner_add_inner`, the quarter-turn case of the
same formula in any orthonormal pair of a plane, `Orthonormal.trace_eq_inner_add_inner`).
Products of two values of the area form satisfy the Binet–Cauchy identity
`ω(a, b) ω(u, v) = ⟪a, u⟫ ⟪b, v⟫ - ⟪a, v⟫ ⟪b, u⟫` (`Orientation.areaForm_mul_areaForm`). The
quarter turn is trace-free (`Orientation.trace_rightAngleRotation`), and every operator `A`
satisfies `J A + A† J = (trace A) J`
(`Orientation.rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation`). The
skew-adjoint part of `A` is a multiple of `J`: `A - A† = -(trace (J A)) J`
(`Orientation.sub_adjoint_eq_neg_trace_smul_rightAngleRotation`).

On the complex plane, the continuous oriented volume form is normalized on the standard complex
basis `(1, I)`. On a pair of vectors it is the area form `dx ∧ dy`, `(v, w) ↦ Im (conj v * w)`, and
every real two-form on `ℂ` is a multiple of it
(`ContinuousAlternatingMap.apply_eq_apply_one_I_mul_im`). So multiplying both vectors by `c`
scales it by `|c|²` (`ContinuousAlternatingMap.apply_mul_mul`); in particular it is invariant under
multiplication by `I` (`ContinuousAlternatingMap.apply_I_mul_I_mul`). Contracting `(dx ∧ dy) c`
with a vector `w` gives the one-form `(w.re dy - w.im dx) c`
(`Complex.orientation_volumeFormL_smulRight_curryLeft`).

An orthonormal basis `b` of a Euclidean plane identifies the plane with `ℂ` by
`Complex.isometryOfOrthonormal b`, whose inverse sends `x` to `⟪x, b₀⟫ + i ⟪x, b₁⟫`
(`Complex.isometryOfOrthonormal_symm_apply_eq_mk`), and the complex coordinate so defined carries
the orientation of `b` to the standard orientation of `ℂ`
(`Complex.map_isometryOfOrthonormal_symm_orientation`). This
is the hypothesis under which Mathlib computes the area form, the quarter turn, the Kähler form,
the oriented angle and the rotations of an oriented plane in a complex coordinate
(`Orientation.areaForm_map_complex`, `Orientation.rightAngleRotation_map_complex`,
`Orientation.kahler_map_complex`, `Orientation.oangle_map_complex`,
`Orientation.rotation_map_complex`).

Congruence by an operator `T` multiplies a skew-adjoint operator `A` of a Euclidean plane by the
determinant, `T A T⋆ = det T • A` (`ContinuousLinearMap.mul_mul_star_eq_det_smul`). In an
orthonormal basis this is the identity `M S Mᵀ = det M • S` for `2 × 2` skew-symmetric matrices
(`Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero`). So an orthogonal
transformation commutes with every skew-adjoint operator when it preserves the orientation and
anticommutes with it when it reverses the orientation. A trace-free operator `A` of a Euclidean
plane satisfies `trace (A⋆ A A) = 0` (`ContinuousLinearMap.trace_star_mul_mul_eq_zero`), since
`A² = -(det A) • 1` by the Cayley–Hamilton theorem; in an orthonormal basis `(eᵢ)` this reads
`∑ᵢ ⟪A (A eᵢ), A eᵢ⟫ = 0` (`ContinuousLinearMap.sum_inner_apply_apply_eq_zero_of_trace_eq_zero`).

For a skew-adjoint `j` squaring to `-1` on a Euclidean plane, the coordinates
`c_a(v) = ⟪a, v⟫ + i ⟪j a, v⟫` of a vector `v` in the frame `(a, j a)` (`TauCeti.frameCoord`) are
the Kähler form of the orientation whose quarter turn is `j`
(`TauCeti.exists_orientation_frameCoord_eq_kahler`). So they have norm `‖a‖ ‖v‖`
(`TauCeti.norm_frameCoord`), and a change of frame multiplies them by `conj (c_a(b)) / ‖a‖²`
(`TauCeti.conj_frameCoord_mul_frameCoord`). They turn `j` into multiplication by `i`
(`TauCeti.frameCoord_apply_right`). When the plane is a complex line and `j` is
multiplication by `i`, the coordinate of `c a` is `c ‖a‖²` (`TauCeti.frameCoord_smul_self`), and
every vector is its coordinate in the frame of a unit vector `a` times `a`
(`TauCeti.frameCoord_smul_eq_of_norm_eq_one`): the frame coordinates are the complex coordinates in
the complex-linear frame `t ↦ t a` (`TauCeti.unitFrameEquiv`).
-/

public section

open ComplexConjugate

noncomputable section

namespace Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product plane, an orthonormal pair `(e, e')` is an orthonormal basis: every
vector is `⟪e, v⟫ e + ⟪e', v⟫ e'`. -/
theorem eq_inner_smul_add_inner_smul {e e' : E} (h : Orthonormal ℝ ![e, e'])
    (hE : Module.finrank ℝ E = 2) (v : E) : v = inner ℝ e v • e + inner ℝ e' v • e' := by
  let b := (basisOfOrthonormalOfCardEqFinrank h (by simp [hE])).toOrthonormalBasis
    (by simpa using h)
  have hv := b.sum_repr' v
  simp only [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  exact hv.symm

/-- In a real inner product plane, the trace is the sum of the diagonal entries in an orthonormal
pair `(e, e')`: `trace T = ⟪e, T e⟫ + ⟪e', T e'⟫`. -/
theorem trace_eq_inner_add_inner {e e' : E} (h : Orthonormal ℝ ![e, e'])
    (hE : Module.finrank ℝ E = 2) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = inner ℝ e (T e) + inner ℝ e' (T e') := by
  let b := (basisOfOrthonormalOfCardEqFinrank h (by simp [hE])).toOrthonormalBasis
    (by simpa using h)
  rw [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_two]
  simp [b]

/-- **Parseval's identity in a plane.** In a real inner product plane, the coordinates of `v` in an
orthonormal pair `(e, e')` satisfy `⟪e, v⟫² + ⟪e', v⟫² = ‖v‖²`. -/
theorem inner_sq_add_inner_sq_eq_norm_sq {e e' : E} (h : Orthonormal ℝ ![e, e'])
    (hE : Module.finrank ℝ E = 2) (v : E) :
    inner ℝ e v ^ 2 + inner ℝ e' v ^ 2 = ‖v‖ ^ 2 := by
  have hv := h.eq_inner_smul_add_inner_smul hE v
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => arg 3; rw [hv]
  simp only [inner_add_right, inner_smul_right]
  rw [real_inner_comm e v, real_inner_comm e' v]
  ring

end Orthonormal

namespace TauCeti

/-- **The direction of the frame coordinates of a vector.** If the coordinates
`⟪e, v / ‖v‖⟫ + ⟪e', v / ‖v‖⟫ i` of the direction of `v` in a pair `(e, e')` form a unit complex
number `z`, then `z` is the direction `c / ‖c‖` of the coordinates `c = ⟪e, v⟫ + ⟪e', v⟫ i` of `v`;
in particular `‖c‖ = ‖v‖`. -/
theorem eq_inner_add_inner_mul_I_div_norm_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e e' v : E} {z : ℂ} (hz : ‖z‖ = 1)
    (h : z = inner ℝ e (‖v‖⁻¹ • v) + inner ℝ e' (‖v‖⁻¹ • v) * Complex.I) :
    z = ((inner ℝ e v : ℂ) + inner ℝ e' v * Complex.I) /
      ‖(inner ℝ e v : ℂ) + inner ℝ e' v * Complex.I‖ := by
  set c : ℂ := (inner ℝ e v : ℂ) + inner ℝ e' v * Complex.I
  have hzc : z = c / ‖v‖ := by
    rw [h]
    simp only [c, real_inner_smul_right]
    push_cast
    ring
  have hv : ‖v‖ ≠ 0 := fun h ↦ by simp [hzc, h] at hz
  rw [hzc, norm_div, Complex.norm_real, norm_norm, div_eq_one_iff_eq hv] at hz
  rw [hzc, hz]

end TauCeti

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2)) {b : OrthonormalBasis (Fin 2) ℝ E}

/-- The quarter turn of an oriented plane carries the first vector of a positively oriented
orthonormal basis to the second. -/
theorem rightAngleRotation_basis_zero (hb : b.toBasis.orientation = o) :
    o.rightAngleRotation (b 0) = b 1 := by
  have hω : o.areaForm (b 0) (b 1) = 1 := by
    have h : ![b 0, b 1] = b.toBasis := by
      ext i
      fin_cases i <;> simp
    rw [areaForm_to_volumeForm, o.volumeForm_robust b hb, h, Module.Basis.det_self]
  rw [← b.sum_repr' (o.rightAngleRotation (b 0)), Fin.sum_univ_two]
  simp [inner_rightAngleRotation_right, o.areaForm_swap (b 1), hω]

/-- The quarter turn of an oriented plane carries the second vector of a positively oriented
orthonormal basis to the negative of the first. -/
theorem rightAngleRotation_basis_one (hb : b.toBasis.orientation = o) :
    o.rightAngleRotation (b 1) = -b 0 := by
  rw [← o.rightAngleRotation_basis_zero hb, rightAngleRotation_rightAngleRotation]

/-- A nonzero vector followed by its positive quarter turn gives the original orientation. -/
theorem basisRightAngleRotation_orientation (v : E) (hv : v ≠ 0) :
    (o.basisRightAngleRotation v hv).orientation = o := by
  let b := o.finOrthonormalBasis (by decide) (Fact.out : Module.finrank ℝ E = 2)
  have hb : b.toBasis.orientation = o := Orientation.finOrthonormalBasis_orientation _ _ _
  symm
  rw [← hb, Module.Basis.orientation_eq_iff_det_pos, ← o.volumeForm_robust b hb]
  -- Expose the coercion from the basis to the ordered pair evaluated by the volume form.
  simpa only [hb, Orientation.coe_basisRightAngleRotation, ← Orientation.areaForm_to_volumeForm,
    Orientation.areaForm_rightAngleRotation_right] using real_inner_self_pos.2 hv

/-- In a positively oriented orthonormal basis `(e₀, e₁)`, the quarter turn of an oriented plane
is `z ↦ ⟪z, e₀⟫ e₁ - ⟪z, e₁⟫ e₀`. -/
theorem rightAngleRotation_eq_inner_smul_sub_inner_smul (hb : b.toBasis.orientation = o)
    (z : E) : o.rightAngleRotation z = inner ℝ z (b 0) • b 1 - inner ℝ z (b 1) • b 0 := by
  conv_lhs => rw [← b.sum_repr' z, Fin.sum_univ_two]
  simp [o.rightAngleRotation_basis_zero hb, o.rightAngleRotation_basis_one hb,
    real_inner_comm z, sub_eq_add_neg]

/-- In an oriented plane, `o.areaForm a x = 0` implies the scaled identity
`‖a‖ ^ 2 • x = ⟪a, x⟫ • a`, including when `a = 0`. -/
theorem sq_norm_smul_eq_of_areaForm_eq_zero {a x : E} (h : o.areaForm a x = 0) :
    ‖a‖ ^ 2 • x = inner ℝ a x • a := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, ← o.inner_mul_inner_add_areaForm_mul_areaForm,
    h, zero_mul, add_zero]

/-- The area form `ω(x, y)` is nonzero exactly when `x` is nonzero and `y` is not a multiple of
`x`. -/
theorem areaForm_ne_zero_iff {x y : E} :
    o.areaForm x y ≠ 0 ↔ x ≠ 0 ∧ ∀ c : ℝ, y ≠ c • x := by
  rw [← TauCeti.abs_real_inner_lt_norm_iff,
    ← pow_lt_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero, sq_abs, mul_pow,
    ← o.inner_sq_add_areaForm_sq x y, lt_add_iff_pos_right, sq_pos_iff]

/-- For unit vectors `a`, `b` of an oriented plane, `√(1 - ⟪a, b⟫²) = |ω(a, b)|`: the inner
product and the area form are the cosine and the sine of the angle from `a` to `b`. -/
theorem sqrt_one_sub_inner_sq_eq_abs_areaForm {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    √(1 - inner ℝ a b ^ 2) = |o.areaForm a b| := by
  have h := o.inner_sq_add_areaForm_sq a b
  rw [ha, hb, one_pow, one_mul] at h
  rw [← Real.sqrt_sq_eq_abs, ← h, add_sub_cancel_left]

/-- Two unit vectors of an oriented plane with nonzero area form are not parallel, so their inner
product lies in `(-1, 1)`. -/
theorem inner_mem_Ioo_of_areaForm_ne_zero {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : o.areaForm a b ≠ 0) : inner ℝ a b ∈ Set.Ioo (-1) 1 := by
  have hsq := o.inner_sq_add_areaForm_sq a b
  rw [ha, hb, one_pow, one_mul] at hsq
  have hlt : inner ℝ a b ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero h]
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)

/-- **Symmetric maps are the skew maps for the area form, rotated.** A linear map `S` of an
oriented Euclidean plane is symmetric exactly when `J S`, for the quarter turn `J`, is skew for the
area form: `ω (J (S v)) w + ω v (J (S w)) = 0`. -/
theorem areaForm_rightAngleRotation_add_areaForm_rightAngleRotation_eq_zero_iff
    (S : E →ₗ[ℝ] E) :
    (∀ v w, o.areaForm (o.rightAngleRotation (S v)) w +
        o.areaForm v (o.rightAngleRotation (S w)) = 0) ↔ S.IsSymmetric := by
  -- `ω (J x) y = -⟪x, y⟫` and `ω x (J y) = ⟪x, y⟫`.
  have key (v w : E) : o.areaForm (o.rightAngleRotation (S v)) w +
      o.areaForm v (o.rightAngleRotation (S w)) = inner ℝ v (S w) - inner ℝ (S v) w := by
    rw [areaForm_rightAngleRotation_left, areaForm_rightAngleRotation_right, neg_add_eq_sub]
  simp only [LinearMap.IsSymmetric, key, sub_eq_zero, eq_comm (a := inner ℝ _ (S _))]

section Frame

open Module
open scoped InnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => o.rightAngleRotation

/-- The trace in the positively oriented orthonormal frame `(e, J e)` of an oriented plane:
`trace T = ⟪e, T e⟫ + ⟪J e, T (J e)⟫`. -/
theorem trace_eq_inner_add_inner {e : E} (he : ‖e‖ = 1) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ⟪e, T e⟫_ℝ + ⟪J e, T (J e)⟫_ℝ :=
  (TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id o.inner_rightAngleRotation_swap'
    o.rightAngleRotation_rightAngleRotation he).trace_eq_inner_add_inner Fact.out T

/-- Two linear maps of an oriented plane agree once their matrix entries in the frame `(e, J e)`
agree, for any nonzero `e`. -/
theorem ext_inner_frame {e : E} (he : e ≠ 0) {X Y : E →ₗ[ℝ] E}
    (h : ∀ v ∈ ({e, J e} : Set E), ∀ w ∈ ({e, J e} : Set E), ⟪X v, w⟫_ℝ = ⟪Y v, w⟫_ℝ) :
    X = Y := by
  set b := o.basisRightAngleRotation e he
  refine b.ext fun i ↦ InnerProductSpace.ext_inner_right_basis b fun j ↦ ?_
  have hb : ∀ k, b k ∈ ({e, J e} : Set E) := fun k ↦ by fin_cases k <;> simp [b]
  exact h _ (hb i) _ (hb j)

/-- Every vector of an oriented plane expands in the positively oriented orthonormal frame
`(e, J e)`: `v = ⟪e, v⟫ e + ⟪J e, v⟫ J e`. -/
theorem eq_inner_smul_add_inner_smul {e : E} (he : ‖e‖ = 1) (v : E) :
    v = ⟪e, v⟫_ℝ • e + ⟪J e, v⟫_ℝ • J e :=
  (TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id o.inner_rightAngleRotation_swap'
    o.rightAngleRotation_rightAngleRotation he).eq_inner_smul_add_inner_smul Fact.out v

/-- The quarter turn of an oriented plane is trace-free. -/
@[simp]
theorem trace_rightAngleRotation :
    LinearMap.trace ℝ E ((J : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
  simp [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]

/-- **The Binet–Cauchy identity in an oriented plane**:
`ω(a, b) ω(u, v) = ⟪a, u⟫ ⟪b, v⟫ - ⟪a, v⟫ ⟪b, u⟫`, where `ω` is the area form. -/
theorem areaForm_mul_areaForm (a b u v : E) :
    o.areaForm a b * o.areaForm u v = ⟪a, u⟫_ℝ * ⟪b, v⟫_ℝ - ⟪a, v⟫_ℝ * ⟪b, u⟫_ℝ := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have h (w : E) : ∃ s t : ℝ, w = s • e + t • J e := ⟨_, _, o.eq_inner_smul_add_inner_smul he w⟩
  obtain ⟨a₁, a₂, rfl⟩ := h a
  obtain ⟨b₁, b₂, rfl⟩ := h b
  obtain ⟨u₁, u₂, rfl⟩ := h u
  obtain ⟨v₁, v₂, rfl⟩ := h v
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he]
  ring

/-- In an oriented plane, `J A + A† J = (trace A) J` for every operator `A`. -/
theorem rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation (A : E →L[ℝ] E) :
    (J : E →L[ℝ] E) ∘L A + ContinuousLinearMap.adjoint A ∘L (J : E →L[ℝ] E) =
      LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • (J : E →L[ℝ] E) := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  rw [o.trace_eq_inner_add_inner he]
  obtain ⟨a, c, h₁⟩ : ∃ a c : ℝ, A e = a • e + c • J e :=
    ⟨_, _, o.eq_inner_smul_add_inner_smul he _⟩
  obtain ⟨b, d, h₂⟩ : ∃ b d : ℝ, A (J e) = b • e + d • J e :=
    ⟨_, _, o.eq_inner_smul_add_inner_smul he _⟩
  refine ContinuousLinearMap.coe_injective (o.ext_inner_frame he0 ?_)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp [ContinuousLinearMap.adjoint_inner_left, h₁, h₂, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, he, real_inner_comm e (J e)]

/-- **The skew-adjoint part of an operator of an oriented plane is a multiple of the quarter
turn**: `A - A† = -(trace (J A)) J`. In the frame `(e, J e)` the coefficient
`-trace (J A) = ⟪J e, A e⟫ - ⟪e, A (J e)⟫` is the difference of the off-diagonal entries of `A`. -/
theorem sub_adjoint_eq_neg_trace_smul_rightAngleRotation (A : E →L[ℝ] E) :
    A - ContinuousLinearMap.adjoint A =
      -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L A : E →L[ℝ] E) • (J : E →L[ℝ] E) := by
  -- Apply the previous identity to `J A`, using `J J = -1` and `(J A)† J = A†`.
  have h := o.rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation
    ((J : E →L[ℝ] E) ∘L A)
  have hJJ : (J : E →L[ℝ] E) ∘L (J : E →L[ℝ] E) ∘L A = -A := by ext x; simp
  have hadj : ContinuousLinearMap.adjoint ((J : E →L[ℝ] E) ∘L A) ∘L (J : E →L[ℝ] E) =
      ContinuousLinearMap.adjoint A := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    simp [ContinuousLinearMap.adjoint_inner_right]
  rw [hJJ, hadj, neg_add_eq_sub] at h
  rw [neg_smul, ← h, neg_sub]

end Frame

end Orientation

/-! ### Frame coordinates -/

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The coordinate `⟪a, v⟫ + i ⟪j a, v⟫` of a vector `v` in the frame `(a, j a)` of a real inner
product space. For a complex structure `j` and `a` of unit length, it is the complex coordinate of
`v` in the unitary frame `a`. -/
def frameCoord (j : W →L[ℝ] W) (a v : W) : ℂ :=
  (inner ℝ a v : ℂ) + (inner ℝ (j a) v : ℂ) * Complex.I

theorem frameCoord_def (j : W →L[ℝ] W) (a v : W) :
    frameCoord j a v = (inner ℝ a v : ℂ) + (inner ℝ (j a) v : ℂ) * Complex.I :=
  (rfl)

@[simp]
theorem re_frameCoord (j : W →L[ℝ] W) (a v : W) : (frameCoord j a v).re = inner ℝ a v := by
  simp [frameCoord_def]

@[simp]
theorem im_frameCoord (j : W →L[ℝ] W) (a v : W) : (frameCoord j a v).im = inner ℝ (j a) v := by
  simp [frameCoord_def]

@[simp]
theorem frameCoord_zero_right (j : W →L[ℝ] W) (a : W) : frameCoord j a 0 = 0 := by
  simp [frameCoord_def]

@[simp]
theorem frameCoord_add_right (j : W →L[ℝ] W) (a v w : W) :
    frameCoord j a (v + w) = frameCoord j a v + frameCoord j a w := by
  simp only [frameCoord_def, inner_add_right]
  push_cast
  ring

@[simp]
theorem frameCoord_smul_right (j : W →L[ℝ] W) (a v : W) (t : ℝ) :
    frameCoord j a (t • v) = t * frameCoord j a v := by
  simp only [frameCoord_def, inner_smul_right]
  push_cast
  ring

/-- The coordinate `TauCeti.frameCoord j a` in the frame `(a, j a)`, as a continuous linear map. -/
def frameCoordCLM (j : W →L[ℝ] W) (a : W) : W →L[ℝ] ℂ :=
  (innerSL ℝ a).smulRight (1 : ℂ) + (innerSL ℝ (j a)).smulRight Complex.I

@[simp]
theorem frameCoordCLM_apply (j : W →L[ℝ] W) (a v : W) :
    frameCoordCLM j a v = frameCoord j a v := by
  simp [frameCoordCLM, frameCoord_def]

variable {j : W →L[ℝ] W}

/-- For a skew-adjoint `j` squaring to `-1`, frame coordinates turn `j` into multiplication
by `i`. -/
theorem frameCoord_apply_right (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b))
    (hjj : ∀ a, j (j a) = -a) (a v : W) :
    frameCoord j a (j v) = Complex.I * frameCoord j a v := by
  rw [frameCoord_def, frameCoord_def, inner_apply_apply_of_skew_of_sq_neg_id hj hjj,
    ← neg_neg (inner ℝ a (j v)), ← hj]
  push_cast
  linear_combination (-(inner ℝ (j a) v : ℂ)) * Complex.I_sq

/-- For a skew-adjoint `j`, the coordinate of a frame vector `a` in its own frame `(a, j a)` is
`‖a‖²`. -/
@[simp]
theorem frameCoord_self (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (a : W) :
    frameCoord j a a = (‖a‖ : ℂ) ^ 2 := by
  rw [frameCoord_def, real_inner_self_eq_norm_sq, inner_apply_self_eq_zero_of_skew hj]
  push_cast
  ring

/-- If `j` is multiplication by `i` for a complex structure on `W` and is skew-adjoint, frame
coordinates are complex coordinates: the coordinate of a complex multiple `u • v` in the frame
`(a, j a)` is `u` times that of `v`. -/
theorem frameCoord_complex_smul_right [Module ℂ W] [IsScalarTower ℝ ℂ W]
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (hjI : ∀ v, j v = Complex.I • v)
    (u : ℂ) (a v : W) : frameCoord j a (u • v) = u * frameCoord j a v := by
  -- Split `u • v = re u • v + im u • j v` and use `c_a(j v) = i c_a(v)`.
  have hu : u • v = u.re • v + u.im • j v := by
    rw [hjI, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, ← add_smul]
    congr 1
    simp
  have hjv := frameCoord_apply_right hj
    (fun b ↦ by rw [hjI, hjI, smul_smul, Complex.I_mul_I, neg_one_smul]) a v
  rw [hu, frameCoord_add_right, frameCoord_smul_right, frameCoord_smul_right, hjv]
  conv_rhs => rw [← Complex.re_add_im u]
  ring

/-- **Frame coordinates are a Kähler form.** A Euclidean plane with a skew-adjoint `j` squaring
to `-1` has an orientation whose quarter turn is `j`, and the frame coordinates
`⟪a, v⟫ + i ⟪j a, v⟫` are its Kähler form. -/
theorem exists_orientation_frameCoord_eq_kahler [Fact (Module.finrank ℝ W = 2)]
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (hjj : ∀ a, j (j a) = -a) :
    ∃ o : Orientation ℝ W (Fin 2), ∀ a v, frameCoord j a v = o.kahler a v := by
  have hW : Module.finrank ℝ W = 2 := Fact.out
  -- Orient the plane by the orthonormal basis `(â, j â)` of a unit vector `â`.
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hW]; norm_num)
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : W)
  have hON := orthonormal_self_apply_of_skew_of_sq_neg_id hj hjj
    (norm_smul_inv_norm (𝕜 := ℝ) ha₀)
  let b := (basisOfOrthonormalOfCardEqFinrank hON (by simp [hW])).toOrthonormalBasis
    (by simpa using hON)
  let o := b.toBasis.orientation
  have hb0 : b 0 = ‖a₀‖⁻¹ • a₀ := by simp [b]
  have hb1 : b 1 = j (‖a₀‖⁻¹ • a₀) := by simp [b]
  -- The quarter turn of `o` agrees with `j` on this basis, hence everywhere.
  have hJ : (o.rightAngleRotation : W →ₗ[ℝ] W) = (j : W →ₗ[ℝ] W) := by
    refine b.toBasis.ext fun i ↦ ?_
    fin_cases i
    · simpa [hb0, hb1] using o.rightAngleRotation_basis_zero (b := b) rfl
    · simpa [hb0, hb1, hjj] using o.rightAngleRotation_basis_one (b := b) rfl
  refine ⟨o, fun a v ↦ ?_⟩
  have hJa : o.rightAngleRotation a = j a := congr($hJ a)
  rw [frameCoord_def, o.kahler_apply_apply, ← o.inner_rightAngleRotation_left, hJa,
    Complex.real_smul]

/-- **Change of frame.** In a Euclidean plane with a skew-adjoint `j` squaring to `-1`, the
coordinates `c_a` and `c_b` in the frames `(a, j a)` and `(b, j b)` satisfy
`conj (c_a(b)) c_a(v) = ‖a‖² c_b(v)`. -/
theorem conj_frameCoord_mul_frameCoord (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b))
    (hjj : ∀ a, j (j a) = -a) (hW : Module.finrank ℝ W = 2) (a b v : W) :
    conj (frameCoord j a b) * frameCoord j a v = ‖a‖ ^ 2 * frameCoord j b v := by
  have : Fact (Module.finrank ℝ W = 2) := ⟨hW⟩
  obtain ⟨o, ho⟩ := exists_orientation_frameCoord_eq_kahler hj hjj
  simp only [ho]
  rw [← o.kahler_swap, o.kahler_mul]

/-- In a Euclidean plane with a skew-adjoint `j` squaring to `-1`, the coordinates of `v` in the
frame `(a, j a)` have norm `‖a‖ ‖v‖`. -/
theorem norm_frameCoord (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b))
    (hjj : ∀ a, j (j a) = -a) (hW : Module.finrank ℝ W = 2) (a v : W) :
    ‖frameCoord j a v‖ = ‖a‖ * ‖v‖ := by
  have : Fact (Module.finrank ℝ W = 2) := ⟨hW⟩
  obtain ⟨o, ho⟩ := exists_orientation_frameCoord_eq_kahler hj hjj
  rw [ho, o.norm_kahler]

theorem frameCoord_ne_zero (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b))
    (hjj : ∀ a, j (j a) = -a) (hW : Module.finrank ℝ W = 2) {a v : W} (ha : a ≠ 0)
    (hv : v ≠ 0) : frameCoord j a v ≠ 0 := by
  have : Fact (Module.finrank ℝ W = 2) := ⟨hW⟩
  obtain ⟨o, ho⟩ := exists_orientation_frameCoord_eq_kahler hj hjj
  rw [ho]
  exact o.kahler_ne_zero ha hv

/-- In a Euclidean plane with a skew-adjoint `j` squaring to `-1`, the coordinate of `‖v‖⁻¹ v` in
the frame `(a, j a)` of a unit vector `a` is the direction `c / ‖c‖` of the coordinate `c` of
`v`. -/
theorem frameCoord_inv_norm_smul_of_norm_eq_one (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b))
    (hjj : ∀ a, j (j a) = -a) (hW : Module.finrank ℝ W = 2) {a : W} (ha : ‖a‖ = 1) (v : W) :
    frameCoord j a (‖v‖⁻¹ • v) = frameCoord j a v / ‖frameCoord j a v‖ := by
  rw [frameCoord_smul_right, norm_frameCoord hj hjj hW, ha, one_mul, div_eq_inv_mul,
    Complex.ofReal_inv]

section ComplexModule

variable [Module ℂ W] [IsScalarTower ℝ ℂ W]

/-- When `j` is multiplication by `i`, the coordinate of `c a` in the frame `(a, j a)` is
`c ‖a‖²`. -/
theorem frameCoord_smul_self (hjI : ∀ v, j v = Complex.I • v)
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (c : ℂ) (a : W) :
    frameCoord j a (c • a) = c * (‖a‖ : ℂ) ^ 2 := by
  have hc : c • a = c.re • a + c.im • j a := by rw [hjI, Complex.re_smul_add_im_smul]
  have hja : frameCoord j a (j a) = (‖a‖ : ℂ) ^ 2 * Complex.I := by
    have hjj : ∀ v, j (j v) = -v := fun v ↦ by simp [hjI, smul_smul]
    rw [frameCoord_def, real_inner_comm, inner_apply_self_eq_zero_of_skew hj,
      real_inner_self_eq_norm_sq, norm_apply_of_skew_of_sq_neg_id hj hjj]
    push_cast
    ring
  rw [hc, frameCoord_add_right, frameCoord_smul_right, frameCoord_smul_right, frameCoord_self hj,
    hja]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

/-- **Coordinates in a unitary frame.** On a real inner product plane whose complex structure `j`
is multiplication by `i`, every vector is its coordinate in the frame `(a, j a)` of a unit vector
`a` times `a`. -/
theorem frameCoord_smul_eq_of_norm_eq_one (hjI : ∀ v, j v = Complex.I • v)
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (hW : Module.finrank ℝ W = 2) {a : W}
    (ha : ‖a‖ = 1) (v : W) : frameCoord j a v • a = v := by
  have hjj : ∀ v, j (j v) = -v := fun v ↦ by simp [hjI, smul_smul]
  have hON := orthonormal_self_apply_of_skew_of_sq_neg_id hj hjj ha
  conv_rhs => rw [hON.eq_inner_smul_add_inner_smul hW v]
  rw [frameCoord_def, ← Complex.re_smul_add_im_smul, ← hjI]
  simp

/-- **The unitary frame of a complex line.** On a real inner product plane whose complex structure
`j` is multiplication by `i`, the complex-linear frame `t ↦ t a` of a unit vector `a`, as a
continuous `ℂ`-linear equivalence `ℂ ≃L[ℂ] W`. Its inverse takes the coordinates `frameCoord j a`
in the frame `(a, j a)` (`TauCeti.unitFrameEquiv_symm_apply`). -/
def unitFrameEquiv (hjI : ∀ v, j v = Complex.I • v)
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (hW : Module.finrank ℝ W = 2) {a : W}
    (ha : ‖a‖ = 1) : ℂ ≃L[ℂ] W where
  toFun t := t • a
  map_add' s t := add_smul s t a
  map_smul' s t := smul_assoc s t a
  invFun v := frameCoord j a v
  left_inv t := by simp [frameCoord_smul_self hjI hj, ha]
  right_inv := frameCoord_smul_eq_of_norm_eq_one hjI hj hW ha
  continuous_toFun :=
    ((LinearMap.toSpanSingleton ℂ W a).restrictScalars ℝ).continuous_of_finiteDimensional
  continuous_invFun := by
    simp only [frameCoord_def]
    exact (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).add
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const)

@[simp]
theorem unitFrameEquiv_apply (hjI : ∀ v, j v = Complex.I • v)
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (hW : Module.finrank ℝ W = 2) {a : W}
    (ha : ‖a‖ = 1) (t : ℂ) : unitFrameEquiv hjI hj hW ha t = t • a :=
  (rfl)

@[simp]
theorem unitFrameEquiv_symm_apply (hjI : ∀ v, j v = Complex.I • v)
    (hj : ∀ a b, inner ℝ (j a) b = -inner ℝ a (j b)) (hW : Module.finrank ℝ W = 2) {a : W}
    (ha : ‖a‖ = 1) (v : W) : (unitFrameEquiv hjI hj hW ha).symm v = frameCoord j a v :=
  (rfl)

end ComplexModule

end TauCeti

namespace Complex

open scoped InnerProductSpace in
/-- The complex coordinate of `x` given by `Complex.isometryOfOrthonormal b` is
`⟪x, b₀⟫ + i ⟪x, b₁⟫`. -/
theorem isometryOfOrthonormal_symm_apply_eq_mk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) (x : E) :
    (Complex.isometryOfOrthonormal b).symm x = ⟨⟪x, b 0⟫_ℝ, ⟪x, b 1⟫_ℝ⟩ := by
  rw [Complex.isometryOfOrthonormal_symm_apply]
  apply Complex.ext <;> simp [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]

/-- The complex coordinate of a Euclidean plane given by an orthonormal basis `b`, the inverse of
`Complex.isometryOfOrthonormal b`, carries the orientation of `b` to the standard orientation of
`ℂ`. -/
theorem map_isometryOfOrthonormal_symm_orientation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) :
    Orientation.map (Fin 2) (Complex.isometryOfOrthonormal b).symm.toLinearEquiv
      b.toBasis.orientation = Complex.orientation := by
  rw [← Module.Basis.orientation_map, Complex.orientation]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.isometryOfOrthonormal_symm_apply]

attribute [local instance] Complex.finrank_real_complex_fact

/-- The normalized complex volume form evaluates to one on the basis `(1, I)`. -/
theorem orientation_volumeFormL_one_I :
    Complex.orientation.volumeFormL ![1, I] = 1 := by
  simpa [coe_basisOneI] using
    Complex.orientation.volumeFormL_apply_orthonormal Complex.orthonormalBasisOneI rfl

/-- The continuous volume form of `ℂ` is the area form `dx ∧ dy`: on a pair of vectors `(v, w)` it
is `Im (conj v * w)`. -/
theorem orientation_volumeFormL_apply (v : Fin 2 → ℂ) :
    Complex.orientation.volumeFormL v = (conj (v 0) * v 1).im := by
  rw [Orientation.volumeFormL_apply, ← Complex.areaForm, Orientation.areaForm_to_volumeForm]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Contracting the area form `dx ∧ dy` of `ℂ`, scaled by `c`, with a vector `w` gives the
one-form `(w.re dy - w.im dx) c`. -/
theorem orientation_volumeFormL_smulRight_curryLeft {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (w : ℂ) :
    (Complex.orientation.volumeFormL.smulRight c).curryLeft w =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ F 0
        ((w.re • imCLM - w.im • reCLM).smulRight c) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.smulRight_apply, Complex.orientation_volumeFormL_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.smulRight_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_im, conj_re, conj_im, neg_mul,
    sub_apply, smul_apply, imCLM_apply, smul_eq_mul, reCLM_apply]
  module

end Complex

namespace ContinuousAlternatingMap

open Complex

/-- Every real two-form on `ℂ` is a multiple of the area form `dx ∧ dy`: on a pair of vectors
`(v, w)` it is its value on the basis `(1, I)` times `Im (conj v * w)`. -/
theorem apply_eq_apply_one_I_mul_im (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → ℂ) :
    α v = α ![1, I] * (conj (v 0) * v 1).im := by
  have h := congrArg (· v) (α.toAlternatingMap.eq_smul_basis_det basisOneI)
  simp only [_root_.smul_apply, coe_toAlternatingMap, coe_basisOneI, smul_eq_mul,
    Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  simp only [mul_im, conj_re, conj_im]
  ring

/-- Multiplying both vectors by `c` scales a real two-form on `ℂ` by `|c|²`:
`α(c u, c v) = |c|² α(u, v)`. -/
theorem apply_mul_mul (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (c u v : ℂ) :
    α ![c * u, c * v] = ‖c‖ ^ 2 * α ![u, v] := by
  rw [apply_eq_apply_one_I_mul_im, apply_eq_apply_one_I_mul_im α ![u, v], ← normSq_eq_norm_sq,
    normSq_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_im, mul_re, conj_re, conj_im]
  ring

/-- Every real two-form on `ℂ` is invariant under multiplication by `I`:
`α(I u, I v) = α(u, v)`. -/
@[simp]
theorem apply_I_mul_I_mul (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (u v : ℂ) :
    α ![I * u, I * v] = α ![u, v] := by
  rw [apply_mul_mul, norm_I, one_pow, one_mul]

/-- A real two-form on `ℂ` takes the value `α(1, I) |u|²` on the pair `(u, I u)`. -/
theorem apply_I_mul_eq_apply_one_I_mul_norm_sq (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (u : ℂ) :
    α ![u, I * u] = α ![1, I] * ‖u‖ ^ 2 := by
  rw [mul_comm I, mul_comm (α _), ← apply_mul_mul, mul_one]

end ContinuousAlternatingMap

namespace ContinuousLinearMap

open Matrix
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Congruence multiplies a skew-adjoint operator of a Euclidean plane by the determinant.** For
a skew-adjoint operator `A` of a two-dimensional real inner product space and any operator `T`,
`T A T⋆ = det T • A`. In particular an orthogonal transformation commutes with `A` when it
preserves the orientation and anticommutes with it when it reverses the orientation. -/
theorem mul_mul_star_eq_det_smul (hE : Module.finrank ℝ E = 2) {A : E →L[ℝ] E}
    (hA : A ∈ skewAdjoint (E →L[ℝ] E)) (T : E →L[ℝ] E) : T * A * star T = T.det • A := by
  -- Read both sides as matrices in an orthonormal basis, through the star algebra equivalence
  -- `LinearMap.toMatrixOrthonormal`, where `A` becomes a skew-symmetric `2 × 2` matrix.
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  let φ := LinearMap.toMatrixOrthonormal b
  have hA' : (φ (A : E →ₗ[ℝ] E))ᵀ = -φ (A : E →ₗ[ℝ] E) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      ← map_star φ, ← toLinearMap_star, skewAdjoint.mem_iff.1 hA, toLinearMap_neg, map_neg]
  have hd := Matrix.diag_eq_zero_of_transpose_eq_neg hA' fun x hx ↦ by linarith
  have hT : T.det = (φ T).det := by
    simp [φ, LinearMap.toMatrixOrthonormal_apply, LinearMap.det_toMatrix]
  apply ContinuousLinearMap.coe_injective
  apply EquivLike.injective φ
  simpa only [toLinearMap_mul, toLinearMap_star, toLinearMap_smul, map_mul, map_star, map_smul, hT,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero (φ T) hA' hd

/-- **A trace-free operator of a Euclidean plane**: if `trace A = 0` in dimension two, then
`trace (A⋆ A A) = 0`, as `A² = -(det A) • 1`. In an orthonormal basis `(eᵢ)` this reads
`∑ᵢ ⟪A eᵢ, A (A eᵢ)⟫ = 0`, the pointwise cancellation behind the orthogonality of the convective
term and the Laplacian of a planar divergence-free field. -/
theorem trace_star_mul_mul_eq_zero (hE : Module.finrank ℝ E = 2) {A : E →L[ℝ] E}
    (hA : LinearMap.trace ℝ E A = 0) : LinearMap.trace ℝ E (star A * A * A) = 0 := by
  -- Read the traces as matrix traces in an orthonormal basis, through the star algebra
  -- equivalence `LinearMap.toMatrixOrthonormal`.
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  let φ := LinearMap.toMatrixOrthonormal b
  have htr (T : E →ₗ[ℝ] E) : LinearMap.trace ℝ E T = φ T 0 0 + φ T 1 1 := by
    simp [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_two, φ,
      LinearMap.toMatrixOrthonormal_apply_apply]
  rw [htr] at hA ⊢
  simp only [toLinearMap_star, map_mul, map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply]
  have h₁₁ : φ A 1 1 = -φ A 0 0 := by linarith
  rw [h₁₁]
  ring

/-- For a trace-free operator `A` of a Euclidean plane, `∑ᵢ ⟪A (A eᵢ), A eᵢ⟫ = 0` in every
orthonormal basis `(eᵢ)`: this is `trace (A⋆ A A) = 0`
(`ContinuousLinearMap.trace_star_mul_mul_eq_zero`) written in the basis. -/
theorem sum_inner_apply_apply_eq_zero_of_trace_eq_zero {ι : Type*} [Fintype ι]
    (hE : Module.finrank ℝ E = 2) {A : E →L[ℝ] E} (hA : LinearMap.trace ℝ E A = 0)
    (e : OrthonormalBasis ι ℝ E) : ∑ i, ⟪A (A (e i)), A (e i)⟫_ℝ = 0 := by
  have h := trace_star_mul_mul_eq_zero hE hA
  rw [LinearMap.trace_eq_sum_inner _ e] at h
  simpa [star_eq_adjoint, adjoint_inner_right, real_inner_comm] using h

end ContinuousLinearMap
