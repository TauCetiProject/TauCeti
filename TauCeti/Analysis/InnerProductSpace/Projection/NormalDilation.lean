/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# The normal dilation along a subspace

Let `E` be a real inner product space and `V` a subspace of `E` with an orthogonal projection.
The normal dilation `Submodule.normalDilation V t = P_{Vᗮ} + t P_V` fixes the orthogonal
complement `Vᗮ` and multiplies `V` by `t`. Near a submanifold, after choosing a tube, `V` plays the
role of the normal directions, and composing a field with the normal dilation reads it in the
normal coordinate rescaled by `t`.

On `ℝ × E`, with the Euclidean norm of `WithLp 2 (ℝ × E)`, a subspace `V` of `E` gives two
subspaces: `V.map (WithLp.inrL2 ℝ ℝ E).toLinearMap`, the vectors `(0, v)` with `v ∈ V`, for which
the extra coordinate is a tangent direction, and `V.comap (WithLp.sndₗ 2 ℝ ℝ E)`, the vectors
`(s, v)` with `v ∈ V`, for which it is a normal direction. The normal dilations along them act on
the second factor as the normal dilation along `V`, and on the first factor as the identity and as
the multiplication by `t` respectively (`Submodule.normalDilation_map_inrL2_toLp`,
`Submodule.normalDilation_comap_sndₗ_toLp`). The first of these holds with any inner product space
`E₁` in place of `ℝ`, all of whose directions are then tangent.

## Main definitions

* `Submodule.normalDilation V t`: the linear map `P_{Vᗮ} + t P_V`.
* `Submodule.normalDilationEquiv V ht`: the normal dilation by `t ≠ 0` as an automorphism, with
  inverse the normal dilation by `t⁻¹` (`Submodule.normalDilationEquiv_symm`).

## Main results

* `Submodule.normalDilation_add_of_mem_orthogonal`: the normal dilation sends `p + q`, with
  `p ∈ Vᗮ` and `q ∈ V`, to `p + t q`.
* `Submodule.normalDilation_prodEquivOfIsTopCompl_orthogonal`: read in the splitting
  `Vᗮ × V ≃L E` (`Submodule.prodEquivOfIsTopCompl`), the normal dilation by `t` is
  `(z, w) ↦ (z, t w)`; in this splitting the `Vᗮ`-component of a vector is its orthogonal projection
  (`Submodule.coe_prodEquivOfIsTopCompl_orthogonal_symm_fst`).
* `Submodule.normalDilation_mul`: normal dilations compose by multiplying their factors.
* `Submodule.normalDilation_add_apply_starProjection`: fibrewise linear maps commute with the
  normal dilations.
* `Submodule.det_normalDilation`: `det (normalDilation V t) = t ^ dim V`.
* `Submodule.det_normalDilationEquiv`: the same as an automorphism.
* `Submodule.abs_inv_det_normalDilationEquiv_inv`: the volume factor of the normal dilation by
  `h⁻¹` is `h ^ dim V`.
* `Submodule.norm_normalDilation_apply_le`, `Submodule.norm_normalDilation_le`: the normal
  dilation by `t` stretches norms by at most `max 1 |t|`.
* `Submodule.mul_norm_normalDilationEquiv_inv_le_one`,
  `Submodule.norm_normalDilationEquiv_inv_symm_le_one`: for `0 < h ≤ 1`, the automorphism
  `normalDilationEquiv V h⁻¹` stretches norms by at most `h⁻¹`, and its inverse does not increase
  norms.
* `Submodule.normalDilation_orthogonal_span_singleton_apply`,
  `Submodule.norm_normalDilation_orthogonal_span_singleton_apply_sq`,
  `Submodule.det_normalDilation_orthogonal_span_singleton`: across a unit vector `e`, the normal
  dilation along `(ℝ ∙ e)ᗮ` is `x ↦ ⟪e, x⟫ e + t (x - ⟪e, x⟫ e)`, with determinant `t ^ (n - 1)`.
  It fixes `e` (`Submodule.normalDilation_orthogonal_span_singleton_apply_self`), so translating
  along `e` after it only shifts the component along `e`
  (`Submodule.norm_normalDilation_orthogonal_span_singleton_apply_add_smul_sq`). A point whose
  image lies in the ball `B(-b e, c)` has `|⟪e, x⟫ + b| < c` and `|t| ‖x - ⟪e, x⟫ e‖ < c`
  (`Submodule.abs_inner_add_lt_of_normalDilation_orthogonal_span_singleton_apply_mem_ball`).
* `Submodule.normalDilation_comap_prod`: along a product subspace `p × q` of
  `WithLp 2 (E₁ × E₂)`, the normal dilation dilates each component along its factor.
* `Submodule.normalDilation_map_inrL2_toLp`, `Submodule.normalDilation_comap_sndₗ_toLp`: the
  normal dilations of `E₁ × E` along `V` with the first factor tangent, and of `ℝ × E` with the
  first coordinate normal.
-/

public section

noncomputable section

open Module

namespace Submodule

/-- In the splitting `Kᗮ × K ≃L E`, `(z, w) ↦ z + w`, of `Submodule.prodEquivOfIsTopCompl`, the
`Kᗮ`-component of a vector is its orthogonal projection onto `Kᗮ`. -/
theorem coe_prodEquivOfIsTopCompl_orthogonal_symm_fst {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (x : E) :
    (((prodEquivOfIsTopCompl Kᗮ K K.isTopCompl_orthogonal.symm).symm x).1 : E) =
      Kᗮ.starProjection x :=
  (eq_starProjection_of_mem_orthogonal' (Subtype.property _)
    (K.le_orthogonal_orthogonal (Subtype.property _))
    ((prodEquivOfIsTopCompl Kᗮ K K.isTopCompl_orthogonal.symm).apply_symm_apply x).symm).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E)
  [V.HasOrthogonalProjection]

/-- The **normal dilation** by `t` along the subspace `V`: the linear map `P_{Vᗮ} + t P_V`, which
fixes the orthogonal complement `Vᗮ` and multiplies `V` by `t`. Composing a field with it reads
the field in the normal coordinate rescaled by `t`. -/
def normalDilation (t : ℝ) : E →L[ℝ] E :=
  Vᗮ.starProjection + t • V.starProjection

@[simp]
theorem normalDilation_apply (t : ℝ) (x : E) :
    V.normalDilation t x = Vᗮ.starProjection x + t • V.starProjection x :=
  (rfl)

/-- The normal dilation fixes the horizontal part of every vector. -/
theorem normalDilation_starProjection_orthogonal (t : ℝ) (x : E) :
    V.normalDilation t (Vᗮ.starProjection x) = Vᗮ.starProjection x := by
  rw [normalDilation_apply, starProjection_eq_self_iff.2 (Vᗮ.starProjection_apply_mem x),
    (V.starProjection_apply_eq_zero_iff).2 (Vᗮ.starProjection_apply_mem x), smul_zero, add_zero]

/-- The normal dilation by `t` multiplies the normal part of every vector by `t`. -/
theorem normalDilation_starProjection (t : ℝ) (x : E) :
    V.normalDilation t (V.starProjection x) = t • V.starProjection x := by
  rw [normalDilation_apply, starProjection_eq_self_iff.2 (V.starProjection_apply_mem x),
    (Vᗮ.starProjection_apply_eq_zero_iff).2
      (le_orthogonal_orthogonal V (V.starProjection_apply_mem x)), zero_add]

/-- The normal dilation by `t` sends `p + q`, with `p ∈ Vᗮ` and `q ∈ V`, to `p + t q`. -/
theorem normalDilation_add_of_mem_orthogonal {p q : E} (hp : p ∈ Vᗮ) (hq : q ∈ V) (t : ℝ) :
    V.normalDilation t (p + q) = p + t • q := by
  rw [map_add, ← (Vᗮ.starProjection_eq_self_iff).2 hp, ← (V.starProjection_eq_self_iff).2 hq,
    normalDilation_starProjection_orthogonal, normalDilation_starProjection]

/-- Read in the splitting `Vᗮ × V ≃L E`, `(z, w) ↦ z + w`, of `Submodule.prodEquivOfIsTopCompl`,
the normal dilation by `t` is `(z, w) ↦ (z, t w)`. -/
theorem normalDilation_prodEquivOfIsTopCompl_orthogonal (t : ℝ) (p : Vᗮ × V) :
    V.normalDilation t (prodEquivOfIsTopCompl Vᗮ V V.isTopCompl_orthogonal.symm p) =
      prodEquivOfIsTopCompl Vᗮ V V.isTopCompl_orthogonal.symm (p.1, t • p.2) := by
  rw [prodEquivOfIsTopCompl_apply, prodEquivOfIsTopCompl_apply, coe_smul]
  exact V.normalDilation_add_of_mem_orthogonal p.1.property p.2.property t

/-- The normal dilation does not change the horizontal part of a vector. -/
theorem starProjection_orthogonal_normalDilation (t : ℝ) (x : E) :
    Vᗮ.starProjection (V.normalDilation t x) = Vᗮ.starProjection x := by
  rw [normalDilation_apply, map_add, map_smul,
    starProjection_eq_self_iff.2 (Vᗮ.starProjection_apply_mem x),
    V.starProjection_orthogonal_apply_eq_zero (V.starProjection_apply_mem x), smul_zero,
    add_zero]

/-- The normal dilation by `t` multiplies the normal part of a vector by `t`. -/
theorem starProjection_normalDilation (t : ℝ) (x : E) :
    V.starProjection (V.normalDilation t x) = t • V.starProjection x := by
  rw [normalDilation_apply, map_add, map_smul,
    (V.starProjection_apply_eq_zero_iff).2 (Vᗮ.starProjection_apply_mem x),
    starProjection_eq_self_iff.2 (V.starProjection_apply_mem x), zero_add]

/-- **Fibrewise linear maps commute with the normal dilations.** Let `φ` take values in `Vᗮ` and
let each `A p` be a linear map preserving `V`. The map
`x ↦ φ (P_{Vᗮ} x) + A (P_{Vᗮ} x) (P_V x)`, which moves the horizontal part by `φ` and acts on the
normal part by the linear map `A` attached to the horizontal part, commutes with the normal
dilation by every `t`. In a tube these are the changes of tube chart that reparametrize the base
and change the linear frame of the normal fibres. -/
theorem normalDilation_add_apply_starProjection {φ : E → E} {A : E → E →L[ℝ] E}
    (hφ : ∀ p, φ p ∈ Vᗮ) (hA : ∀ p, ∀ q ∈ V, A p q ∈ V) (t : ℝ) (x : E) :
    V.normalDilation t (φ (Vᗮ.starProjection x) + A (Vᗮ.starProjection x) (V.starProjection x)) =
      φ (Vᗮ.starProjection (V.normalDilation t x)) +
        A (Vᗮ.starProjection (V.normalDilation t x)) (V.starProjection (V.normalDilation t x)) := by
  rw [normalDilation_add_of_mem_orthogonal V (hφ _) (hA _ _ (V.starProjection_apply_mem x)),
    starProjection_orthogonal_normalDilation, starProjection_normalDilation, map_smul]

@[simp]
theorem normalDilation_one : V.normalDilation 1 = ContinuousLinearMap.id ℝ E := by
  ext x
  rw [ContinuousLinearMap.id_apply, normalDilation_apply, one_smul, add_comm,
    starProjection_add_starProjection_orthogonal]

/-- Normal dilations compose by multiplying their factors. -/
theorem normalDilation_mul (s t : ℝ) :
    V.normalDilation (s * t) = (V.normalDilation s).comp (V.normalDilation t) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, normalDilation_apply V t, map_add, map_smul,
    normalDilation_starProjection_orthogonal, normalDilation_starProjection, smul_smul,
    normalDilation_apply, mul_comm]

/-- The normal dilation by `t ≠ 0` undoes the normal dilation by `t⁻¹`. -/
theorem normalDilation_normalDilation_inv {t : ℝ} (ht : t ≠ 0) (x : E) :
    V.normalDilation t (V.normalDilation t⁻¹ x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← normalDilation_mul, mul_inv_cancel₀ ht,
    normalDilation_one, ContinuousLinearMap.id_apply]

/-- The normal dilation by `t⁻¹` undoes the normal dilation by `t ≠ 0`. -/
theorem normalDilation_inv_normalDilation {t : ℝ} (ht : t ≠ 0) (x : E) :
    V.normalDilation t⁻¹ (V.normalDilation t x) = x := by
  simpa only [inv_inv] using V.normalDilation_normalDilation_inv (inv_ne_zero ht) x

/-- For `t ≠ 0` the normal dilation by `t` is a linear automorphism, with inverse the normal
dilation by `t⁻¹`. -/
def normalDilationEquiv {t : ℝ} (ht : t ≠ 0) : E ≃L[ℝ] E :=
  .ofContinuousLinearMap (V.normalDilation t) (V.normalDilation t⁻¹)
    (by rw [← normalDilation_mul, mul_inv_cancel₀ ht, normalDilation_one])
    (by rw [← normalDilation_mul, inv_mul_cancel₀ ht, normalDilation_one])

@[simp]
theorem coe_normalDilationEquiv {t : ℝ} (ht : t ≠ 0) :
    (V.normalDilationEquiv ht : E →L[ℝ] E) = V.normalDilation t :=
  (rfl)

@[simp]
theorem coeFn_normalDilationEquiv {t : ℝ} (ht : t ≠ 0) :
    ⇑(V.normalDilationEquiv ht) = V.normalDilation t :=
  (rfl)

theorem normalDilationEquiv_apply {t : ℝ} (ht : t ≠ 0) (x : E) :
    V.normalDilationEquiv ht x = V.normalDilation t x :=
  (rfl)

/-- For `t ≠ 0` the normal dilation by `t` is surjective. -/
theorem normalDilation_surjective {t : ℝ} (ht : t ≠ 0) :
    Function.Surjective (V.normalDilation t) :=
  (V.normalDilationEquiv ht).surjective

/-- For `t ≠ 0` the normal dilation by `t` maps the whole space onto itself. -/
theorem normalDilation_image_univ {t : ℝ} (ht : t ≠ 0) :
    V.normalDilation t '' Set.univ = Set.univ :=
  Set.image_univ_of_surjective (V.normalDilation_surjective ht)

/-- For `t ≠ 0`, composing with the normal dilation by `t` preserves compact support. -/
theorem _root_.HasCompactSupport.comp_normalDilation {F : Type*} [Zero F] {u : E → F}
    (hu : HasCompactSupport u) {t : ℝ} (ht : t ≠ 0) :
    HasCompactSupport (u ∘ V.normalDilation t) := by
  have := hu.comp_homeomorph (V.normalDilationEquiv ht).toHomeomorph
  rwa [ContinuousLinearEquiv.coe_toHomeomorph, coeFn_normalDilationEquiv] at this

/-- The inverse of the normal dilation by `t ≠ 0` is the normal dilation by `t⁻¹`. -/
@[simp]
theorem normalDilationEquiv_symm {t : ℝ} (ht : t ≠ 0) :
    (V.normalDilationEquiv ht).symm = V.normalDilationEquiv (inv_ne_zero ht) := by
  ext x
  rw [ContinuousLinearEquiv.symm_apply_eq, normalDilationEquiv_apply, normalDilationEquiv_apply,
    normalDilation_normalDilation_inv V ht]

/-- **The determinant of the normal dilation** by `t` is `t ^ dim V`. -/
theorem det_normalDilation [FiniteDimensional ℝ E] (t : ℝ) :
    LinearMap.det (V.normalDilation t : E →ₗ[ℝ] E) = t ^ finrank ℝ V := by
  -- Read through the splitting `E ≃ V × Vᗮ`, the dilation is `t • id ⊕ id`.
  set e := prodEquivOfIsCompl V Vᗮ V.isCompl_orthogonal
  have hconj : (V.normalDilation t : E →ₗ[ℝ] E) =
      (e : V × Vᗮ →ₗ[ℝ] E) ∘ₗ (LinearMap.prodMap (t • LinearMap.id) LinearMap.id) ∘ₗ
        (e.symm : E →ₗ[ℝ] V × Vᗮ) := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨v, w⟩ := y
    have hw : V.starProjection (w : E) = 0 := (V.starProjection_apply_eq_zero_iff).2 w.property
    simp [e, hw, starProjection_eq_self_iff.2 v.property, add_comm]
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, mul_one, mul_one]

/-- The determinant of the normal dilation by `t ≠ 0`, as an automorphism, is `t ^ dim V`. -/
theorem det_normalDilationEquiv [FiniteDimensional ℝ E] {t : ℝ} (ht : t ≠ 0) :
    LinearMap.det ((V.normalDilationEquiv ht : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = t ^ finrank ℝ V := by
  rw [← V.det_normalDilation t]
  exact congrArg LinearMap.det (LinearMap.ext fun x ↦ by simp)

/-- The volume factor of the normal dilation by `h⁻¹`, `h > 0`, is `h ^ dim V`:
`|det (normalDilation V h⁻¹)|⁻¹ = h ^ dim V`. -/
theorem abs_inv_det_normalDilationEquiv_inv [FiniteDimensional ℝ E] {h : ℝ} (hh : 0 < h) :
    |(LinearMap.det ((V.normalDilationEquiv (inv_ne_zero hh.ne') : E ≃L[ℝ] E) :
      E →ₗ[ℝ] E))⁻¹| = h ^ finrank ℝ V := by
  rw [V.det_normalDilationEquiv, inv_pow, inv_inv, abs_of_pos (pow_pos hh _)]

/-- **The norm of a normally dilated vector**, by Pythagoras:
`‖normalDilation V t x‖² = ‖P_{Vᗮ} x‖² + t² ‖P_V x‖²`. -/
theorem norm_normalDilation_apply_sq (t : ℝ) (x : E) :
    ‖V.normalDilation t x‖ ^ 2 = ‖Vᗮ.starProjection x‖ ^ 2 + t ^ 2 * ‖V.starProjection x‖ ^ 2 := by
  have h0 : inner ℝ (Vᗮ.starProjection x) (t • V.starProjection x) = 0 := by
    rw [real_inner_smul_right, inner_left_of_mem_orthogonal (V.starProjection_apply_mem x)
      (Vᗮ.starProjection_apply_mem x), mul_zero]
  rw [normalDilation_apply, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0,
    norm_smul, Real.norm_eq_abs, ← sq_abs t]
  ring

/-- **The normal dilation by `t` stretches norms by at most `max 1 |t|`**:
`‖normalDilation V t x‖ ≤ max 1 |t| ‖x‖`. In particular it does not increase norms for
`|t| ≤ 1`. -/
theorem norm_normalDilation_apply_le (t : ℝ) (x : E) :
    ‖V.normalDilation t x‖ ≤ max 1 |t| * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_normalDilation_apply_sq, mul_pow, V.norm_sq_eq_add_norm_sq_starProjection x]
  have h1 : 1 ≤ max 1 |t| ^ 2 := one_le_pow₀ (le_max_left _ _)
  have h2 : t ^ 2 ≤ max 1 |t| ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) (le_max_right _ _) 2
  nlinarith [sq_nonneg ‖V.starProjection x‖, sq_nonneg ‖Vᗮ.starProjection x‖]

/-- The operator norm of the normal dilation by `t` is at most `max 1 |t|`. -/
theorem norm_normalDilation_le (t : ℝ) : ‖V.normalDilation t‖ ≤ max 1 |t| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (V.norm_normalDilation_apply_le t)

/-- For `|t| ≤ 1` the normal dilation by `t` does not increase norms. -/
theorem norm_normalDilation_le_one {t : ℝ} (ht : |t| ≤ 1) : ‖V.normalDilation t‖ ≤ 1 :=
  (V.norm_normalDilation_le t).trans_eq (max_eq_left ht)

/-- For `0 < h ≤ 1` the normal dilation by `h⁻¹` stretches norms by at most `h⁻¹`:
`h ‖normalDilation V h⁻¹‖ ≤ 1`. -/
theorem mul_norm_normalDilation_inv_le_one {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    h * ‖V.normalDilation h⁻¹‖ ≤ 1 := by
  have hmax : max 1 |h⁻¹| = h⁻¹ := by
    rw [abs_of_pos (inv_pos.2 hh)]
    exact max_eq_right ((one_le_inv₀ hh).2 hh₁)
  calc h * ‖V.normalDilation h⁻¹‖ ≤ h * h⁻¹ :=
        mul_le_mul_of_nonneg_left ((V.norm_normalDilation_le h⁻¹).trans_eq hmax) hh.le
    _ = 1 := mul_inv_cancel₀ hh.ne'

/-- For `0 < h ≤ 1` the normal dilation by `h⁻¹`, as an automorphism, stretches norms by at most
`h⁻¹`: `h ‖normalDilationEquiv V h⁻¹‖ ≤ 1`. -/
theorem mul_norm_normalDilationEquiv_inv_le_one {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    h * ‖(V.normalDilationEquiv (inv_ne_zero hh.ne') : E →L[ℝ] E)‖ ≤ 1 := by
  rw [coe_normalDilationEquiv]
  exact V.mul_norm_normalDilation_inv_le_one hh hh₁

/-- For `0 < h ≤ 1` the inverse of the normal dilation by `h⁻¹`, the normal dilation by `h`, does
not increase norms. -/
theorem norm_normalDilationEquiv_inv_symm_le_one {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    ‖((V.normalDilationEquiv (inv_ne_zero hh.ne')).symm : E →L[ℝ] E)‖ ≤ 1 := by
  rw [normalDilationEquiv_symm, coe_normalDilationEquiv, inv_inv]
  exact V.norm_normalDilation_le_one (by rwa [abs_of_pos hh])

/-! ### The normal dilation across a unit vector -/

section Singleton

open scoped RealInnerProductSpace

variable {e : E}

/-- **The normal dilation across a unit vector** `e`, along `(ℝ ∙ e)ᗮ`, fixes the component along
`e` and multiplies the orthogonal component by `t`: `x ↦ ⟪e, x⟫ e + t (x - ⟪e, x⟫ e)`. -/
theorem normalDilation_orthogonal_span_singleton_apply (he : ‖e‖ = 1) (t : ℝ) (x : E) :
    (ℝ ∙ e)ᗮ.normalDilation t x = ⟪e, x⟫ • e + t • (x - ⟪e, x⟫ • e) := by
  rw [normalDilation_apply, starProjection_orthogonal_val (K := (ℝ ∙ e)ᗮ),
    starProjection_orthogonal_val (K := ℝ ∙ e), starProjection_unit_singleton ℝ he, sub_sub_cancel]

/-- The norm of a vector dilated across a unit vector `e`, by Pythagoras:
`‖normalDilation (ℝ ∙ e)ᗮ t x‖² = ⟪e, x⟫² + t² ‖x - ⟪e, x⟫ e‖²`. -/
theorem norm_normalDilation_orthogonal_span_singleton_apply_sq (he : ‖e‖ = 1) (t : ℝ) (x : E) :
    ‖(ℝ ∙ e)ᗮ.normalDilation t x‖ ^ 2 = ⟪e, x⟫ ^ 2 + t ^ 2 * ‖x - ⟪e, x⟫ • e‖ ^ 2 := by
  -- Pythagoras along `e`: the dilated vector has component `⟪e, x⟫` along `e`.
  have hinner : ⟪(ℝ ∙ e)ᗮ.normalDilation t x, e⟫ = ⟪e, x⟫ := by
    rw [normalDilation_orthogonal_span_singleton_apply he, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
      real_inner_comm]
    ring
  rw [← TauCeti.inner_sq_add_norm_sub_sq_eq_norm_sq _ he, hinner,
    normalDilation_orthogonal_span_singleton_apply he, add_sub_cancel_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

/-- The normal dilation across a vector `e` fixes `e`. -/
theorem normalDilation_orthogonal_span_singleton_apply_self (t : ℝ) :
    (ℝ ∙ e)ᗮ.normalDilation t e = e := by
  have h := (ℝ ∙ e)ᗮ.normalDilation_add_of_mem_orthogonal
    (le_orthogonal_orthogonal _ (mem_span_singleton_self e)) (zero_mem _) t
  rwa [add_zero, smul_zero, add_zero] at h

/-- The norm of a vector dilated across a unit vector `e` and then translated along `e`, by
Pythagoras: `‖normalDilation (ℝ ∙ e)ᗮ t x + b e‖² = (⟪e, x⟫ + b)² + t² ‖x - ⟪e, x⟫ e‖²`. -/
theorem norm_normalDilation_orthogonal_span_singleton_apply_add_smul_sq (he : ‖e‖ = 1)
    (t b : ℝ) (x : E) :
    ‖(ℝ ∙ e)ᗮ.normalDilation t x + b • e‖ ^ 2 =
      (⟪e, x⟫ + b) ^ 2 + t ^ 2 * ‖x - ⟪e, x⟫ • e‖ ^ 2 := by
  -- The dilation fixes `e`, so `A x + b e = A (x + b e)`.
  have hadd : (ℝ ∙ e)ᗮ.normalDilation t x + b • e = (ℝ ∙ e)ᗮ.normalDilation t (x + b • e) := by
    rw [map_add, map_smul, normalDilation_orthogonal_span_singleton_apply_self]
  -- Translating along `e` leaves the component orthogonal to `e` unchanged.
  have hsub : x + b • e - (⟪e, x⟫ + b) • e = x - ⟪e, x⟫ • e := by module
  rw [hadd, norm_normalDilation_orthogonal_span_singleton_apply_sq he, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one, hsub]

/-- A point `x` whose image under the normal dilation by `t` across a unit vector `e` lies in the
ball `B(-b e, c)` has `|⟪e, x⟫ + b| < c` and `|t| ‖x - ⟪e, x⟫ e‖ < c`. -/
theorem abs_inner_add_lt_of_normalDilation_orthogonal_span_singleton_apply_mem_ball
    (he : ‖e‖ = 1) {t b c : ℝ} {x : E}
    (hx : (ℝ ∙ e)ᗮ.normalDilation t x ∈ Metric.ball (-(b • e)) c) :
    |⟪e, x⟫ + b| < c ∧ |t| * ‖x - ⟪e, x⟫ • e‖ < c := by
  have hX : ‖(ℝ ∙ e)ᗮ.normalDilation t x + b • e‖ < c := by
    rw [← sub_neg_eq_add]
    exact mem_ball_iff_norm.1 hx
  have hc : 0 < c := (norm_nonneg _).trans_lt hX
  -- Squaring, `(⟪e, x⟫ + b)² + t² ‖x - ⟪e, x⟫ e‖² < c²`.
  have h := pow_lt_pow_left₀ hX (norm_nonneg _) two_ne_zero
  rw [norm_normalDilation_orthogonal_span_singleton_apply_add_smul_sq he] at h
  refine ⟨abs_lt_of_sq_lt_sq (by nlinarith) hc.le, lt_of_pow_lt_pow_left₀ 2 hc.le ?_⟩
  rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (⟪e, x⟫ + b)]

/-- The normal dilation by `t` across a nonzero vector `e` of an `n`-dimensional space has
determinant `t ^ (n - 1)`. -/
theorem det_normalDilation_orthogonal_span_singleton [FiniteDimensional ℝ E] (he : e ≠ 0)
    (t : ℝ) :
    LinearMap.det ((ℝ ∙ e)ᗮ.normalDilation t : E →ₗ[ℝ] E) = t ^ (finrank ℝ E - 1) := by
  rw [det_normalDilation, finrank_orthogonal_span_singleton_eq_finrank_sub_one he]

end Singleton

section Prod

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
  [InnerProductSpace ℝ E₂] (p : Submodule ℝ E₁) (q : Submodule ℝ E₂) [p.HasOrthogonalProjection]
  [q.HasOrthogonalProjection]

/-- **The normal dilation along a product subspace** dilates each component along its factor:
along `p × q ⊆ WithLp 2 (E₁ × E₂)`, the normal dilation by `t` is
`(x, y) ↦ (normalDilation p t x, normalDilation q t y)`. -/
theorem normalDilation_comap_prod (t : ℝ) (x : WithLp 2 (E₁ × E₂)) :
    ((p.prod q).comap (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).toLinearMap).normalDilation t x =
      WithLp.toLp 2 (p.normalDilation t x.fst, q.normalDilation t x.snd) := by
  simp only [normalDilation_apply, starProjection_orthogonal_val,
    WithLp.starProjection_comap_prod]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

end Prod

/-! ### Normal dilations of `E₁ × E` and `ℝ × E` -/

/-- **Tangent coordinates.** Along the subspace of vectors `(0, v)`, `v ∈ V`, of `E₁ × E`, the
normal dilation by `t` fixes the first coordinate and acts on the second as the normal dilation
along `V`: `(s, y) ↦ (s, normalDilation V t y)`. -/
theorem normalDilation_map_inrL2_toLp {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [(V.map (WithLp.inrL2 ℝ E₁ E).toLinearMap).HasOrthogonalProjection] (t : ℝ) (s : E₁)
    (y : E) :
    (V.map (WithLp.inrL2 ℝ E₁ E).toLinearMap).normalDilation t (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2 (s, V.normalDilation t y) := by
  have hdec : WithLp.toLp 2 (s, y) =
      WithLp.toLp 2 (s, Vᗮ.starProjection y) + WithLp.toLp 2 (0, V.starProjection y) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [add_comm]
  have hp :
      WithLp.toLp 2 (s, Vᗮ.starProjection y) ∈ (V.map (WithLp.inrL2 ℝ E₁ E).toLinearMap)ᗮ := by
    rw [mem_orthogonal]
    rintro _ ⟨q, hq, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, WithLp.inrL2_apply, WithLp.prod_inner_apply,
      inner_zero_left, zero_add]
    exact inner_right_of_mem_orthogonal hq (Vᗮ.starProjection_apply_mem y)
  have hq : WithLp.toLp 2 (0, V.starProjection y) ∈ V.map (WithLp.inrL2 ℝ E₁ E).toLinearMap :=
    ⟨_, V.starProjection_apply_mem y, (WithLp.inrL2_apply ℝ E₁ E _)⟩
  rw [hdec, normalDilation_add_of_mem_orthogonal _ hp hq]
  apply WithLp.ofLp_injective 2
  ext <;> simp [normalDilation_apply]

/-- **A normal coordinate.** Along the subspace of vectors `(s, v)`, `v ∈ V`, of `ℝ × E`, the
normal dilation by `t` multiplies the first coordinate by `t` and acts on the second as the
normal dilation along `V`: `(s, y) ↦ (t s, normalDilation V t y)`. -/
theorem normalDilation_comap_sndₗ_toLp [(V.comap (WithLp.sndₗ 2 ℝ ℝ E)).HasOrthogonalProjection]
    (t s : ℝ) (y : E) :
    (V.comap (WithLp.sndₗ 2 ℝ ℝ E)).normalDilation t (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2 (t * s, V.normalDilation t y) := by
  have hdec : WithLp.toLp 2 (s, y) =
      WithLp.toLp 2 (0, Vᗮ.starProjection y) + WithLp.toLp 2 (s, V.starProjection y) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [add_comm]
  have hp : WithLp.toLp 2 (0, Vᗮ.starProjection y) ∈ (V.comap (WithLp.sndₗ 2 ℝ ℝ E))ᗮ := by
    rw [mem_orthogonal]
    intro w hw
    rw [mem_comap, WithLp.sndₗ_apply] at hw
    simp only [WithLp.prod_inner_apply, inner_zero_right, zero_add]
    exact inner_right_of_mem_orthogonal hw (Vᗮ.starProjection_apply_mem y)
  have hq : WithLp.toLp 2 (s, V.starProjection y) ∈ V.comap (WithLp.sndₗ 2 ℝ ℝ E) :=
    mem_comap.2 (by simp [V.starProjection_apply_mem y])
  rw [hdec, normalDilation_add_of_mem_orthogonal _ hp hq]
  apply WithLp.ofLp_injective 2
  ext <;> simp [normalDilation_apply]

end Submodule
