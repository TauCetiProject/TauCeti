/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# The derivative of an inner product of vector-valued functions on a manifold

For two functions `g, g' : M → F` from a real manifold to an `RCLike` inner product space, both
differentiable at `x`, the derivative of `y ↦ ⟪g y, g' y⟫` obeys the product rule
`d⟪g, g'⟫ = ⟪dg, g'⟫ + ⟪g, dg'⟫`. This is the manifold counterpart of Mathlib's
`fderiv_inner_apply`, stated for `mvfderiv`.

On an open subset of a real inner product space, the derivative of the squared distance
`y ↦ ‖y - a‖ ^ 2` vanishes exactly at the centre `a`.
The squared-norm chain rule gives the differential for any differentiable vector-valued map;
at a zero of the map, this differential vanishes.

On a real inner product space itself, the distance `‖· - c‖` to a point is smooth away from `c`,
with differential `⟪y - c, ·⟫ / ‖y - c‖`; it and the squared distance have vanishing differential
exactly at `c`.

## Main results

* `TauCeti.mvfderiv_inner_apply`: the product rule for the inner product.
* `TauCeti.mvfderiv_inner_const_apply`: the derivative of `⟪g, e⟫` for a constant vector `e`.
* `TauCeti.mvfderiv_norm_sq_comp`: the chain rule for the squared norm.
* `TauCeti.mvfderiv_norm_sq_comp_eq_zero_of_eq_zero`: the squared norm of a differentiable
  vector-valued map has vanishing differential at a zero.
* `TauCeti.mvfderiv_norm_sq_sub_subtypeVal_eq_zero_iff`: along the inclusion of an open subset,
  the only critical point of squared distance is the centre.
* `TauCeti.mvfderiv_norm_sq_model_space_apply`, `TauCeti.mvfderiv_norm_sq_model_space_smul_self`:
  the differential of the squared norm, and its value `2 c ‖y‖²` on the dilation field `c • y`.
* `TauCeti.mvfderiv_norm_sub_sq_model_space_apply`, `TauCeti.mvfderiv_norm_sub_model_space_apply`:
  the differentials of the squared distance and of the distance to a point.
* `TauCeti.contMDiffAt_norm_sub_model_space`: the distance to a point is smooth away from it.
-/

public section

open ContinuousLinearMap Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]

namespace TauCeti

/-- The **product rule** for the inner product of two vector-valued functions on a manifold. -/
theorem mvfderiv_inner_apply {g g' : M → F} {x : M} (hg : MDiffAt g x) (hg' : MDiffAt g' x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner 𝕜 (g y) (g' y)) x v =
      inner 𝕜 (mvfderiv I g x v) (g' x) + inner 𝕜 (g x) (mvfderiv I g' x v) := by
  have hpair : HasMFDerivAt I 𝓘(ℝ, F × F) (fun y ↦ (g y, g' y)) x
      ((mvfderiv I g x).prod (mvfderiv I g' x)) :=
    hg.hasMFDerivAt.prodMk hg'.hasMFDerivAt
  have hinner : HasFDerivAt (fun p : F × F ↦ inner 𝕜 p.1 p.2)
      (fderivInnerCLM 𝕜 (g x, g' x)) (g x, g' x) :=
    isBoundedBilinearMap_inner.hasFDerivAt (g x, g' x)
  have hpair' : mvfderiv I (fun y ↦ (g y, g' y)) x =
      (mvfderiv I g x).prod (mvfderiv I g' x) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (fun y ↦ (g y, g' y)) x w,
      NormedSpace.fromTangentSpace_apply, hpair.mfderiv]
    exact ContinuousLinearMap.prod_apply _ _ _
  rw [← Function.comp_def (fun p : F × F ↦ inner 𝕜 p.1 p.2) fun y ↦ (g y, g' y),
    TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun y ↦ (g y, g' y)) (φ := fun p : F × F ↦ inner 𝕜 p.1 p.2)
    hinner.differentiableAt hpair.mdifferentiableAt, hinner.fderiv,
    hpair']
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, add_comm]

/-- The derivative of the inner product of a vector-valued function with a constant vector `e`:
`d⟪g, e⟫ = ⟪dg, e⟫`. -/
theorem mvfderiv_inner_const_apply {g : M → F} {x : M} (hg : MDiffAt g x) (e : F)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner 𝕜 (g y) e) x v = inner 𝕜 (mvfderiv I g x v) e := by
  rw [mvfderiv_inner_apply hg mdifferentiableAt_const v, mvfderiv_const]
  simp

section Real

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {p : M}

/-- The differential of the squared norm of a differentiable vector-valued map is twice the
inner product with the value of the map, composed with its differential. -/
theorem mvfderiv_norm_sq_comp {f : M → G} (hf : MDiffAt f p) :
    mvfderiv I (fun q ↦ ‖f q‖ ^ 2) p =
      2 • (innerSL ℝ (f p)).comp (mvfderiv I f p) := by
  ext v
  simpa only [Function.comp_def, fderiv_norm_sq_apply, smul_apply,
    ContinuousLinearMap.comp_apply] using
    mvfderiv_comp_apply_of_differentiableAt (φ := fun z : G ↦ ‖z‖ ^ 2)
      ((contDiff_norm_sq ℝ (n := 2)).differentiable (by norm_num)).differentiableAt hf v

/-- A differentiable map with locally constant norm has differential orthogonal to its value. -/
theorem inner_mvfderiv_eq_zero_of_eventually_norm_eq
    {f : M → G} {c : ℝ} (hf : MDiffAt f p)
    (h_norm : ∀ᶠ y in 𝓝 p, ‖f y‖ = c) (v : TangentSpace I p) :
    inner ℝ (f p) (mvfderiv I f p v) = 0 := by
  have h_const : (fun y ↦ ‖f y‖ ^ 2) =ᶠ[𝓝 p] (fun _ ↦ c ^ 2) := by
    filter_upwards [h_norm] with y hy
    rw [hy]
  have hd := h_const.mvfderiv_eq (I := I)
  rw [mvfderiv_const, mvfderiv_norm_sq_comp hf] at hd
  have hv := congrArg (fun L : TangentSpace I p →L[ℝ] ℝ ↦ L v) hd
  simp only [smul_apply, comp_apply, innerSL_apply_apply, zero_apply] at hv
  exact (smul_eq_zero.mp hv).resolve_left (by norm_num)

/-- At a zero of a differentiable vector-valued map, its squared norm has vanishing
differential. -/
theorem mvfderiv_norm_sq_comp_eq_zero_of_eq_zero {f : M → G} (hf : MDiffAt f p)
    (hzero : f p = 0) : mvfderiv I (fun q ↦ ‖f q‖ ^ 2) p = 0 := by
  simp [mvfderiv_norm_sq_comp hf, hzero]

/-- Along the inclusion of an open subset of a real inner product space, the squared distance
from `a` has a critical point exactly at `a`. -/
@[simp]
theorem mvfderiv_norm_sq_sub_subtypeVal_eq_zero_iff (U : Opens G) (a : G) (x : U) :
    mvfderiv 𝓘(ℝ, G) (fun y : U ↦ ‖(y : G) - a‖ ^ 2) x = 0 ↔ (x : G) = a := by
  have hval : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, G) (Subtype.val : U → G) x :=
    (contMDiff_subtypeVal (U := U) x).mdifferentiableAt one_ne_zero
  have hd := mvfderiv_norm_sq_comp (hval.sub (mdifferentiableAt_const (c := a)))
  rw [mvfderiv_sub hval mdifferentiableAt_const, mvfderiv_const, sub_zero] at hd
  have hd_apply (v : TangentSpace 𝓘(ℝ, G) x) :
      mvfderiv 𝓘(ℝ, G) (fun y : U ↦ ‖(y : G) - a‖ ^ 2) x v =
        2 * inner ℝ ((x : G) - a) (mvfderiv 𝓘(ℝ, G) (Subtype.val : U → G) x v) := by
    simpa only [Pi.sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, two_smul, add_apply, two_mul] using DFunLike.congr_fun hd v
  have happ (v : G) : mvfderiv 𝓘(ℝ, G) (fun y : U ↦ ‖(y : G) - a‖ ^ 2) x v =
      2 * inner ℝ ((x : G) - a) v := by
    -- Read the inclusion's tangent vector in `G` using the canonical derivative identity.
    exact (hd_apply v).trans (congrArg (fun w : G ↦ 2 * inner ℝ ((x : G) - a) w)
      (Manifold.mvfderiv_subtype_val_apply x v))
  constructor
  · intro h
    have h0 := happ ((x : G) - a)
    rw [h, real_inner_self_eq_norm_sq] at h0
    have h1 : 2 * ‖(x : G) - a‖ ^ 2 = 0 := h0.symm
    simpa [sub_eq_zero] using h1
  · intro h
    -- Tangent vectors of the open subset are read as vectors of `G`.
    refine ContinuousLinearMap.ext fun v : G ↦ ?_
    rw [happ v, h, sub_self, inner_zero_left, mul_zero]
    rfl

/-- The differential of the squared distance to `c` in the flat metric:
`d‖· - c‖²_y v = 2 ⟪y - c, v⟫`. -/
theorem mvfderiv_norm_sub_sq_model_space_apply (c y : G) (v : TangentSpace 𝓘(ℝ, G) y) :
    mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z - c‖ ^ (2 : ℕ)) y v =
      2 * inner ℝ (y - c) (NormedSpace.fromTangentSpace y v) := by
  have key (u : G) : fderiv ℝ (fun z : G ↦ ‖z - c‖ ^ (2 : ℕ)) y u = 2 * inner ℝ (y - c) u := by
    rw [(hasFDerivAt_norm_sq_sub c y).fderiv, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
  rw [mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact key v

/-- The differential of the squared norm in the flat metric: `d‖·‖²_y v = 2 ⟪y, v⟫`. -/
theorem mvfderiv_norm_sq_model_space_apply (y : G) (v : TangentSpace 𝓘(ℝ, G) y) :
    mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z‖ ^ (2 : ℕ)) y v =
      2 * inner ℝ y (NormedSpace.fromTangentSpace y v) := by
  simpa only [sub_zero] using mvfderiv_norm_sub_sq_model_space_apply 0 y v

/-- The derivative of the squared norm along the dilation field `c • y` is `2 c ‖y‖²`. -/
theorem mvfderiv_norm_sq_model_space_smul_self (c : ℝ) (y : G) :
    mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z‖ ^ (2 : ℕ)) y (c • y) = 2 * c * ‖y‖ ^ 2 := by
  let v : TangentSpace 𝓘(ℝ, G) y := c • y
  calc mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z‖ ^ (2 : ℕ)) y v = 2 * inner ℝ y (c • y) := by
        rw [mvfderiv_norm_sq_model_space_apply, NormedSpace.fromTangentSpace_apply]
    _ = 2 * c * ‖y‖ ^ 2 := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc]

/-- The squared distance to `c` has vanishing differential exactly at `c`. -/
theorem mvfderiv_norm_sub_sq_model_space_eq_zero_iff {c y : G} :
    mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z - c‖ ^ (2 : ℕ)) y = 0 ↔ y = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 :=
      mvfderiv_norm_sub_sq_model_space_apply c y ((NormedSpace.fromTangentSpace y).symm (y - c))
    rw [h, zero_apply, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq] at h0
    have h' : ‖y - c‖ = 0 := by nlinarith [norm_nonneg (y - c)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h')
  · ext v
    rw [mvfderiv_norm_sub_sq_model_space_apply, sub_eq_zero.2 h, inner_zero_left, mul_zero,
      zero_apply]

/-- The distance to `c` is smooth away from `c`. -/
theorem contMDiffAt_norm_sub_model_space {c y : G} (hy : y ≠ c) {k : ℕ∞ω} :
    ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ) k (fun z : G ↦ ‖z - c‖) y :=
  ((contDiffAt_norm ℝ (sub_ne_zero.2 hy)).comp y (contDiffAt_id.sub contDiffAt_const)).contMDiffAt

/-- **The differential of the distance to `c`.** Away from `c`, in the flat metric,
`d‖· - c‖_y v = ⟪y - c, v⟫ / ‖y - c‖`. At `y = c` both sides vanish. -/
theorem mvfderiv_norm_sub_model_space_apply (c y : G) (v : TangentSpace 𝓘(ℝ, G) y) :
    mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z - c‖) y v =
      inner ℝ (y - c) (NormedSpace.fromTangentSpace y v) / ‖y - c‖ := by
  rcases eq_or_ne y c with rfl | hy
  · rw [sub_self, inner_zero_left, zero_div, mvfderiv_eq_fderiv_apply,
      fderiv_comp_sub (f := (‖·‖)) y, sub_self]
    have h0 : fderiv ℝ (‖·‖) (0 : G) = 0 := by
      rcases subsingleton_or_nontrivial G with hG | hG
      · ext u
        rw [Subsingleton.elim u 0, map_zero, zero_apply]
      · exact fderiv_zero_of_not_differentiableAt (not_differentiableAt_norm_zero G)
    rw [h0]
    exact zero_apply (v : G)
  have key (u : G) : fderiv ℝ (fun z : G ↦ ‖z - c‖) y u = inner ℝ (y - c) u / ‖y - c‖ := by
    rw [fderiv_comp_sub (f := (‖·‖)) c, (hasFDerivAt_norm_of_ne (sub_ne_zero.2 hy)).fderiv,
      smul_apply, innerSL_apply_apply, smul_eq_mul, inv_mul_eq_div]
  rw [mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact key v

/-- The distance to `c` has vanishing differential exactly at `c`. -/
theorem mvfderiv_norm_sub_model_space_eq_zero_iff {c y : G} :
    mvfderiv 𝓘(ℝ, G) (fun z : G ↦ ‖z - c‖) y = 0 ↔ y = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 :=
      mvfderiv_norm_sub_model_space_apply c y ((NormedSpace.fromTangentSpace y).symm (y - c))
    rw [h, zero_apply, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq] at h0
    by_contra hy
    have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    rw [eq_div_iff hr.ne', zero_mul] at h0
    exact (pow_pos hr 2).ne' h0.symm
  · ext v
    rw [mvfderiv_norm_sub_model_space_apply, sub_eq_zero.2 h, inner_zero_left, zero_div, zero_apply]

end Real

end TauCeti
