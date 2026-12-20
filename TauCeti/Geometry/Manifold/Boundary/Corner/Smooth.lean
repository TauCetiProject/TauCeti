/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The corner model is smooth away from the corner

`TauCeti.quadrantHomeomorphHalfPlane` identifies the closed quadrant `[0, ∞)²` with the closed
half-plane `[0, ∞) × ℝ` by complex squaring, `(a, b) ↦ (2ab, a² - b²)`. This file shows that the
identification is smooth wherever it can be.

In real coordinates, squaring is the polynomial map `TauCeti.quadrantSq`, smooth on all of `ℝ²`,
with vanishing derivative at the origin (`TauCeti.hasFDerivAt_quadrantSq_zero`). Its inverse on the
half-plane is `TauCeti.halfPlaneSqrt`, `(u, w) ↦ (√((r + w) / 2), √((r - w) / 2))` with
`r = √(u² + w²)`. On the boundary line `u = 0` one of the two radicands vanishes, so `halfPlaneSqrt`
is not smooth as a map on `ℝ²` there. It is smooth *within* the half-plane `0 ≤ u` at every point
except the origin (`TauCeti.contDiffWithinAt_halfPlaneSqrt`): where `r + w > 0`, the second
coordinate is `u / (2 √((r + w) / 2))` on the half-plane, and where `r - w > 0` the first coordinate
is `u / (2 √((r - w) / 2))`; the two open sets cover the plane without the origin.

At the origin the inverse cannot be differentiable, since the derivative of squaring vanishes
there. This is why a product of manifolds with boundary is a manifold with corners, and why rounding
its corner needs collars.

The same holds for the product of two Euclidean half-spaces,
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q :
H^(p+1) × H^(q+1) ≃ₜ H^(p+q+2)`, which applies complex squaring to the two normal coordinates
`x₀`, `y₀`. It is smooth from the product model `(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))` to
`𝓡∂ (p + q + 2)`,
and its inverse is smooth at the image of every point off the corner `x₀ = y₀ = 0`. In ambient
coordinates the homeomorphism and its inverse are `TauCeti.prodHalfSpaceAmbient` and
`TauCeti.prodHalfSpaceAmbientInv`. These are the transition maps of the charts that round the corner
of a product of manifolds with collared boundary. The proofs of the two smoothness statements
follow `TauCeti.EuclideanHalfSpace.collarDiffeomorph`: an explicit ambient map, the smoothness of
the inverse of the target model on its range, and a congruence.

## Main results

* `TauCeti.contDiff_quadrantSq`, `TauCeti.hasFDerivAt_quadrantSq_zero`: complex squaring is smooth,
  with vanishing derivative at the origin.
* `TauCeti.contDiffWithinAt_halfPlaneSqrt`: its inverse is smooth within the half-plane away from
  the origin.
* `TauCeti.contMDiff_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph`: rounding the corner of a
  product of half-spaces is smooth.
* `TauCeti.contMDiffAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm`: its inverse is
  smooth away from the corner.
-/

public section

open Set Filter
open scoped NNReal Topology ContDiff Manifold

namespace TauCeti

/-! ### Complex squaring and its inverse in real coordinates -/

/-- Complex squaring is smooth. -/
theorem contDiff_quadrantSq {n : WithTop ℕ∞} : ContDiff ℝ n quadrantSq := by
  rw [show quadrantSq = fun p : ℝ × ℝ ↦ (2 * p.1 * p.2, p.1 ^ 2 - p.2 ^ 2) from
    funext quadrantSq_apply]
  fun_prop

/-- **The derivative of complex squaring vanishes at the origin.** -/
theorem hasFDerivAt_quadrantSq_zero : HasFDerivAt quadrantSq (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasFDerivAt_snd
  have h₁ : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2) _ (0 : ℝ × ℝ) :=
    (hfst.const_mul (2 : ℝ)).mul hsnd
  have h₂ : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.2 ^ 2) _ (0 : ℝ × ℝ) :=
    (hfst.pow 2).fun_sub (hsnd.pow 2)
  rw [show quadrantSq = fun p : ℝ × ℝ ↦ (2 * p.1 * p.2, p.1 ^ 2 - p.2 ^ 2) from
    funext quadrantSq_apply]
  exact (h₁.prodMk h₂).congr_fderiv (by ext <;> simp)

/-- Complex squaring vanishes only at the origin. -/
@[simp]
theorem quadrantSq_eq_zero_iff {p : ℝ × ℝ} : quadrantSq p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, quadrantSq_apply]⟩
  rw [quadrantSq_apply, Prod.ext_iff] at h
  have ha : 2 * p.1 * p.2 = 0 := h.1
  have hb : p.1 ^ 2 - p.2 ^ 2 = 0 := h.2
  rcases mul_eq_zero.1 ha with h' | h'
  · have ha₀ : p.1 = 0 := by simpa using h'
    refine Prod.ext ha₀ (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [ha₀] at hb
    linarith
  · refine Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_) h'
    rw [h'] at hb
    linarith

/-- Where `r + w > 0`, `TauCeti.halfPlaneSqrt` agrees on the half-plane with
`(u, w) ↦ (A, u / (2 A))` for `A = √((r + w) / 2)`, which is smooth there. -/
private theorem contDiffWithinAt_halfPlaneSqrt_of_pos {n : WithTop ℕ∞} {q : ℝ × ℝ}
    (hq : 0 ≤ q.1) (h : 0 < √(q.1 ^ 2 + q.2 ^ 2) + q.2) :
    ContDiffWithinAt ℝ n halfPlaneSqrt {q | 0 ≤ q.1} q := by
  set r : ℝ × ℝ → ℝ := fun q ↦ √(q.1 ^ 2 + q.2 ^ 2)
  set A : ℝ × ℝ → ℝ := fun q ↦ √((r q + q.2) / 2)
  have hApos : ∀ q', 0 < r q' + q'.2 → 0 < A q' := fun q' h' ↦ Real.sqrt_pos.2 (by positivity)
  have hAeq : ∀ q', A q' = (halfPlaneSqrt q').1 := fun _ ↦ by rw [halfPlaneSqrt_apply]
  have hq₂ : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
    intro h₀
    simp only [h₀, Real.sqrt_zero, zero_add] at h
    nlinarith [sq_nonneg q.1]
  have hA : ContDiffAt ℝ n A q :=
    ((ContDiffAt.sqrt (by fun_prop : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) q)
      hq₂).add contDiffAt_snd).div_const 2 |>.sqrt
      (half_pos h).ne'
  have hG : ContDiffAt ℝ n (fun q ↦ (A q, q.1 / (2 * A q))) q :=
    hA.prodMk (contDiffAt_fst.div (contDiffAt_const.mul hA) (by have := hApos q h; positivity))
  have hopen : IsOpen {q' : ℝ × ℝ | 0 < r q' + q'.2} :=
    isOpen_lt continuous_const (by fun_prop)
  refine hG.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h), self_mem_nhdsWithin] with q' h' hu
  have h2 : 2 * (halfPlaneSqrt q').1 * (halfPlaneSqrt q').2 = q'.1 := by
    simpa only [quadrantSq_apply] using congrArg Prod.fst (quadrantSq_halfPlaneSqrt hu)
  have hA' : 0 < (halfPlaneSqrt q').1 := hAeq q' ▸ hApos q' h'
  rw [hAeq]
  refine Prod.ext rfl ?_
  dsimp only
  rw [eq_div_iff (by positivity)]
  linarith

/-- **The inverse of complex squaring is smooth within the half-plane away from the origin.** -/
theorem contDiffWithinAt_halfPlaneSqrt {n : WithTop ℕ∞} {q : ℝ × ℝ} (hq₀ : q ≠ 0) :
    ContDiffWithinAt ℝ n halfPlaneSqrt {q | 0 ≤ q.1} q := by
  rcases lt_or_ge q.1 0 with hneg | hq
  · -- Off the half-plane `|w| < r`, so both radicands are positive.
    have hw : |q.2| < √(q.1 ^ 2 + q.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have hr : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) q :=
      ContDiffAt.sqrt (by fun_prop) (by nlinarith)
    refine ContDiffAt.contDiffWithinAt ?_
    rw [show halfPlaneSqrt = fun q : ℝ × ℝ ↦
      (√((√(q.1 ^ 2 + q.2 ^ 2) + q.2) / 2), √((√(q.1 ^ 2 + q.2 ^ 2) - q.2) / 2)) from
        funext halfPlaneSqrt_apply]
    exact (((hr.add contDiffAt_snd).div_const 2).sqrt (by linarith [neg_abs_le q.2])).prodMk
      (((hr.sub contDiffAt_snd).div_const 2).sqrt (by linarith [le_abs_self q.2]))
  have hr : 0 < √(q.1 ^ 2 + q.2 ^ 2) := by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h ↦ hq₀ ?_)
    have h₁ : q.1 ^ 2 = 0 := by linarith [sq_nonneg q.1, sq_nonneg q.2]
    have h₂ : q.2 ^ 2 = 0 := by linarith [sq_nonneg q.1, sq_nonneg q.2]
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h₁) (pow_eq_zero_iff two_ne_zero |>.1 h₂)
  rcases lt_or_ge 0 (√(q.1 ^ 2 + q.2 ^ 2) + q.2) with h | h
  · exact contDiffWithinAt_halfPlaneSqrt_of_pos hq h
  -- Otherwise `r - w > 0`: reflect `w ↦ -w`, which swaps the two coordinates.
  set σ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
  have hσ : ContDiff ℝ n σ := by fun_prop
  have hpos : 0 < √((σ q).1 ^ 2 + (σ q).2 ^ 2) + (σ q).2 := by
    simp only [σ, neg_sq]
    linarith
  have key := (contDiffWithinAt_halfPlaneSqrt_of_pos (n := n) (q := σ q) hq hpos).comp q
    hσ.contDiffAt.contDiffWithinAt (fun _ hq' ↦ hq' : MapsTo σ {q | 0 ≤ q.1} {q | 0 ≤ q.1})
  refine (contDiff_snd.prodMk contDiff_fst).contDiffAt.comp_contDiffWithinAt q key |>.congr
    (fun q' _ ↦ ?_) ?_ <;> simp [σ, halfPlaneSqrt_apply, sub_eq_add_neg]

/-! ### Products of half-spaces -/

section HalfSpace

variable {p q : ℕ}

/-- `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` in ambient coordinates: the
normal coordinate is `2 x₀ y₀`, followed by `x₀² - y₀²` and the boundary coordinates of the two
factors. -/
noncomputable def prodHalfSpaceAmbient (p q : ℕ)
    (x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    EuclideanSpace ℝ (Fin (p + q + 1 + 1)) :=
  euclideanHalfSpaceBoundaryNormalEquiv (p + q + 1)
    (euclideanHalfSpaceBoundaryNormalEquiv (p + q)
      (EuclideanSpace.finAddEquivProd.symm
        (euclideanHalfSpaceBoundaryProj p x.1, euclideanHalfSpaceBoundaryProj q x.2),
        x.1 0 ^ 2 - x.2 0 ^ 2),
      2 * x.1 0 * x.2 0)

/-- The inverse of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` in ambient
coordinates: `TauCeti.halfPlaneSqrt` recovers the two normal coordinates from the first two
coordinates. -/
noncomputable def prodHalfSpaceAmbientInv (p q : ℕ) (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) :=
  (euclideanHalfSpaceBoundaryNormalEquiv p
      ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
        (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).1,
        (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).1),
    euclideanHalfSpaceBoundaryNormalEquiv q
      ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
        (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).2,
        (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).2))

/-- The formula for `TauCeti.prodHalfSpaceAmbient`. -/
theorem prodHalfSpaceAmbient_apply
    (x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    prodHalfSpaceAmbient p q x =
      euclideanHalfSpaceBoundaryNormalEquiv (p + q + 1)
        (euclideanHalfSpaceBoundaryNormalEquiv (p + q)
          (EuclideanSpace.finAddEquivProd.symm
            (euclideanHalfSpaceBoundaryProj p x.1, euclideanHalfSpaceBoundaryProj q x.2),
            x.1 0 ^ 2 - x.2 0 ^ 2),
          2 * x.1 0 * x.2 0) :=
  (rfl)

/-- The formula for `TauCeti.prodHalfSpaceAmbientInv`. -/
theorem prodHalfSpaceAmbientInv_apply (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    prodHalfSpaceAmbientInv p q v =
      (euclideanHalfSpaceBoundaryNormalEquiv p
          ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
            (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).1,
            (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).1),
        euclideanHalfSpaceBoundaryNormalEquiv q
          ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
            (euclideanHalfSpaceBoundaryProj (p + q + 1) v))).2,
            (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).2)) :=
  (rfl)

/-- The normal coordinate of `TauCeti.prodHalfSpaceAmbient` is `2 x₀ y₀`. -/
@[simp]
theorem prodHalfSpaceAmbient_apply_zero
    (x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :
    prodHalfSpaceAmbient p q x 0 = 2 * x.1 0 * x.2 0 := by
  rw [prodHalfSpaceAmbient_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- The normal coordinate of the first component of `TauCeti.prodHalfSpaceAmbientInv` is the first
coordinate of `TauCeti.halfPlaneSqrt`. -/
@[simp]
theorem prodHalfSpaceAmbientInv_fst_apply_zero (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    (prodHalfSpaceAmbientInv p q v).1 0 =
      (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).1 := by
  rw [prodHalfSpaceAmbientInv_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- The normal coordinate of the second component of `TauCeti.prodHalfSpaceAmbientInv` is the
second coordinate of `TauCeti.halfPlaneSqrt`. -/
@[simp]
theorem prodHalfSpaceAmbientInv_snd_apply_zero (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    (prodHalfSpaceAmbientInv p q v).2 0 =
      (halfPlaneSqrt (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)).2 := by
  rw [prodHalfSpaceAmbientInv_apply, euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- The first normal coordinate of `TauCeti.prodHalfSpaceAmbientInv` is nonnegative. -/
theorem prodHalfSpaceAmbientInv_fst_apply_zero_nonneg (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    0 ≤ (prodHalfSpaceAmbientInv p q v).1 0 := by
  rw [prodHalfSpaceAmbientInv_fst_apply_zero, halfPlaneSqrt_apply]
  exact Real.sqrt_nonneg _

/-- The second normal coordinate of `TauCeti.prodHalfSpaceAmbientInv` is nonnegative. -/
theorem prodHalfSpaceAmbientInv_snd_apply_zero_nonneg (v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))) :
    0 ≤ (prodHalfSpaceAmbientInv p q v).2 0 := by
  rw [prodHalfSpaceAmbientInv_snd_apply_zero, halfPlaneSqrt_apply]
  exact Real.sqrt_nonneg _

/-- `TauCeti.prodHalfSpaceAmbient` is smooth: it is linear up to the quadratic terms
`x₀² - y₀²` and `2 x₀ y₀`. -/
theorem contDiff_prodHalfSpaceAmbient {n : WithTop ℕ∞} :
    ContDiff ℝ n (prodHalfSpaceAmbient p q) := by
  have h₁ : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) ↦
      x.1 0 := by fun_prop
  have h₂ : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) ↦
      x.2 0 := by fun_prop
  have hb := EuclideanSpace.finAddEquivProd.symm.contDiff.comp
    (((euclideanHalfSpaceBoundaryProj p).contDiff.comp contDiff_fst).prodMk
      ((euclideanHalfSpaceBoundaryProj q).contDiff.comp contDiff_snd)) (n := n)
  exact (euclideanHalfSpaceBoundaryNormalEquiv _).contDiff.comp
    (((euclideanHalfSpaceBoundaryNormalEquiv _).contDiff.comp
      (hb.prodMk ((h₁.pow 2).sub (h₂.pow 2)))).prodMk ((contDiff_const.mul h₁).mul h₂))

/-- `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is `TauCeti.prodHalfSpaceAmbient`
in ambient coordinates. -/
theorem coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply
    (z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)) :
    (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val =
      prodHalfSpaceAmbient p q (z.1.val, z.2.val) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [prodHalfSpaceAmbient]
  · rw [← euclideanHalfSpaceBoundaryProj_apply, ← euclideanHalfSpaceBoundaryProj_apply,
      euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply]
    simp [prodHalfSpaceAmbient]

/-- `TauCeti.prodHalfSpaceAmbientInv` is a right inverse of `TauCeti.prodHalfSpaceAmbient` on the
half-space. -/
@[simp]
theorem prodHalfSpaceAmbient_prodHalfSpaceAmbientInv {v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))}
    (hv : 0 ≤ v 0) : prodHalfSpaceAmbient p q (prodHalfSpaceAmbientInv p q v) = v := by
  have h := quadrantSq_halfPlaneSqrt (q := (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)) hv
  rw [quadrantSq_apply, Prod.ext_iff] at h
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [prodHalfSpaceAmbient, prodHalfSpaceAmbientInv] using h.1
  rw [← euclideanHalfSpaceBoundaryProj_apply, ← euclideanHalfSpaceBoundaryProj_apply]
  simp only [prodHalfSpaceAmbient, prodHalfSpaceAmbientInv,
    euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceBoundaryNormalEquiv,
    euclideanHalfSpaceBoundaryNormalEquiv_apply_zero, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]
    exact h.2
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_succ, euclideanHalfSpaceBoundaryProj_apply]

/-- `TauCeti.prodHalfSpaceAmbientInv` is a left inverse of `TauCeti.prodHalfSpaceAmbient` on the
product of the two half-spaces. -/
@[simp]
theorem prodHalfSpaceAmbientInv_prodHalfSpaceAmbient
    {x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))}
    (h₁ : 0 ≤ x.1 0) (h₂ : 0 ≤ x.2 0) :
    prodHalfSpaceAmbientInv p q (prodHalfSpaceAmbient p q x) = x := by
  have h := halfPlaneSqrt_quadrantSq (p := (x.1 0, x.2 0)) h₁ h₂
  rw [quadrantSq_apply] at h
  simp only [prodHalfSpaceAmbientInv, prodHalfSpaceAmbient,
    euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceBoundaryNormalEquiv,
    euclideanHalfSpaceBoundaryNormalEquiv_apply_zero, ContinuousLinearEquiv.apply_symm_apply, h,
    euclideanHalfSpaceBoundaryNormalEquiv_euclideanHalfSpaceBoundaryProj]

/-- The product model with corners sends a pair of half-space points to the pair of their
coordinates. -/
theorem modelWithCornersEuclideanHalfSpace_prod_apply
    (z : ModelProd (EuclideanHalfSpace (p + 1)) (EuclideanHalfSpace (q + 1))) :
    ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z = (z.1.val, z.2.val) := by
  rw [modelWithCorners_prod_coe]
  exact Prod.ext (by rw [Prod.map_fst, modelWithCornersEuclideanHalfSpace_apply])
    (by rw [Prod.map_snd, modelWithCornersEuclideanHalfSpace_apply])

/-- **Rounding the corner of a product of half-spaces is smooth.** -/
theorem contMDiff_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (𝓡∂ (p + q + 1 + 1)) n
      (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q) := by
  rw [chartedSpaceSelf_prod]
  let I := (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))
  let J := 𝓡∂ (p + q + 1 + 1)
  have hcoord : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + q + 1 + 1))) n
      (prodHalfSpaceAmbient p q ∘ I) :=
    contDiff_prodHalfSpaceAmbient.contMDiff.comp I.contMDiff
  have hpos : ∀ z, 0 ≤ prodHalfSpaceAmbient p q (I z) 0 := fun z ↦ by
    rw [modelWithCornersEuclideanHalfSpace_prod_apply, prodHalfSpaceAmbient_apply_zero]
    exact mul_nonneg (mul_nonneg zero_le_two z.1.property) z.2.property
  have hrange : ∀ z, prodHalfSpaceAmbient p q (I z) ∈ range J := fun z ↦ by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpos z
  refine (J.contMDiffOn_symm.comp_contMDiff hcoord hrange).congr fun z ↦ ?_
  apply Subtype.ext
  dsimp only [J, Function.comp_apply]
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le (hpos z)]
  -- The value of the subtype point built by `symm_apply_of_le` is the ambient point.
  change _ = prodHalfSpaceAmbient p q (I z)
  rw [modelWithCornersEuclideanHalfSpace_prod_apply,
    coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply]

/-- The inverse of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is
`TauCeti.prodHalfSpaceAmbientInv` in ambient coordinates: its two components are the two
components of `prodHalfSpaceAmbientInv`, whose normal coordinates are nonnegative. -/
theorem euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm_apply
    (y : EuclideanHalfSpace (p + q + 1 + 1)) :
    (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q).symm y =
      (⟨(prodHalfSpaceAmbientInv p q y.val).1, prodHalfSpaceAmbientInv_fst_apply_zero_nonneg _⟩,
        ⟨(prodHalfSpaceAmbientInv p q y.val).2,
          prodHalfSpaceAmbientInv_snd_apply_zero_nonneg _⟩) := by
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  rw [coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply]
  exact (prodHalfSpaceAmbient_prodHalfSpaceAmbientInv y.property).symm

/-- **The ambient inverse of rounding the corner is smooth away from the corner**: within the
half-space `0 ≤ v₀`, `TauCeti.prodHalfSpaceAmbientInv` is smooth at every point at which the
coordinates `v₀` and `v₁` read by `TauCeti.halfPlaneSqrt` do not both vanish. -/
theorem contDiffWithinAt_prodHalfSpaceAmbientInv {n : WithTop ℕ∞}
    {v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))}
    (hv : (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0) ≠ 0) :
    ContDiffWithinAt ℝ n (prodHalfSpaceAmbientInv p q) {v | 0 ≤ v 0} v := by
  let L : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) → ℝ × ℝ :=
    fun v ↦ (v 0, euclideanHalfSpaceBoundaryProj (p + q + 1) v 0)
  have hL : ContDiff ℝ n L := by fun_prop
  have hsq : ContDiffWithinAt ℝ n (halfPlaneSqrt ∘ L) {v | 0 ≤ v 0} v :=
    (contDiffWithinAt_halfPlaneSqrt (q := L v) hv).comp v hL.contDiffWithinAt
      (fun _ hw ↦ hw : MapsTo L {v | 0 ≤ v 0} {q | 0 ≤ q.1})
  have hΨ : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) × (ℝ × ℝ) ↦
      (euclideanHalfSpaceBoundaryNormalEquiv p
          ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
            (euclideanHalfSpaceBoundaryProj (p + q + 1) x.1))).1, x.2.1),
        euclideanHalfSpaceBoundaryNormalEquiv q
          ((EuclideanSpace.finAddEquivProd (euclideanHalfSpaceBoundaryProj (p + q)
            (euclideanHalfSpaceBoundaryProj (p + q + 1) x.1))).2, x.2.2)) := by
    fun_prop
  exact (hΨ.contDiffAt.comp_contDiffWithinAt v (contDiffWithinAt_id.prodMk hsq)).congr
    (fun _ _ ↦ rfl) rfl

/-- Off the corner, the image of a point under
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` has coordinates
`(2 x₀ y₀, x₀² - y₀²) ≠ 0`. -/
private theorem euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_ne_zero
    {z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)}
    (hz : z.1.val 0 ≠ 0 ∨ z.2.val 0 ≠ 0) :
    ((euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0,
      euclideanHalfSpaceBoundaryProj (p + q + 1)
        (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z).val 0) ≠ 0 := by
  rw [euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero,
    euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply,
    euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]
  intro h
  have h₀ := (quadrantSq_eq_zero_iff (p := (z.1.val 0, z.2.val 0))).1 (by rwa [quadrantSq_apply])
  rw [Prod.ext_iff] at h₀
  rcases hz with hz | hz
  exacts [hz h₀.1, hz h₀.2]

/-- **Rounding the corner of a product of half-spaces has a smooth inverse away from the corner**:
the inverse of `TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is smooth at the image
of every point at which one of the two normal coordinates is nonzero. -/
theorem contMDiffAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm {n : WithTop ℕ∞}
    {z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)}
    (hz : z.1.val 0 ≠ 0 ∨ z.2.val 0 ≠ 0) :
    ContMDiffAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) n
      (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q).symm
      (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z) := by
  rw [chartedSpaceSelf_prod]
  let I := (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))
  let J := 𝓡∂ (p + q + 1 + 1)
  set y := euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z
  have hG : ContDiffWithinAt ℝ n (prodHalfSpaceAmbientInv p q) (range J) (J y) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact contDiffWithinAt_prodHalfSpaceAmbientInv
      (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply_ne_zero hz)
  have hrange : ∀ v, prodHalfSpaceAmbientInv p q v ∈ range I := fun v ↦ by
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace,
      range_modelWithCornersEuclideanHalfSpace]
    exact ⟨prodHalfSpaceAmbientInv_fst_apply_zero_nonneg v,
      prodHalfSpaceAmbientInv_snd_apply_zero_nonneg v⟩
  have hcomp : ContMDiffAt J I n (I.symm ∘ prodHalfSpaceAmbientInv p q ∘ J) y := by
    have h₁ : ContMDiffAt J 𝓘(ℝ, _) n (prodHalfSpaceAmbientInv p q ∘ J) y :=
      contMDiffWithinAt_univ.1 <|
        hG.contMDiffWithinAt.comp y J.contMDiff.contMDiffAt.contMDiffWithinAt
          (fun v _ ↦ mem_range_self v)
    exact contMDiffWithinAt_univ.1 <|
      (I.contMDiffOn_symm _ (hrange _)).comp y h₁.contMDiffWithinAt (fun v _ ↦ hrange _)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ I.injective ?_)
  rw [Function.comp_apply, Function.comp_apply, I.right_inv (hrange _),
    modelWithCornersEuclideanHalfSpace_prod_apply,
    euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm_apply]
  dsimp only [J]
  rw [modelWithCornersEuclideanHalfSpace_apply]

end HalfSpace

end TauCeti
