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
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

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
and its inverse is smooth at the image of every point off the corner `x₀ = y₀ = 0`. The proofs
read both maps in ambient coordinates, `TauCeti.prodHalfSpaceAmbient` and
`TauCeti.prodHalfSpaceAmbientInv` of `TauCeti.Geometry.Manifold.Boundary.Corner.Basic`. These are
the transition maps of the charts that round the corner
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
* `TauCeti.hasFDerivAt_prodHalfSpaceAmbient_apply_zero`: the normal coordinate of the rounding has
  zero derivative where both normal coordinates vanish.
* `TauCeti.not_mdifferentiableAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm`,
  `TauCeti.not_mdifferentiableAt_roundedSquareHomeomorph_symm`: at the corner, the inverses are not
  differentiable.
* `TauCeti.contMDiff_roundedSquareHomeomorph`,
  `TauCeti.isLocalDiffeomorphAt_roundedSquareHomeomorph`,
  `TauCeti.isLocalDiffeomorphAt_roundedSquareHomeomorph_symm`: the rounding of the square of collar
  depths is smooth, and off the corner a local diffeomorphism in both directions.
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
    simpa only [quadrantSq_fst] using congrArg Prod.fst (quadrantSq_halfPlaneSqrt hu)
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
  rw [funext prodHalfSpaceAmbient_apply]
  exact (euclideanHalfSpaceBoundaryNormalEquiv _).contDiff.comp
    (((euclideanHalfSpaceBoundaryNormalEquiv _).contDiff.comp
      (hb.prodMk ((h₁.pow 2).sub (h₂.pow 2)))).prodMk ((contDiff_const.mul h₁).mul h₂))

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
    (fun w _ ↦ prodHalfSpaceAmbientInv_apply w) (prodHalfSpaceAmbientInv_apply v)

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

/-- On the half-space, the inverse of rounding the corner, read in charts, is
`TauCeti.prodHalfSpaceAmbientInv`. -/
private theorem prodHalfSpaceAmbientInv_eq_writtenInExtChartAt
    (y : EuclideanHalfSpace (p + q + 1 + 1)) {v : EuclideanSpace ℝ (Fin (p + q + 1 + 1))}
    (hv : v ∈ range (𝓡∂ (p + q + 1 + 1))) :
    prodHalfSpaceAmbientInv p q v =
      writtenInExtChartAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) y
        (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q).symm v := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hv
  -- The product of half-spaces carries the product of the self-charts, not `chartedSpaceSelf`, so
  -- `extChartAt_self_eq` does not rewrite its chart; both charts are the identity by definition.
  change _ = (𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))
    ((euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q).symm ((𝓡∂ (p + q + 1 + 1)).symm v))
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv,
    euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm_apply,
    modelWithCornersEuclideanHalfSpace_prod_apply]

/-- The normal coordinate `2 x₀ y₀` of `TauCeti.prodHalfSpaceAmbient` has zero derivative at a point
whose two normal coordinates vanish. -/
theorem hasFDerivAt_prodHalfSpaceAmbient_apply_zero
    {x : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))}
    (hx : x.1 0 = 0 ∧ x.2 0 = 0) :
    HasFDerivAt (fun x ↦ prodHalfSpaceAmbient p q x 0) (0 : _ →L[ℝ] ℝ) x := by
  simp only [prodHalfSpaceAmbient_apply_zero]
  let L₁ : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (p + 1))).comp (ContinuousLinearMap.fst ℝ _ _)
  let L₂ : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (q + 1))).comp (ContinuousLinearMap.snd ℝ _ _)
  have h₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (p + 1)) ×
      EuclideanSpace ℝ (Fin (q + 1)) ↦ x.1 0) L₁ x := L₁.hasFDerivAt
  have h₂ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (p + 1)) ×
      EuclideanSpace ℝ (Fin (q + 1)) ↦ x.2 0) L₂ x := L₂.hasFDerivAt
  exact ((h₁.const_mul (2 : ℝ)).mul h₂).congr_fderiv (by ext <;> simp [hx.1, hx.2])

/-- **The inverse of rounding the corner is not differentiable at the corner**: at the image of a
point whose two normal coordinates vanish, the inverse of
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph` is not differentiable. Off the corner
it is smooth (`TauCeti.contMDiffAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm`). -/
theorem not_mdifferentiableAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm
    {z : EuclideanHalfSpace (p + 1) × EuclideanHalfSpace (q + 1)}
    (hz : z.1.val 0 = 0 ∧ z.2.val 0 = 0) :
    ¬ MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
      (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q).symm
      (euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z) := by
  let J := 𝓡∂ (p + q + 1 + 1)
  set y := euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph p q z
  intro h
  have hG : DifferentiableWithinAt ℝ (prodHalfSpaceAmbientInv p q) (range J) (J y) :=
    h.differentiableWithinAt_writtenInExtChartAt.congr
      (fun _ hv ↦ prodHalfSpaceAmbientInv_eq_writtenInExtChartAt y hv)
      (prodHalfSpaceAmbientInv_eq_writtenInExtChartAt y (mem_range_self _))
  -- `prodHalfSpaceAmbientInv` sends `J y` to the corner point of the product.
  have hJy : J y = prodHalfSpaceAmbient p q (z.1.val, z.2.val) :=
    coe_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_apply z
  have hx₀ : prodHalfSpaceAmbientInv p q (J y) = (z.1.val, z.2.val) := by
    rw [hJy]
    exact prodHalfSpaceAmbientInv_prodHalfSpaceAmbient z.1.property z.2.property
  -- The normal coordinate `2 x₀ y₀` of `prodHalfSpaceAmbient` has zero derivative at the corner.
  let φ : EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) → ℝ :=
    fun x ↦ prodHalfSpaceAmbient p q x 0
  have hφ : HasFDerivAt φ (0 : _ →L[ℝ] ℝ) (prodHalfSpaceAmbientInv p q (J y)) := by
    rw [hx₀]
    exact hasFDerivAt_prodHalfSpaceAmbient_apply_zero hz
  -- On the half-space, the normal coordinate of `prodHalfSpaceAmbient ∘ prodHalfSpaceAmbientInv`
  -- is the normal coordinate `v ↦ v 0`.
  have h₀ := (hφ.comp_hasFDerivWithinAt (J y) hG.hasFDerivWithinAt).congr
    (f₁ := fun v : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) ↦ v 0) (fun v hv ↦ ?_) ?_
  · let L : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have h₁ : HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin (p + q + 1 + 1)) ↦ v 0) L
        (range J) (J y) :=
      L.hasFDerivAt.hasFDerivWithinAt
    -- The two derivatives agree, as the half-space has unique derivatives; on `e₀` the first is
    -- `0` and the second is `1`.
    have := congrArg (fun T ↦ T (EuclideanSpace.single 0 1))
      ((J.uniqueDiffOn _ (mem_range_self y)).eq h₀ h₁)
    simp [L] at this
  · rw [range_modelWithCornersEuclideanHalfSpace] at hv
    exact (congrArg (fun w ↦ w 0) (prodHalfSpaceAmbient_prodHalfSpaceAmbientInv hv)).symm
  · have hy : 0 ≤ J y 0 := y.property
    exact (congrArg (fun w ↦ w 0) (prodHalfSpaceAmbient_prodHalfSpaceAmbientInv hy)).symm

end HalfSpace

/-! ### The rounded square of collar depths -/

section RoundedSquare

open _root_.TauCeti.EuclideanHalfSpace

/-- Rounding the corner of the product of two half-lines. -/
local notation "ρ₀" => euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph 0 0

/-- The product of the inclusions of the collar depths into the half-line, a local
diffeomorphism. -/
private theorem isLocalDiffeomorph_val_prod_val {n : WithTop ℕ∞} :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n
      (Prod.map (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)
        (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)) :=
  isLocalDiffeomorph_subtype_val.prodMap isLocalDiffeomorph_subtype_val

/-- The rounding of the square of collar depths is smooth. -/
theorem contMDiff_roundedSquareHomeomorph {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n roundedSquareHomeomorph := by
  intro z
  rw [← (isLocalDiffeomorph_subtype_val (I := 𝓡∂ (1 + 1)) (n := n)
    (roundedSquareHomeomorph z)).comp_contMDiffAt_iff
      roundedSquareHomeomorph.continuous.continuousAt]
  have h : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n
      (ρ₀ ∘ Prod.map (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)
        (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)) :=
    contMDiff_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph.comp
      (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal)
  exact (h z).congr_of_eventuallyEq (Eventually.of_forall coe_roundedSquareHomeomorph_apply)

/-- Away from the corner, the inverse of the rounding of the square of collar depths is smooth. -/
theorem contMDiffAt_roundedSquareHomeomorph_symm {n : WithTop ℕ∞}
    {z : normalIioOpens 1 × normalIioOpens 1} (hz : (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    ContMDiffAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n roundedSquareHomeomorph.symm
      (roundedSquareHomeomorph z) := by
  rw [← (isLocalDiffeomorph_val_prod_val (n := n) _).comp_contMDiffAt_iff
    roundedSquareHomeomorph.symm.continuous.continuousAt]
  have h₀ := contMDiffAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm (p := 0) (q := 0)
    (n := n) (z := ((z.1 : EuclideanHalfSpace 1), (z.2 : EuclideanHalfSpace 1))) hz
  rw [← coe_roundedSquareHomeomorph_apply] at h₀
  have h := h₀.comp (roundedSquareHomeomorph z) (contMDiff_subtypeVal.contMDiffAt)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  exact Prod.ext (coe_roundedSquareHomeomorph_symm_apply_fst w)
    (coe_roundedSquareHomeomorph_symm_apply_snd w)

/-- At the corner, the inverse of the rounding of the square of collar depths is not
differentiable. -/
theorem not_mdifferentiableAt_roundedSquareHomeomorph_symm {z : normalIioOpens 1 × normalIioOpens 1}
    (hz : (z.1 : EuclideanHalfSpace 1).val 0 = 0 ∧ (z.2 : EuclideanHalfSpace 1).val 0 = 0) :
    ¬ MDifferentiableAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) roundedSquareHomeomorph.symm
      (roundedSquareHomeomorph z) := by
  intro h
  have hP : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      (Prod.map (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)
        (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1))
      (roundedSquareHomeomorph.symm (roundedSquareHomeomorph z)) :=
    (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal).mdifferentiableAt one_ne_zero
  -- The depths of a point of the rounded square are read by the inverse of `ρ₀`.
  have h₁ : MDifferentiableAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      ((ρ₀).symm ∘
        (Subtype.val : roundedSquare → EuclideanHalfSpace (1 + 1))) (roundedSquareHomeomorph z) :=
    (hP.comp _ h).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (coe_roundedSquareHomeomorph_symm_apply w).symm)
  have hv := isLocalDiffeomorph_subtype_val (I := 𝓡∂ (1 + 1)) (n := 1) (roundedSquareHomeomorph z)
  have hLI : MDifferentiableAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1))
      ((ρ₀).symm ∘ (Subtype.val : roundedSquare → EuclideanHalfSpace (1 + 1)))
      (hv.localInverse (roundedSquareHomeomorph z).val) := by
    rw [hv.localInverse_left_inv hv.localInverse_mem_target]
    exact h₁
  have h₂ := hLI.comp _ (hv.mdifferentiableAt_localInverse one_ne_zero)
  have h₃ := h₂.congr_of_eventuallyEq (hv.localInverse_eventuallyEq_right.mono fun w hw ↦ by
    simp only [Function.comp_apply] at hw ⊢
    rw [hw])
  rw [coe_roundedSquareHomeomorph_apply] at h₃
  exact not_mdifferentiableAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm
    (z := ((z.1 : EuclideanHalfSpace 1), (z.2 : EuclideanHalfSpace 1))) hz h₃

/-- The pairs of collar depths off the corner, an open set. -/
private def offCorner : Set (normalIioOpens 1 × normalIioOpens 1) :=
  {z | (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0}

private theorem isOpen_offCorner : IsOpen offCorner := by
  refine (isOpen_ne_fun ?_ continuous_const).union (isOpen_ne_fun ?_ continuous_const) <;>
    fun_prop

/-- The rounding of the square of collar depths, restricted to the complement of the corner. -/
private noncomputable def roundedSquareOffCorner :
    OpenPartialHomeomorph (normalIioOpens 1 × normalIioOpens 1) roundedSquare :=
  roundedSquareHomeomorph.toOpenPartialHomeomorph.restrOpen offCorner isOpen_offCorner

private theorem roundedSquareOffCorner_source : roundedSquareOffCorner.source = offCorner := by
  simp [roundedSquareOffCorner]

private theorem contMDiffOn_roundedSquareOffCorner {n : WithTop ℕ∞} :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n roundedSquareOffCorner
      roundedSquareOffCorner.source :=
  contMDiff_roundedSquareHomeomorph.contMDiffOn

private theorem contMDiffOn_roundedSquareOffCorner_symm {n : WithTop ℕ∞} :
    ContMDiffOn (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n roundedSquareOffCorner.symm
      roundedSquareOffCorner.target := by
  rintro _ ⟨-, hwW⟩
  have := contMDiffAt_roundedSquareHomeomorph_symm (n := n)
    (z := roundedSquareHomeomorph.symm _) hwW
  rw [Homeomorph.apply_symm_apply] at this
  exact this.contMDiffWithinAt

/-- Away from the corner, the rounding of the square of collar depths is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_roundedSquareHomeomorph {n : WithTop ℕ∞}
    {z : normalIioOpens 1 × normalIioOpens 1} (hz : (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n roundedSquareHomeomorph z :=
  roundedSquareOffCorner.isLocalDiffeomorphAt_of_contMDiffOn contMDiffOn_roundedSquareOffCorner
    contMDiffOn_roundedSquareOffCorner_symm (by rw [roundedSquareOffCorner_source]; exact hz)

/-- Away from the corner, the inverse of the rounding of the square of collar depths is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_roundedSquareHomeomorph_symm {n : WithTop ℕ∞} {w : roundedSquare}
    (hw : ((roundedSquareHomeomorph.symm w).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((roundedSquareHomeomorph.symm w).2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n roundedSquareHomeomorph.symm w :=
  roundedSquareOffCorner.isLocalDiffeomorphAt_symm_of_contMDiffOn
    contMDiffOn_roundedSquareOffCorner contMDiffOn_roundedSquareOffCorner_symm ⟨trivial, hw⟩

end RoundedSquare

end TauCeti
