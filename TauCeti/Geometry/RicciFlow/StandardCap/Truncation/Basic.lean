/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
public import TauCeti.Geometry.RicciFlow.StandardCap.Metric
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Compact truncations of a standard cap

Scaling the closed unit ball by a positive cutoff radius identifies it with the
closed core of the standard cap. The pullback of the cap metric is smooth up to
the boundary, with the actual differential of the inclusion giving its
tangent-space pairing.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 15.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Function Metric Module Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.StandardCap

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inclusion of the radius-`R` cap core, in unit closed-ball coordinates. -/
def truncationMap (R : ℝ) (x : closedBall (0 : V) 1) : V :=
  R • (x : V)

/-- The scaled inclusion in ambient coordinates. -/
@[simp]
theorem truncationMap_apply (R : ℝ) (x : closedBall (0 : V) 1) :
    truncationMap R x = R • (x : V) := by
  rw [truncationMap]

/-- The inclusion is injective for a nonzero truncation radius. -/
theorem injective_truncationMap {R : ℝ} (hR : R ≠ 0) :
    Injective (truncationMap (V := V) R) := by
  intro x y h
  exact Subtype.ext ((smul_right_injective V hR) h)

/-- The image of a nonnegative-radius truncation is the corresponding closed ball. -/
theorem range_truncationMap {R : ℝ} (hR : 0 ≤ R) :
    range (truncationMap (V := V) R) = closedBall 0 R := by
  have hmap : truncationMap (V := V) R = (R • ·) ∘ Subtype.val :=
    funext (truncationMap_apply R)
  rw [hmap, range_comp, Subtype.range_coe, Set.image_smul, smul_unitClosedBall_of_nonneg hR]

end NormedSpace

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = n + 1)]

/-- The scaled closed-ball inclusion is smooth up to its boundary. -/
theorem contMDiff_truncationMap (R : ℝ) (k : ℕ∞ω) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V) k (truncationMap (V := V) R) := by
  have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) k (fun x : V ↦ R • x) :=
    (contDiff_const_smul R).contMDiff
  exact hs.comp contMDiff_subtypeVal_closedBall

/-- The ambient-valued derivative scales the closed-ball tangent equivalence by the radius. -/
@[simp]
theorem mvfderiv_truncationMap (R : ℝ) (x : closedBall (0 : V) 1) :
    mvfderiv (𝓡∂ (n + 1)) (truncationMap R) x =
      R • (subtypeValClosedBallTangentEquiv (n := n + 1) x).toContinuousLinearMap := by
  have hx := (contMDiff_subtypeVal_closedBall (n := n + 1) (k := 1) x).mdifferentiableAt one_ne_zero
  calc
    _ = R • mvfderiv (𝓡∂ (n + 1)) Subtype.val x := mvfderiv_const_smul hx R
    _ = _ := by rw [subtypeValClosedBallTangentEquiv_toContinuousLinearMap, mvfderiv]

/-- The differential used by the pullback metric evaluates by scaling the tangent vector. -/
@[simp]
theorem mfderiv_truncationMap_apply (R : ℝ) (x : closedBall (0 : V) 1)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) (truncationMap R) x v =
      R • subtypeValClosedBallTangentEquiv (n := n + 1) x v := by
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply, mvfderiv_truncationMap,
    smul_apply, ContinuousLinearEquiv.coe_coe]

/-- The scaled inclusion has injective differential at every point of the closed ball. -/
theorem injective_mfderiv_truncationMap {R : ℝ} (hR : R ≠ 0) (x : closedBall (0 : V) 1) :
    Injective (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) (truncationMap R) x) := by
  exact (contMDiff_subtypeVal_closedBall (n := n + 1) (k := 1) x).mdifferentiableAt
    one_ne_zero |>.injective_mfderiv_const_smul
      (injective_mfderiv_subtypeVal_closedBall (n := n + 1) x) hR

end TauCeti.StandardCap

namespace TauCeti.IsStandardCapProfile

open StandardCap

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = n + 1)] {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

/-- The cap metric on the compact radius-`R` core in unit closed-ball coordinates. -/
def truncationMetric {R : ℝ} (hR : 0 < R) :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : closedBall (0 : V) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  (hf.metric V).pullback (truncationMap R) (contMDiff_truncationMap R (∞ + 1))
    (injective_mfderiv_truncationMap hR.ne')

/-- The metric of the compact truncation is the pullback by the actual scaled inclusion. -/
@[simp]
theorem truncationMetric_inner {R : ℝ} (hR : 0 < R) (x : closedBall (0 : V) 1)
    (u v : TangentSpace (𝓡∂ (n + 1)) x) :
    (hf.truncationMetric hR).inner x u v = (hf.metric V).inner (truncationMap R x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) (truncationMap R) x u)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, V) (truncationMap R) x v) :=
  ContMDiffRiemannianMetric.pullback_inner _ _ _ _ x u v

end TauCeti.IsStandardCapProfile
