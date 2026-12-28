/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.RiemannianMetric
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Double
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.RicciFlow.StandardCap.Metric

/-!
# Doubles of standard caps

The reflected ball double carries a Riemannian metric when the profile is constant on its
cylindrical collar. Pulling back along either truncation inclusion recovers the cap metric.
The doubled cap is complete in a finite-dimensional model space when the collar width is positive.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 12.5.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.IsStandardCapProfile

open OpenBall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L ε : ℝ}

local notation "I" => 𝓘(ℝ, V)
local notation "X" => doublePiece V L ε

private theorem radialReflect_preserves_capMetric {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2)
    (hL : 0 < L - ε) {x : X} (hx : x ∈ (doubleTransition hL.le).source)
    (v w : TangentSpace I x) :
    let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
    g.inner (doubleTransition hL.le x) (mfderiv I I (doubleTransition hL.le) x v)
      (mfderiv I I (doubleTransition hL.le) x w) = g.inner x v w := by
  let y := doubleTransition hL.le x
  have hxlow := (mem_doubleTransition_source hL.le x).mp hx
  have hxhigh := (mem_doublePiece_iff (x : V) L ε).mp x.property
  have hr : 0 < ‖(x : V)‖ := lt_trans hL hxlow
  have hy : (y : V) = radialReflect L (x : V) := coe_doubleTransition_eq_radialReflect hL.le hx
  have hry : ‖(y : V)‖ = 2 * L - ‖(x : V)‖ := by
    rw [hy, norm_radialReflect L hr (by linarith)]
  have hs : 0 < 2 * L - ‖(x : V)‖ := by linarith
  have hx₀ := norm_ne_zero_iff.mp hr.ne'
  have hy₀ := norm_ne_zero_iff.mp (hry.trans_ne hs.ne')
  have hfy := hconst ‖(y : V)‖ (by rw [hry]; linarith)
  have hfx := hconst ‖(x : V)‖ hxlow
  let A : V →L[ℝ] V := mfderiv I I (doubleTransition hL.le) x
  suffices ha : ∀ (a b : V),
      (hf.metric V).inner (y : V) (A a) (A b) = (hf.metric V).inner (x : V) a b by
    have hleft := (hf.metric V).restrictOpenTangentSpace_inner (doublePiece V L ε) y
      (mfderiv I I (doubleTransition hL.le) x v) (mfderiv I I (doubleTransition hL.le) x w)
    have hright := (hf.metric V).restrictOpenTangentSpace_inner (doublePiece V L ε) x v w
    simp only [Manifold.tangentSpaceOpenEquiv_apply] at hleft hright
    exact hleft.trans ((ha v w).trans hright.symm)
  intro a b
  have hA (u : V) : A u =
      ((2 * L - ‖(x : V)‖) / ‖(x : V)‖) • u -
        (2 * L * ⟪(x : V), u⟫_ℝ / ‖(x : V)‖ ^ 3) • (x : V) :=
    mfderiv_doubleTransition_apply hL.le hx u
  have hinner (z u₁ u₂ : V) (hz : z ≠ 0) :
      (hf.metric V).inner z u₁ u₂ = (f ‖z‖ / ‖z‖) ^ 2 * ⟪u₁, u₂⟫_ℝ +
        (1 - (f ‖z‖ / ‖z‖) ^ 2) / ‖z‖ ^ 2 * (⟪z, u₁⟫_ℝ * ⟪z, u₂⟫_ℝ) :=
    hf.metric_inner_of_ne_zero hz u₁ u₂
  refine (hinner (y : V) (A a) (A b) hy₀).trans (Eq.trans ?_ (hinner (x : V) a b hx₀).symm)
  rw [hA a, hA b, hfy, hfx, hry, hy, radialReflect_apply]
  simp only [inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a (x : V)]
  field_simp [hr.ne', hs.ne']
  ring

/-- The metric on the double formed by reflecting a cylindrical collar of the cap. -/
def doubleMetric {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε) :
    ContMDiffRiemannianMetric I ∞ V (fun z : Double V hL ↦ TangentSpace I z) :=
  let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
  (doubleTransition hL.le).gluedRiemannianMetric (n := ∞) g g
    (fun x hx v w ↦ radialReflect_preserves_capMetric hf hconst hL (x := x) hx v w)

/-- Pulling back the double metric along the left truncation inclusion recovers the cap metric. -/
@[simp]
theorem doubleMetric_inner_glueInl {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε)
    (x : doublePiece V L ε) (v w : TangentSpace I x) :
    let inl : X → Double V hL := (doubleTransition hL.le).toOpenPartialHomeomorph.glueInl
    (hf.doubleMetric hconst hL).inner (inl x)
      (mfderiv I I inl x v) (mfderiv I I inl x w) =
        (hf.metric V).inner (x : V) (mfderiv I I Subtype.val x v)
          (mfderiv I I Subtype.val x w) := by
  dsimp only
  unfold doubleMetric
  let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
  have h := (doubleTransition hL.le).gluedRiemannianMetric_inner_glueInl (n := ∞) g g
    (fun y hy a b ↦ radialReflect_preserves_capMetric hf hconst hL (x := y) hy a b) x v w
  exact h.trans ((hf.metric V).restrictOpenTangentSpace_inner_mfderiv_subtype_val _ x v w)

/-- Pulling back the double metric along the right truncation inclusion recovers the cap metric. -/
@[simp]
theorem doubleMetric_inner_glueInr {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε)
    (x : doublePiece V L ε) (v w : TangentSpace I x) :
    let inr : X → Double V hL := (doubleTransition hL.le).toOpenPartialHomeomorph.glueInr
    (hf.doubleMetric hconst hL).inner (inr x)
      (mfderiv I I inr x v) (mfderiv I I inr x w) =
        (hf.metric V).inner (x : V) (mfderiv I I Subtype.val x v)
          (mfderiv I I Subtype.val x w) := by
  dsimp only
  unfold doubleMetric
  let g := (hf.metric V).restrictOpenTangentSpace (doublePiece V L ε)
  have h := (doubleTransition hL.le).gluedRiemannianMetric_inner_glueInr (n := ∞) g g
    (fun y hy a b ↦ radialReflect_preserves_capMetric hf hconst hL (x := y) hy a b) x v w
  exact h.trans ((hf.metric V).restrictOpenTangentSpace_inner_mfderiv_subtype_val _ x v w)

/-- For positive collar width, the doubled cap is complete for its Riemannian distance. -/
theorem completeSpace_doubleMetric [FiniteDimensional ℝ V]
    {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
    (hconst : ∀ r > L - ε, f r = Real.sqrt 2) (hL : 0 < L - ε) (hε : 0 < ε) :
    letI : CompactSpace (Double V hL) := compactSpace_double hL hε
    letI : EMetricSpace (WithMetric (hf.doubleMetric (V := V) hconst hL)) :=
      .ofRiemannianMetric I (WithMetric (hf.doubleMetric (V := V) hconst hL))
    CompleteSpace (WithMetric (hf.doubleMetric (V := V) hconst hL)) := by
  let : CompactSpace (Double V hL) := compactSpace_double hL hε
  let : EMetricSpace (WithMetric (hf.doubleMetric (V := V) hconst hL)) :=
    .ofRiemannianMetric I (WithMetric (hf.doubleMetric (V := V) hconst hL))
  infer_instance

end TauCeti.IsStandardCapProfile
