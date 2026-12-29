/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distortion
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Distance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Intrinsic distances in round neck coordinates

One-sided quadratic bounds on a round neck chart transfer to squared intrinsic distances
in the open chart image. The comparison uses the explicit squared distance on a model strip.

Adapted from [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).

For the geometric neck model, see J. Morgan and G. Tian, *Ricci Flow and the Poincaré
Conjecture*, Definitions 2.16–2.18 and Proposition 2.19.
-/

public section

open Bundle InnerProductGeometry Manifold Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal TauCeti

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

private theorem riemannianEDist_shrinkingCylinder_source_sq (hn : 2 ≤ n) {t : ℝ} (ht : t < 1)
    {l r : ℝ} {U : Opens (S × ℝ)} (hU : U = prodIooOpens S l r) (p q : U) :
    letI : RiemannianBundle (fun x : S × ℝ ↦ TangentSpace P x) :=
      ⟨(shrinkingCylinderMetric (E := E) hn t).toRiemannianMetric⟩
    riemannianEDist P p q ^ 2 =
      ENNReal.ofReal (2 * ((n : ℝ) - 1) * (1 - t)) *
        (ENNReal.ofReal (angle (p.val.1 : E) (q.val.1 : E))) ^ 2 +
        ‖p.val.2 - q.val.2‖ₑ ^ 2 := by
  subst U
  exact riemannianEDist_shrinkingCylinder_prodIooOpens_sq hn ht p q

section Neck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun z : M ↦ TangentSpace J z)]

/-- A lower quadratic distortion bound on a round neck chart gives the same lower bound
on the squared intrinsic distance in its open image relative to the model strip. -/
theorem mul_le_riemannianEDist_neck_sq (hn : 2 ≤ n) {t : ℝ} (ht : t < 1)
    {l r : ℝ} (e : PartialDiffeomorph P J (S × ℝ) M 1)
    (he : e.source = (prodIooOpens S l r : Set (S × ℝ)))
    {a : ℝ≥0}
    (hl : ∀ z ∈ e.source, ∀ v : TangentSpace P z,
      (a : ℝ) ^ 2 * (shrinkingCylinderMetric (E := E) hn t).inner z v v ≤
        inner ℝ (mfderiv P J e z v) (mfderiv P J e z v))
    (x y : Opens.mk e.source e.open_source) :
    (a : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (2 * ((n : ℝ) - 1) * (1 - t)) *
      ENNReal.ofReal (angle (x.val.1 : E) (y.val.1 : E)) ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2) ≤
      riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y) ^ 2 := by
  let g := shrinkingCylinderMetric (E := E) hn t
  let : RiemannianBundle (fun z : S × ℝ ↦ TangentSpace P z) := ⟨g.toRiemannianMetric⟩
  have h := e.mul_riemannianEDist_le_riemannianEDist_toDiffeomorphSourceTarget
    (fun z hz v ↦ by rw [g.inner_riemannianBundle]; exact hl z hz v) x y
  have hd := riemannianEDist_shrinkingCylinder_source_sq hn ht (SetLike.coe_injective he) x y
  simpa only [mul_pow, hd] using pow_le_pow_left h 2

/-- An upper quadratic distortion bound on a round neck chart gives the same upper bound
on the squared intrinsic distance in its open image relative to the model strip. -/
theorem riemannianEDist_neck_sq_le_mul (hn : 2 ≤ n) {t : ℝ} (ht : t < 1)
    {l r : ℝ} (e : PartialDiffeomorph P J (S × ℝ) M 1)
    (he : e.source = (prodIooOpens S l r : Set (S × ℝ)))
    {b : ℝ≥0}
    (hu : ∀ z ∈ e.source, ∀ v : TangentSpace P z,
      inner ℝ (mfderiv P J e z v) (mfderiv P J e z v) ≤
        (b : ℝ) ^ 2 * (shrinkingCylinderMetric (E := E) hn t).inner z v v)
    (x y : Opens.mk e.source e.open_source) :
    riemannianEDist J (e.toDiffeomorphSourceTarget x) (e.toDiffeomorphSourceTarget y) ^ 2 ≤
      (b : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (2 * ((n : ℝ) - 1) * (1 - t)) *
        ENNReal.ofReal (angle (x.val.1 : E) (y.val.1 : E)) ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2) := by
  let g := shrinkingCylinderMetric (E := E) hn t
  let : RiemannianBundle (fun z : S × ℝ ↦ TangentSpace P z) := ⟨g.toRiemannianMetric⟩
  have hb : b ≠ 0 := by
    intro hb
    let v : TangentSpace P x.val :=
      (Manifold.tangentSpaceProdEquiv x.val).symm (0, (NormedSpace.fromTangentSpace x.val.2).symm 1)
    have hmv : mfderiv P J e x.val v = 0 :=
      real_inner_self_nonpos.mp (by simpa [hb] using hu x.val x.property v)
    have hv : v = 0 :=
      (map_eq_zero_iff _ (e.isInvertible_mfderiv one_ne_zero x.property).injective).mp hmv
    have h := congrArg
      (fun w ↦ NormedSpace.fromTangentSpace x.val.2 (Manifold.tangentSpaceProdEquiv x.val w).2) hv
    exact one_ne_zero (by simpa only [v, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      Prod.snd_zero] using h)
  have h := e.riemannianEDist_toDiffeomorphSourceTarget_le_mul hb
    (fun z hz v ↦ by rw [g.inner_riemannianBundle]; exact hu z hz v) x y
  have hd := riemannianEDist_shrinkingCylinder_source_sq hn ht (SetLike.coe_injective he) x y
  simpa only [mul_pow, hd] using pow_le_pow_left h 2

end Neck

end TauCeti
