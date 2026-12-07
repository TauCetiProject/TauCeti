/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.StandardCap.Metric
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Regularity
import TauCeti.LinearAlgebra.Dimension.FactFinrank

/-!
# Sectional curvature of the standard cap

Every standard cap profile gives a punctured cap with nonnegative sectional curvature
on all tangent planes. Concavity controls the radial Hessian, and the slope bound
`0 ≤ f' ≤ 1` controls the vertical curvature correction to the round sphere.
Near the missing tip the profile is `2 sin (r / 2)`, and every tangent plane has sectional
curvature `1/4`, that of the round sphere of radius `2`.
These conclusions concern the native Levi-Civita connection of the constructed metric.

Polar coordinates `(r, u) ↦ r u` are a local isometry from the punctured cap to the standard cap
metric `TauCeti.IsStandardCapProfile.metric` on `V`, which is smooth also at the tip. Sectional
curvature is natural under local isometries, so both conclusions transfer to the standard cap away
from the tip, and they extend to the tip because sectional curvature bounds pass to limits
(`CovariantDerivative.le_sectionalCurvature_of_dense`,
`CovariantDerivative.hasSectionalCurvatureAt_of_eventually_nhdsNE`). Thus the standard cap has
nonnegative sectional curvature everywhere and is exactly round, of sectional curvature `1/4`, on a
ball about its tip.

## Main results

* `TauCeti.IsStandardCapProfile.sectionalCurvature_puncturedMetric_nonneg`,
  `TauCeti.IsStandardCapProfile.exists_hasSectionalCurvatureAt_puncturedMetric_round`: the
  punctured cap has nonnegative sectional curvature, and sectional curvature `1/4` near its
  missing tip.
* `TauCeti.IsStandardCapProfile.sectionalCurvature_metric_coneParametrization`: in polar
  coordinates the sectional curvature of the standard cap is that of the punctured cap.
* `TauCeti.IsStandardCapProfile.exists_sectionalCurvature_metric_eq_puncturedMetric`: away from
  the tip, every sectional curvature of the standard cap is one of the punctured cap.
* `TauCeti.IsStandardCapProfile.sectionalCurvature_metric_nonneg`: the standard cap has
  nonnegative sectional curvature, also at its tip.
* `TauCeti.IsStandardCapProfile.exists_hasSectionalCurvatureAt_metric_round`: on a ball about the
  tip, including the tip itself, the standard cap has sectional curvature `1/4`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture* (2007), Definition 12.1.
* B. O'Neill, *Semi-Riemannian Geometry* (1983), Chapter 7, Proposition 42.
-/

public noncomputable section

open Bundle CovariantDerivative
open TauCeti.Manifold.Cone (radiusDomain coe_radiusDomain_pos mem_radiusDomain)
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.IsStandardCapProfile

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

section Punctured

variable [Fact (Module.finrank ℝ V = n + 1)]

/-- The punctured standard cap has nonnegative sectional curvature on every tangent
plane, in any sphere dimension. The assertion includes dependent spanning vectors. -/
theorem sectionalCurvature_puncturedMetric_nonneg
    (p : radiusDomain × Metric.sphere (0 : V) 1)
    (u v : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    letI : RiemannianBundle (fun q : radiusDomain × Metric.sphere (0 : V) 1 ↦
      TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) := ⟨(hf.puncturedMetric (n := n) V).toRiemannianMetric⟩
    0 ≤ (leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))
      (radiusDomain × Metric.sphere (0 : V) 1)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))) p u v := by
  rw [hf.puncturedMetric_def]
  apply sectionalCurvature_warpedProdTangentSpace_real_sphere_nonneg (n := n)
    radiusDomain
    (hf.contDiff.contMDiff.comp contMDiff_subtypeVal)
    (fun r ↦ (hf.apply_pos (coe_radiusDomain_pos r)).ne') p
  · exact mul_nonpos_of_nonneg_of_nonpos (hf.apply_nonneg (coe_radiusDomain_pos p.1).le)
      (hf.deriv_deriv_nonpos (coe_radiusDomain_pos p.1).le)
  · have h₀ := hf.deriv_nonneg (coe_radiusDomain_pos p.1).le
    have h₁ := hf.deriv_le_one (coe_radiusDomain_pos p.1).le
    nlinarith

/-- Near its missing tip, the punctured standard cap has sectional curvature `1/4` on every
tangent plane, in any sphere dimension: there the profile is `2 sin (r / 2)`, and the metric is
that of the round sphere of radius `2`. -/
theorem exists_hasSectionalCurvatureAt_puncturedMetric_round :
    ∃ r₀ > 0, ∀ p : radiusDomain × Metric.sphere (0 : V) 1, (p.1 : ℝ) < r₀ →
      letI : RiemannianBundle (fun q : radiusDomain × Metric.sphere (0 : V) 1 ↦
        TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) :=
        ⟨(hf.puncturedMetric (n := n) V).toRiemannianMetric⟩
      (leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))
        (radiusDomain × Metric.sphere (0 : V) 1)).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))) p (1 / 4) := by
  obtain ⟨r₀, hr₀, h⟩ :=
    hf.exists_eq_two_mul_sin_and_deriv_eq_cos_and_deriv_deriv_eq_neg_sin_div_two
  refine ⟨r₀, hr₀, fun p hp ↦ ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := h p.1 ⟨(coe_radiusDomain_pos p.1).le, hp⟩
  rw [hf.puncturedMetric_def]
  apply hasSectionalCurvatureAt_warpedProdTangentSpace_real_sphere (n := n)
    radiusDomain
  · rw [h₀, h₂]
    ring
  · rw [h₀, h₁]
    linear_combination Real.sin_sq_add_cos_sq ((p.1 : ℝ) / 2)

end Punctured

/-! ### The standard cap metric -/

section Metric

open Metric (sphere)
open Module Set Filter Topology
open TauCeti.Manifold.Cone (parametrization contMDiff_parametrization)

variable [FiniteDimensional ℝ V]

/-- The sectional curvature of the standard cap at `r u`, for `r > 0` and `u` in the unit sphere,
on the plane spanned by the images of `a` and `b` under polar coordinates, is the sectional
curvature of the punctured standard cap at `(r, u)` on the plane spanned by `a` and `b`. -/
theorem sectionalCurvature_metric_coneParametrization [Fact (finrank ℝ V = n + 1)]
    (p : radiusDomain × sphere (0 : V) 1) (a b : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    (letI : RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      ⟨(hf.metric V).toRiemannianMetric⟩;
      (leviCivitaConnection 𝓘(ℝ, V) V).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, V))
        (parametrization ((↑) : sphere (0 : V) 1 → V) p)
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, V) (parametrization ((↑) : sphere (0 : V) 1 → V)) p a)
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, V) (parametrization ((↑) : sphere (0 : V) 1 → V)) p
          b)) =
    (letI : RiemannianBundle (fun q : radiusDomain × sphere (0 : V) 1 ↦
      TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) := ⟨(hf.puncturedMetric (n := n) V).toRiemannianMetric⟩;
      (leviCivitaConnection (𝓘(ℝ).prod (𝓡 n)) (radiusDomain × sphere (0 : V) 1)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))) p a b) := by
  rw [← hf.pullback_metric_coneParametrization,
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_pullback_of_isInvertible _
      (contMDiff_parametrization contMDiff_coe_sphere)
      Manifold.Cone.isInvertible_mfderiv_parametrization_coe_sphere]

/-- Away from the tip, the sectional curvature of the standard cap at `x` on the plane spanned by
`u` and `v` is the sectional curvature of the punctured standard cap, at a point of `(0, ∞) × Sⁿ`
of radius `‖x‖`, on the plane spanned by two vectors that are linearly independent whenever `u`
and `v` are. -/
theorem exists_sectionalCurvature_metric_eq_puncturedMetric [Fact (finrank ℝ V = n + 1)]
    {x : V} (hx : x ≠ 0) (u v : TangentSpace 𝓘(ℝ, V) x) :
    ∃ (p : radiusDomain × sphere (0 : V) 1) (a b : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p),
      (p.1 : ℝ) = ‖x‖ ∧ (LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![a, b]) ∧
      (letI : RiemannianBundle (fun y : V ↦ TangentSpace 𝓘(ℝ, V) y) :=
        ⟨(hf.metric V).toRiemannianMetric⟩;
        (leviCivitaConnection 𝓘(ℝ, V) V).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, V)) x u v) =
      (letI : RiemannianBundle (fun q : radiusDomain × sphere (0 : V) 1 ↦
        TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) := ⟨(hf.puncturedMetric (n := n) V).toRiemannianMetric⟩;
        (leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))
          (radiusDomain × sphere (0 : V) 1)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓘(ℝ).prod (𝓡 n))) p a b) := by
  obtain ⟨p, rfl⟩ : x ∈ range (parametrization ((↑) : sphere (0 : V) 1 → V)) := by
    rwa [Manifold.Cone.range_parametrization_coe_sphere]
  have hsurj :=
    (Manifold.Cone.isInvertible_mfderiv_parametrization_coe_sphere (n := n) p).surjective
  obtain ⟨a, rfl⟩ := hsurj u
  obtain ⟨b, rfl⟩ := hsurj v
  refine ⟨p, a, b, (Manifold.Cone.norm_parametrization_coe_sphere p).symm, fun huv ↦ ?_,
    hf.sectionalCurvature_metric_coneParametrization p a b⟩
  refine LinearIndependent.of_comp (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, V)
    (parametrization ((↑) : sphere (0 : V) 1 → V)) p).toLinearMap ?_
  convert huv using 1
  ext i
  fin_cases i <;> rfl

/-- **The standard cap has nonnegative sectional curvature**, also at its tip. The assertion
includes dependent spanning vectors. -/
theorem sectionalCurvature_metric_nonneg (x : V) (u v : TangentSpace 𝓘(ℝ, V) x) :
    letI : RiemannianBundle (fun y : V ↦ TangentSpace 𝓘(ℝ, V) y) :=
      ⟨(hf.metric V).toRiemannianMetric⟩
    0 ≤ (leviCivitaConnection 𝓘(ℝ, V) V).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, V)) x u v := by
  let : RiemannianBundle (fun y : V ↦ TangentSpace 𝓘(ℝ, V) y) :=
    ⟨(hf.metric V).toRiemannianMetric⟩
  by_cases huv : LinearIndependent ℝ ![u, v]
  swap
  · rw [sectionalCurvature_apply,
      not_not.mp (Matrix.det_gram_ne_zero_iff_linearIndependent.not.mpr huv), div_zero]
  have hV : 2 ≤ finrank ℝ V := by simpa using huv.fintype_card_le_finrank
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨n, _⟩ := exists_fact_finrank_eq_succ (R := ℝ) (M := V)
  refine (leviCivitaConnection 𝓘(ℝ, V) V).le_sectionalCurvature_of_dense _
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, V)) (dense_compl_singleton 0)
    (fun y hy u v _ ↦ ?_) x huv
  obtain ⟨p, a, b, -, -, h⟩ :=
    hf.exists_sectionalCurvature_metric_eq_puncturedMetric (n := n) hy u v
  rw [h]
  exact hf.sectionalCurvature_puncturedMetric_nonneg p a b

/-- **The round tip of the standard cap**: on a ball about the tip, including the tip itself, the
standard cap has sectional curvature `1/4` on every tangent plane, that of the round sphere of
radius `2`. -/
theorem exists_hasSectionalCurvatureAt_metric_round :
    ∃ r₀ > 0, ∀ x : V, ‖x‖ < r₀ →
      letI : RiemannianBundle (fun y : V ↦ TangentSpace 𝓘(ℝ, V) y) :=
        ⟨(hf.metric V).toRiemannianMetric⟩
      (leviCivitaConnection 𝓘(ℝ, V) V).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, V)) x (1 / 4) := by
  let : RiemannianBundle (fun y : V ↦ TangentSpace 𝓘(ℝ, V) y) :=
    ⟨(hf.metric V).toRiemannianMetric⟩
  rcases lt_or_ge (finrank ℝ V) 2 with hV | hV
  · exact ⟨1, one_pos, fun x _ ↦ hasSectionalCurvatureAt_of_finrank_le_one _ _ x _
      (by rw [TauCeti.finrank_tangentSpace]; omega)⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨n, _⟩ := exists_fact_finrank_eq_succ (R := ℝ) (M := V)
  obtain ⟨r₀, hr₀, h⟩ := hf.exists_hasSectionalCurvatureAt_puncturedMetric_round (V := V) (n := n)
  have hne (x : V) (hx : ‖x‖ < r₀) (hx0 : x ≠ 0) :
      (leviCivitaConnection 𝓘(ℝ, V) V).HasSectionalCurvatureAt
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, V)) x (1 / 4) := by
    refine (hasSectionalCurvatureAt_iff _ _ _ _).2 fun u v huv ↦ ?_
    obtain ⟨p, a, b, hp, hab, hpab⟩ :=
      hf.exists_sectionalCurvature_metric_eq_puncturedMetric (n := n) hx0 u v
    rw [hpab]
    let : RiemannianBundle (fun q : radiusDomain × sphere (0 : V) 1 ↦
      TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) := ⟨(hf.puncturedMetric (n := n) V).toRiemannianMetric⟩
    exact (h p (hp ▸ hx)).sectionalCurvature_eq a b (hab huv)
  refine ⟨r₀, hr₀, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact (leviCivitaConnection 𝓘(ℝ, V) V).hasSectionalCurvatureAt_of_eventually_nhdsNE _
      (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, V)) <| eventually_nhdsWithin_iff.2 <|
        eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) fun y hy hy0 ↦
          hne y (mem_ball_zero_iff.1 hy) hy0
  · exact hne x hx hx0

end Metric

end TauCeti.IsStandardCapProfile
