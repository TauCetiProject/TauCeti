/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.InjectivityRadius
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.BlowUp
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet

/-!
# Check: the normal blow-ups of a great circle

Let `p` and `q` be orthogonal unit vectors and let `V` be the `1`-varifold on the round sphere `Sⁿ`
of the great circle through `p` and `q`, traversed once: the image of the length measure on
`(-π, π]` under `t ↦ (γ(t), ℝ γ'(t))`, where `γ(t) = cos t • p + sin t • q`
(`greatCircleVarifold`). Its weight has total mass `2π`
(`weight_greatCircleVarifold_univ`).

In the normal ball of radius `π` at `p` the logarithm maps the great circle isometrically onto a
diameter, `log_p (γ(t)) = t v` for the unit vector `v` at `p` pointing to `q`. So the asymptotic
mass formula for the blow-ups of `V` at `p` is an equality: `‖V_{p,r}‖(B_ρ(0)) = 2ρ` as long as
`r ρ ≤ π` (`weight_normalBlowUp_greatCircleVarifold_ball`). For `n = 2` this is the great circle on
the unit sphere of `ℝ³`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §38 and §42.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold Topology
open TauCeti.grassmannBundle
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Examples.GreatCircleVarifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {p q : sphere (0 : E) 1} (hpq : ⟪(p : E), (q : E)⟫_ℝ = 0)

private theorem norm_mfderiv_sphereGreatCircle (t s : ℝ) :
    ‖mfderiv 𝓘(ℝ) (𝓡 n) (sphereGreatCircle p q hpq) t s‖ = |s| := by
  rw [mfderiv_apply_eq_smul_curveVelocity, norm_smul, norm_curveVelocity_sphereGreatCircle,
    mul_one, Real.norm_eq_abs]

/-- A great circle is an immersion of the line. -/
theorem injective_mfderiv_sphereGreatCircle (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ) (𝓡 n) (sphereGreatCircle p q hpq) t) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_
  have h := norm_mfderiv_sphereGreatCircle (n := n) hpq t s
  rw [hs, norm_zero] at h
  exact (abs_eq_zero (α := ℝ)).1 h.symm

variable (n) in
/-- The `1`-varifold on `Sⁿ` of the great circle through the orthogonal unit vectors `p` and `q`,
traversed once and with multiplicity one. -/
def greatCircleVarifold : Measure (grassmannBundle (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _) (finrank ℝ ℝ)) :=
  immersionMeasure 𝓘(ℝ) (𝓡 n) (injective_mfderiv_sphereGreatCircle hpq)
    (volume.restrict (Ioc (-Real.pi) Real.pi)) 1

private theorem continuous_lift : Continuous fun t : ℝ ↦
    immersionLift 𝓘(ℝ) (𝓡 n) (injective_mfderiv_sphereGreatCircle hpq t) :=
  continuous_immersionLift _ _ _ ((contMDiff_sphereGreatCircle p q hpq).of_le (by simp))

/-- The great circle has length `2π`. -/
theorem weight_greatCircleVarifold_univ [MeasurableSpace E] [BorelSpace E] :
    weight (greatCircleVarifold n hpq) univ = ENNReal.ofReal (2 * Real.pi) := by
  have hγ := (contMDiff_sphereGreatCircle (n := n) p q hpq).continuous
  rw [greatCircleVarifold, weight_immersionMeasure _ _ _ _ _ (continuous_lift hpq).aemeasurable,
    Nat.cast_one, one_smul, Measure.map_apply hγ.measurable .univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  ring_nf

include hpq in
/-- The unit tangent vector at `p` pointing to `q`. -/
private theorem exists_mvfderiv_coe_eq : ∃ v : TangentSpace (𝓡 n) p,
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v = (q : E) := by
  have h : (q : E) ∈ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p).range := by
    rw [range_mvfderiv_subtypeVal]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hpq
  exact h

/-- In the ball of radius `s ≤ π` about `p` lies the arc of the great circle with `|t| < s`. -/
private theorem preimage_image_ball_inter_Ioc {v : TangentSpace (𝓡 n) p}
    (hv : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v = (q : E)) (hv₁ : ‖v‖ = 1) {s : ℝ}
    (hs : s ≤ Real.pi) :
    sphereGreatCircle p q hpq ⁻¹' (riemannianExp (𝓡 n) (sphere (0 : E) 1) p '' ball 0 s) ∩
      Ioc (-Real.pi) Real.pi = Ioo (-s) s := by
  ext t
  rw [mem_inter_iff, mem_preimage, mem_Ioo, ← abs_lt]
  constructor
  · rintro ⟨⟨w, hw, hwt⟩, ht⟩
    rw [mem_ball_zero_iff] at hw
    have hcos : Real.cos |t| = Real.cos ‖w‖ := by
      rw [Real.cos_abs, ← inner_coe_riemannianExp_sphere p w, hwt, real_inner_comm,
        inner_sphereGreatCircle_left]
    rwa [Real.injOn_cos ⟨abs_nonneg t, abs_le.2 ⟨ht.1.le, ht.2⟩⟩
      ⟨norm_nonneg w, hw.le.trans hs⟩ hcos]
  · intro ht
    have ht' := abs_lt.1 (ht.trans_le hs)
    refine ⟨⟨t • v, ?_, riemannianExp_smul_eq_sphereGreatCircle p q hpq v hv t⟩, ht'.1, ht'.2.le⟩
    rwa [mem_ball_zero_iff, norm_smul, hv₁, mul_one]

/-- The logarithm at `p` has Jacobian `1` along the tangent lines of the great circle. -/
private theorem euclideanJacobian_riemannianLog_lift {t : ℝ} (ht : |t| < Real.pi) :
    euclideanJacobian (𝓡 n) (riemannianLog (𝓡 n) (sphere (0 : E) 1) p (ball 0 Real.pi))
      (immersionLift 𝓘(ℝ) (𝓡 n) (injective_mfderiv_sphereGreatCircle hpq t)) = 1 := by
  obtain ⟨v, hv⟩ := exists_mvfderiv_coe_eq (n := n) hpq
  have hv₁ : ‖v‖ = 1 := by rw [norm_tangentSpace_sphere, hv, norm_eq_of_mem_sphere]
  have hN := isNormalDomain_ball_sphere_pi (n := n) p
  have hmem {s : ℝ} (hs : |s| < Real.pi) : s • v ∈ ball (0 : TangentSpace (𝓡 n) p) Real.pi := by
    rwa [mem_ball_zero_iff, norm_smul, hv₁, mul_one]
  have hexp (s : ℝ) := riemannianExp_smul_eq_sphereGreatCircle p q hpq v hv s
  have hlog : riemannianLog (𝓡 n) (sphere (0 : E) 1) p (ball 0 Real.pi) ∘
      sphereGreatCircle p q hpq =ᶠ[𝓝 t] fun s ↦ s • v := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
    rw [comp_apply, ← hexp, hN.riemannianLog_riemannianExp (hmem hs)]
  have hdiff := hN.mdifferentiableAt_riemannianLog (q := sphereGreatCircle p q hpq t)
    ⟨_, hmem ht, hexp t⟩
  have hγ := (contMDiff_sphereGreatCircle (n := n) p q hpq).mdifferentiableAt (x := t) (by simp)
  have hd := (hasDerivAt_comp_curve hdiff (hasMFDerivAt_curveVelocity hγ)).unique
    (((hasDerivAt_id t).smul_const v).congr_of_eventuallyEq hlog)
  have key (s : ℝ) : ‖mvfderiv (𝓡 n)
      (riemannianLog (𝓡 n) (sphere (0 : E) 1) p (ball 0 Real.pi)) (sphereGreatCircle p q hpq t)
      (mfderiv 𝓘(ℝ) (𝓡 n) (sphereGreatCircle p q hpq) t s)‖ =
        ‖mfderiv 𝓘(ℝ) (𝓡 n) (sphereGreatCircle p q hpq) t s‖ := by
    rw [norm_mfderiv_sphereGreatCircle, mfderiv_apply_eq_smul_curveVelocity]
    exact (congrArg norm ((map_smul _ s _).trans (congrArg (s • ·) hd))).trans
      (by simp [norm_smul, hv₁])
  have hval := coe_immersionLift 𝓘(ℝ) (𝓡 n) (injective_mfderiv_sphereGreatCircle (n := n) hpq t)
  -- The base point of the lift is `γ(t)`; replace the lift by a variable to rewrite it.
  generalize immersionLift 𝓘(ℝ) (𝓡 n) (injective_mfderiv_sphereGreatCircle hpq t) = P at hval ⊢
  obtain ⟨P, hP⟩ := P
  subst hval
  refine euclideanJacobian_eq_one_of_norm_eq fun w hw ↦ ?_
  obtain ⟨s, rfl⟩ := (Submodule.range_starProjection _).le hw
  exact key s

/-- **Check of the asymptotic mass formula**: the normal blow-up at `p` of a great circle through
`p` has mass exactly `2ρ` in the ball of radius `ρ`, as long as `r ρ ≤ π`. -/
theorem weight_normalBlowUp_greatCircleVarifold_ball
    [MeasurableSpace (TangentSpace (𝓡 n) p)] [BorelSpace (TangentSpace (𝓡 n) p)]
    {r ρ : ℝ} (hr : 0 < r) (hρ : r * ρ ≤ Real.pi) :
    Euclidean.weight (normalBlowUp (greatCircleVarifold n hpq) p (ball 0 Real.pi) r) (ball 0 ρ) =
      ENNReal.ofReal (2 * ρ) := by
  obtain ⟨v, hv⟩ := exists_mvfderiv_coe_eq (n := n) hpq
  have hv₁ : ‖v‖ = 1 := by rw [norm_tangentSpace_sphere, hv, norm_eq_of_mem_sphere]
  have hN := isNormalDomain_ball_sphere_pi (n := n) p
  have hsub : ball (0 : TangentSpace (𝓡 n) p) (r * ρ) ⊆ ball 0 Real.pi := ball_subset_ball hρ
  have hL := continuous_lift (n := n) hpq
  have hO : IsOpen (riemannianExp (𝓡 n) (sphere (0 : E) 1) p '' ball 0 (r * ρ)) :=
    (hN.isLocalDiffeomorphOn.isLocalHomeomorphOn.mono hsub).isOpen_image isOpen_ball
  have hOm := (hO.preimage (continuous_proj (F := EuclideanSpace ℝ (Fin n))
    (E := (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)) (k := finrank ℝ ℝ))).measurableSet
  have hJ : ContinuousOn (fun P ↦ ENNReal.ofReal (euclideanJacobian (𝓡 n)
      (riemannianLog (𝓡 n) (sphere (0 : E) 1) p (ball 0 Real.pi)) P))
      (proj ⁻¹' (riemannianExp (𝓡 n) (sphere (0 : E) 1) p '' ball 0 (r * ρ)) :
        Set (grassmannBundle (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _) (finrank ℝ ℝ))) := fun P hP ↦
    (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_euclideanJacobian hN.isOpen_image
      (hN.contMDiffOn_riemannianLog.of_le (by simp)) (image_mono hsub hP))).continuousWithinAt
  have hset := preimage_image_ball_inter_Ioc hpq hv hv₁ hρ
  rw [weight_normalBlowUp_ball hN hr hsub, greatCircleVarifold, immersionMeasure_def,
    Nat.cast_one, one_smul, Measure.restrict_map hL.measurable hOm,
    lintegral_map' (by
      rw [← Measure.restrict_map hL.measurable hOm]; exact hJ.aemeasurable hOm) hL.aemeasurable,
    Measure.restrict_restrict (hL.measurable hOm)]
  simp only [← preimage_comp, comp_def, proj_immersionLift]
  rw [hset, setLIntegral_congr_fun measurableSet_Ioo (g := 1) fun t ht ↦ by
      simp only [euclideanJacobian_riemannianLog_lift hpq ((abs_lt.2 ht).trans_le hρ),
        ENNReal.ofReal_one, Pi.one_apply]]
  simp only [Pi.one_apply, setLIntegral_one, Real.volume_Ioo, finrank_self, pow_one]
  rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

end TauCeti.Examples.GreatCircleVarifold
