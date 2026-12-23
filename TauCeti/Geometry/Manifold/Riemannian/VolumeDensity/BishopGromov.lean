/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Ricci.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normal
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Volume
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.Riemannian.TangentSpace
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Relative volume comparison on normal balls

In positive dimension, a radial Ricci lower bound implies that the ratio of normal-ball
volume to `modelBallVolume κ n r` is antitone on positive radii within the normal domain.
In dimension at least two and positive curvature the radii cannot exceed `π / √κ`.
For nonnegative radial Ricci curvature we also give Euclidean volume-ratio inequalities,
including dimension zero. All four comparisons concern balls with the same center.
For applications with different centers, the fraction bounds can be combined with measure
monotonicity using `Metric.ball_subset_ball'`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {p : M} {U : Set (TangentSpace I p)}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The radial model density is positive inside a normal ball with a radial Ricci bound. -/
private theorem curvatureSine_pow_pos_of_ricci
    (h : IsNormalDomain I M p U) {R κ : ℝ}
    (hsub : Metric.ball (0 : TangentSpace I p) R ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Ioo (0 : ℝ) 1,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v))
    {r : ℝ} (hr : r ∈ Ioo 0 R) : 0 < curvatureSine κ r ^ (Module.finrank ℝ E - 1) := by
  by_cases hd : 1 < Module.finrank ℝ E
  · exact pow_pos (curvatureSine_pos hr.1 fun hκ ↦
      hr.2.trans_le (h.le_pi_div_sqrt_of_ball_of_ricci hd hsub hRic hκ)) _
  · simp only [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hd), pow_zero, zero_lt_one]

omit [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The positive model volume of a normal ball is the radial lower integral of its density. -/
private theorem modelBallVolume_pos_and_eq_lintegral_of_ricci
    (h : IsNormalDomain I M p U) (hdim : 0 < Module.finrank ℝ E) {R κ : ℝ}
    (hsub : Metric.ball (0 : TangentSpace I p) R ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Ioo (0 : ℝ) 1,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v))
    {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 < modelBallVolume κ (Module.finrank ℝ E) r ∧
      ENNReal.ofReal (modelBallVolume κ (Module.finrank ℝ E) r) =
        ∫⁻ t in Ioo 0 r, ENNReal.ofReal (curvatureSine κ t ^ (Module.finrank ℝ E - 1)) := by
  by_cases hn : Module.finrank ℝ E = 1
  · refine ⟨?_, ?_⟩
    · simpa only [hn, modelBallVolume_one_dim] using hr.1
    · simpa only [hn, modelBallVolume_one_dim, Nat.sub_self, pow_zero] using
        ofReal_modelBallVolume_eq_lintegral_Ioo (κ := 0) 1 hr.1.le (by simp)
  · have hbound (hκ : 0 < κ) := hr.2.trans
      (h.le_pi_div_sqrt_of_ball_of_ricci (by omega : 1 < Module.finrank ℝ E) hsub hRic hκ)
    exact ⟨modelBallVolume_pos _ hr.1 hbound,
      ofReal_modelBallVolume_eq_lintegral_Ioo _ hr.1.le hbound⟩

omit [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The polar Jacobian ratio decreases on a unit normal ray under the radial Ricci bound. -/
private theorem antitoneOn_polarJacobianRatio_of_ricci
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : ‖v‖ = 1) {R κ : ℝ}
    (hsub : Metric.ball (0 : TangentSpace I p) R ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Ioo (0 : ℝ) 1,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)) :
    AntitoneOn (fun t : ℝ ↦ ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * ENNReal.ofReal
      (LinearMap.normDet (U := TangentSpace I p)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)).toLinearMap) /
      ENNReal.ofReal (curvatureSine κ t ^ (Module.finrank ℝ E - 1))) (Ioo 0 R) := by
  intro s hs t ht hst
  obtain ⟨b, htb, hbR⟩ := exists_between ht.2
  have hb : 0 < b := ht.1.trans htb
  have hvb := smul_mem_ball_zero_of_norm_eq_one hv hb.le hbR
  have hseg := h.smul_mem_Icc_of_smul_mem hb (hsub hvb)
  have hray (a : ℝ) (ha : a ∈ Ioo 0 b) : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ ≤
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (a • v))
          (curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • v)) a)
          (curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • v)) a) := by
    have hR := hRic (b • v) hvb (a / b) ⟨div_pos ha.1 hb, (div_lt_one hb).2 ha.2⟩
    rw [smul_smul, div_mul_cancel₀ _ hb.ne', norm_smul_of_nonneg hb.le, hv, mul_one] at hR
    have hm : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v) (b • v) =
        b • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v) v :=
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v)).map_smul b v
    rw [hm] at hR
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hR
    rw [curveVelocity_riemannianExp_smul (h.subset_expDomain (hseg a (Ioo_subset_Icc_self ha)))]
    apply le_of_mul_le_mul_right _ (pow_pos hb 2)
    convert hR using 1
    ring
  have hmono :=
    h.antitoneOn_pow_mul_normDet_mfderiv_riemannianExp_smul_div_curvatureSine_pow_of_ricci
      v hseg hray ⟨hs.1, hst.trans htb.le⟩
      ⟨ht.1, htb.le⟩ hst
  have hwpos (x : ℝ) (hx : x ∈ Ioo 0 R) := h.curvatureSine_pow_pos_of_ricci hsub hRic hx
  dsimp only
  rw [← ENNReal.ofReal_mul (pow_nonneg ht.1.le _),
    ← ENNReal.ofReal_mul (pow_nonneg hs.1.le _), ← ENNReal.ofReal_div_of_pos (hwpos t ht),
    ← ENNReal.ofReal_div_of_pos (hwpos s hs)]
  exact ENNReal.ofReal_le_ofReal hmono

/-- **Normal-ball Bishop–Gromov comparison.** In positive dimension under a radial Ricci
lower bound, the ratio of the volume of a ball to `modelBallVolume` is antitone on positive
radii up to `R`. In dimension at least two, positive curvature forces `R` to be at most the
first model conjugate radius. -/
theorem antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci
    (h : IsNormalDomain I M p U) (hdim : 0 < Module.finrank ℝ E) {R κ : ℝ}
    (hsub : Metric.ball (0 : TangentSpace I p) R ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Ioo (0 : ℝ) 1,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)) :
    AntitoneOn (fun r ↦ riemannianVolume I M (Metric.ball p r) /
      ENNReal.ofReal (modelBallVolume κ (Module.finrank ℝ E) r)) (Ioc 0 R) := by
  let n := Module.finrank ℝ E
  let F := EuclideanSpace ℝ (Fin n)
  have hFdim : Module.finrank ℝ F = n := finrank_euclideanSpace_fin
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (by rwa [hFdim])
  let A := tangentEuclideanEquiv (I := I) p
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (curvatureSine κ t ^ (n - 1))
  let f (u : Metric.sphere (0 : F) 1) (t : ℝ) := ENNReal.ofReal (t ^ (n - 1)) * ENNReal.ofReal
    (LinearMap.normDet (U := TangentSpace I p)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (A (t • (u : F)))).toLinearMap)
  have hw : Measurable w := ((contDiff_curvatureSine κ).continuous.pow _).measurable.ennreal_ofReal
  -- Identify the positive model volume and the normal-ball volume as radial integrals.
  have hwpos (x : ℝ) (hx : x ∈ Ioo 0 R) := h.curvatureSine_pow_pos_of_ricci hsub hRic hx
  have hmodelData (r : ℝ) (hr : r ∈ Ioc 0 R) :=
    h.modelBallVolume_pos_and_eq_lintegral_of_ricci hdim hsub hRic hr
  have hmodel (r : ℝ) (hr : r ∈ Ioc 0 R) :
      ENNReal.ofReal (modelBallVolume κ n r) = ∫⁻ t in Ioo 0 r, w t := (hmodelData r hr).2
  have hmodelpos (r : ℝ) (hr : r ∈ Ioc 0 R) :
      ENNReal.ofReal (modelBallVolume κ n r) ≠ 0 := (ENNReal.ofReal_pos.mpr (hmodelData r hr).1).ne'
  have hvol (r : ℝ) (hr : r ∈ Ioc 0 R) : riemannianVolume I M (Metric.ball p r) =
      ∫⁻ u : Metric.sphere (0 : F) 1, (∫⁻ t in Ioo (0 : ℝ) r, f u t)
        ∂(volume : Measure F).toSphere := by
    simpa only [f, finrank_euclideanSpace_fin] using
      h.riemannianVolume_ball_eq_lintegral_toSphere A ((ball_subset_ball hr.2).trans hsub)
  have hratio (u : Metric.sphere (0 : F) 1) :
      AntitoneOn (fun t ↦ f u t / w t) (Ioo 0 R) := by
    intro s hs t ht hst
    dsimp only [f, w]
    rw [A.map_smul, A.map_smul]
    exact h.antitoneOn_polarJacobianRatio_of_ricci
      (by rw [A.norm_map, mem_sphere_zero_iff_norm.mp u.property]) hsub hRic hs ht hst
  -- Compare the integral ratios on each ray, then integrate over the sphere.
  intro s hs t ht hst
  have hmono (u : Metric.sphere (0 : F) 1) := antitoneOn_setLIntegral_Ioo_div
    (μ := volume) (a := 0) hw
    (fun x hx ↦ (ENNReal.ofReal_pos.mpr (hwpos x hx)).ne') (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (hratio u) (fun r hr ↦ hmodel r hr ▸ hmodelpos r hr)
    (fun r hr ↦ hmodel r hr ▸ ENNReal.ofReal_ne_top) hs ht hst
  dsimp only
  rw [hvol t ht, hvol s hs, hmodel t ht, hmodel s hs]
  simp only [ENNReal.div_eq_inv_mul]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hmodel t ht ▸ hmodelpos t ht)),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hmodel s hs ▸ hmodelpos s hs))]
  exact lintegral_mono fun u ↦ by simpa only [ENNReal.div_eq_inv_mul] using hmono u

/-- **Normal-ball Bishop–Gromov comparison for nonnegative Ricci curvature.** The
volume of a ball divided by its radius to the dimension is antitone on the positive
radii up to a specified normal radius. -/
theorem antitoneOn_riemannianVolume_ball_div_pow_of_ricci_nonneg
    (h : IsNormalDomain I M p U) {R : ℝ}
    (hsub : Metric.ball (0 : TangentSpace I p) R ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v)) :
    AntitoneOn (fun r ↦ riemannianVolume I M (Metric.ball p r) /
      ENNReal.ofReal (r ^ Module.finrank ℝ E)) (Ioc 0 R) := by
  by_cases hdim : 0 < Module.finrank ℝ E
  swap
  · have hzero : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    have : Subsingleton F := Module.finrank_zero_iff.mp
      (finrank_euclideanSpace_fin.trans hzero)
    let A := tangentEuclideanEquiv (I := I) p
    intro s hs t ht _
    have hball (r : ℝ) (hr : 0 < r) : Metric.ball (0 : F) r = Set.univ :=
      (Metric.nonempty_ball.mpr hr).eq_univ
    dsimp only
    rw [hzero, pow_zero, pow_zero, ENNReal.ofReal_one, div_one, div_one,
      h.riemannianVolume_ball_eq_setLIntegral_normDet A ((ball_subset_ball ht.2).trans hsub),
      h.riemannianVolume_ball_eq_setLIntegral_normDet A ((ball_subset_ball hs.2).trans hsub),
      hball t ht.1, hball s hs.1]
  have hmono := h.antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci
    hdim hsub (κ := 0) (by simpa using hRic)
  intro s hs t ht hst
  have hm := hmono hs ht hst
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  dsimp only at hm
  have hratio (v : ℝ≥0∞) (r : ℝ) :
      v / ENNReal.ofReal (r ^ Module.finrank ℝ E / Module.finrank ℝ E) =
        ENNReal.ofReal (Module.finrank ℝ E) * (v / ENNReal.ofReal (r ^ Module.finrank ℝ E)) := by
    rw [ENNReal.ofReal_div_of_pos hn, ENNReal.div_eq_inv_mul,
      ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl (ENNReal.ofReal_pos.mpr hn).ne')]
    simp only [ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm]
  simp only [modelBallVolume_zero_curvature hdim.ne', hratio] at hm
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hn).ne' ENNReal.ofReal_ne_top).mp hm

/-- Under a radial Ricci lower bound in positive dimension, the volume of a smaller
normal ball is at least the corresponding model-volume fraction of the larger ball. -/
theorem ofReal_modelBallVolume_div_mul_riemannianVolume_ball_le_of_ricci
    (h : IsNormalDomain I M p U) (hdim : 0 < Module.finrank ℝ E) {s t κ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hsub : Metric.ball (0 : TangentSpace I p) t ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) t, ∀ a ∈ Ioo (0 : ℝ) 1,
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * κ * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (a • v))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v) v)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v) v)) :
    ENNReal.ofReal (modelBallVolume κ (Module.finrank ℝ E) s /
      modelBallVolume κ (Module.finrank ℝ E) t) * riemannianVolume I M (Metric.ball p t) ≤
        riemannianVolume I M (Metric.ball p s) := by
  rcases eq_or_lt_of_le hs with rfl | hs0
  · simp only [modelBallVolume_zero_right, zero_div, ENNReal.ofReal_zero, zero_mul, zero_le]
  have ht := hs0.trans_le hst
  have hpos (r : ℝ) (hr : r ∈ Ioc 0 t) : 0 < modelBallVolume κ (Module.finrank ℝ E) r :=
    (h.modelBallVolume_pos_and_eq_lintegral_of_ricci hdim hsub hRic hr).1
  have hm := h.antitoneOn_riemannianVolume_ball_div_modelBallVolume_of_ricci hdim hsub hRic
    ⟨hs0, hst⟩ ⟨ht, le_rfl⟩ hst
  have hle := (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (hpos s ⟨hs0, hst⟩)).ne')
    (.inl ENNReal.ofReal_ne_top)).1 hm
  rw [ENNReal.ofReal_div_of_pos (hpos t ⟨ht, le_rfl⟩)]
  simpa only [ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm] using hle

/-- **Relative volume comparison before the cut locus.** If the tangent ball of radius `t`
lies in a normal domain and radial Ricci curvature is nonnegative, shrinking the radius to `s`
retains at least the Euclidean fraction of its volume. -/
theorem ofReal_div_pow_mul_riemannianVolume_ball_le_of_ricci_nonneg
    (h : IsNormalDomain I M p U) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hsub : Metric.ball (0 : TangentSpace I p) t ⊆ U)
    (hRic : ∀ v ∈ Metric.ball (0 : TangentSpace I p) t, ∀ a ∈ Ioo (0 : ℝ) 1,
      0 ≤ (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (a • v))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v) v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (a • v) v)) :
    ENNReal.ofReal ((s / t) ^ Module.finrank ℝ E) * riemannianVolume I M (Metric.ball p t) ≤
      riemannianVolume I M (Metric.ball p s) := by
  by_cases hd : 0 < Module.finrank ℝ E
  · have hvol := h.ofReal_modelBallVolume_div_mul_riemannianVolume_ball_le_of_ricci hd
      hs.le hst hsub (κ := 0) (by simpa using hRic)
    have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simpa only [modelBallVolume_zero_curvature hd.ne', div_div_div_cancel_right₀ hn,
      ← div_pow] using hvol
  · simpa only [Nat.eq_zero_of_not_pos hd, pow_zero, ENNReal.ofReal_one, one_mul, div_one] using
      h.antitoneOn_riemannianVolume_ball_div_pow_of_ricci_nonneg hsub hRic
        ⟨hs, hst⟩ ⟨hs.trans_le hst, le_rfl⟩ hst

end TauCeti.Manifold.IsNormalDomain
