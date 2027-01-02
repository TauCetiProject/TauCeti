/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.SmoothInvariant
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Analysis.PDE.Yamabe.Bubble.ConformalSobolev
import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
import TauCeti.Analysis.PDE.Yamabe.Bubble.Stereographic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.MeasureTheory.Integral.AbsRpow

/-!
# The Yamabe invariants of the round sphere

Let `Sⁿ` be the unit sphere of a real inner product space of dimension `n + 1`, with its round
metric, and let `n > 2`. Write `aₙ = 4 (n - 1) / (n - 2)` (`TauCeti.Yamabe.conformalCoefficient`),
`pₙ = 2 n / (n - 2)` (`TauCeti.Yamabe.criticalExponent`) and
`Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)` (`TauCeti.Yamabe.sphereYamabeConstant`). This file proves the
sharp Sobolev inequality of the round sphere,

`Y(Sⁿ) (∫ |u| ^ pₙ) ^ (2 / pₙ) ≤ ∫ (aₙ ‖∇u‖² + n (n - 1) u²)`

for every `C¹` function `u` on `Sⁿ`
(`TauCeti.Yamabe.sphereYamabeConstant_mul_rpow_le_integral_sphere`). Since the round metric has
scalar curvature `n (n - 1)`, the right-hand side is the numerator of the Yamabe quotient, so the
constant functions minimize the Yamabe quotient of the round sphere, with value `Y(Sⁿ)`. Hence
the Yamabe invariant of the conformal class of the round metric, and the smooth Yamabe invariant
`σ(Sⁿ)`, both equal `Y(Sⁿ)`: the round metric attains Aubin's bound `σ(M) ≤ Y(Sⁿ)`.

The inequality is transported from the sharp Sobolev inequality for the conformal metric of a
bubble (`TauCeti.Yamabe.sphereYamabeConstant_mul_rpow_le_integral_bubble`) along an inverse
stereographic chart, which is an isometry from `U ^ (4 / (n - 2)) δ` onto the sphere minus a point,
for the bubble `U = U_{1,0}` (`TauCeti.Yamabe.inner_mfderiv_stereographic'_symm_smul_sub`).

## Main results

* `TauCeti.Yamabe.sphereYamabeConstant_mul_rpow_le_integral_sphere`: the sharp Sobolev inequality
  of the round sphere.
* `TauCeti.Yamabe.isMinOn_yamabeQuotient_one_sphere`: the constant function `1` minimizes the
  Yamabe quotient among nonzero `C¹` functions on the round sphere.
* `TauCeti.Yamabe.sInf_weakYamabeQuotient_sphere`: the Yamabe invariant of the round sphere is
  `Y(Sⁿ)`.
* `TauCeti.Yamabe.smoothYamabeInvariant_sphere`: the smooth Yamabe invariant of the sphere is
  `σ(Sⁿ) = Y(Sⁿ)`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Theorem 3.3.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976).
* G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. 110 (1976), 353–372.
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Module TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Yamabe

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)]

/-- The pull back of a function on the round sphere along a rescaled inverse stereographic chart
has, measured against the bubble, derivative controlled by the gradient of the function. -/
private theorem bubble_sq_mul_norm_fderiv_comp_le (hn : n ≠ 2) (v : sphere (0 : F) 1) {t : ℝ}
    (ht : 0 < t) (b : EuclideanSpace ℝ (Fin n)) {u : sphere (0 : F) 1 → ℝ}
    (hu : MDifferentiable (𝓡 n) 𝓘(ℝ) u) (x : EuclideanSpace ℝ (Fin n)) :
    bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ u ((stereographic' n v).symm ((2 / t) • (y - b)))) x‖ ^ 2 ≤
      bubble t b x ^ criticalExponent n *
        ‖mgradient (𝓡 n) u ((stereographic' n v).symm ((2 / t) • (x - b)))‖ ^ 2 := by
  set Ψ : EuclideanSpace ℝ (Fin n) → sphere (0 : F) 1 :=
    (stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)
  have hcomp : (fun y ↦ u ((stereographic' n v).symm ((2 / t) • (y - b)))) = u ∘ Ψ := rfl
  rw [hcomp]
  have hΨ : MDifferentiableAt (𝓡 n) (𝓡 n) Ψ x :=
    (mdifferentiableAt_atlas_symm (e := stereographic' n v) (Exists.intro v rfl)
      (x := (2 / t) • (x - b)) (by simp)).comp x
        (((differentiable_id.sub_const b).const_smul (2 / t)) x).mdifferentiableAt
  have hU := bubble_pos ht b x
  set s := bubble t b x ^ (2 / ((n : ℝ) - 2)) with hs_def
  have hs2 : s ^ 2 = bubble t b x ^ (4 / ((n : ℝ) - 2)) := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hU.le]
    ring_nf
  -- `Ψ` is conformal with factor `s`.
  have hnorm (a : EuclideanSpace ℝ (Fin n)) : ‖mfderiv (𝓡 n) (𝓡 n) Ψ x a‖ = s * ‖a‖ := by
    have h := inner_mfderiv_stereographic'_symm_smul_sub hn v ht b x a a
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← hs2, ← mul_pow] at h
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  have hd : ‖fderiv ℝ (u ∘ Ψ) x‖ ≤ ‖mgradient (𝓡 n) u (Ψ x)‖ * s := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    have heq : fderiv ℝ (u ∘ Ψ) x a =
        mvfderiv (𝓡 n) u (Ψ x) (mfderiv (𝓡 n) (𝓡 n) Ψ x a) := by
      have h := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (u ∘ Ψ) x a
      rw [mvfderiv_comp x (hu (Ψ x)) hΨ] at h
      exact h.symm
    rw [heq, norm_mgradient_eq_norm_mvfderiv, mul_assoc, ← hnorm]
    exact ContinuousLinearMap.le_opNorm _ _
  have hp : bubble t b x ^ 2 * bubble t b x ^ (4 / ((n : ℝ) - 2)) =
      bubble t b x ^ criticalExponent n := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hU, criticalExponent_def]
    have : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
    congr 1
    field_simp
    ring
  calc bubble t b x ^ 2 * ‖fderiv ℝ (u ∘ Ψ) x‖ ^ 2
      ≤ bubble t b x ^ 2 * (‖mgradient (𝓡 n) u (Ψ x)‖ * s) ^ 2 := by gcongr
    _ = bubble t b x ^ criticalExponent n * ‖mgradient (𝓡 n) u (Ψ x)‖ ^ 2 := by
        rw [mul_pow, hs2, ← hp]; ring


/-- The rescaled inverse stereographic chart `x ↦ σ⁻¹(2 x)` of the round sphere is smooth. -/
private theorem contMDiff_stereographic'_symm_two_smul (v : sphere (0 : F) 1) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ fun x : EuclideanSpace ℝ (Fin n) ↦
      (stereographic' n v).symm ((2 / (1 : ℝ)) • (x - 0)) := by
  have hσ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (stereographic' n v).symm (stereographic' n v).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Exists.intro v rfl))
  rw [stereographic'_target, contMDiffOn_univ] at hσ
  exact hσ.comp (contMDiff_iff_contDiff.2 ((contDiff_id.sub contDiff_const).const_smul _))

variable [FiniteDimensional ℝ F]

/-- A continuous function on the round sphere, read in the chart `x ↦ σ⁻¹(2 x)` and weighted by the
volume density `U_{1,0} ^ pₙ` of that chart, is integrable. -/
private theorem integrable_bubble_rpow_mul_comp_stereographic'_symm (hn : 2 < n)
    (v : sphere (0 : F) 1) {h : sphere (0 : F) 1 → ℝ} (hh : Continuous h) :
    Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ bubble 1 0 x ^ criticalExponent n *
      h ((stereographic' n v).symm ((2 / (1 : ℝ)) • (x - 0))) := by
  obtain ⟨M, hM⟩ := (isCompact_range hh.norm).bddAbove
  have hUp := integrable_bubble_rpow_criticalExponent
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (by rw [finrank_euclideanSpace_fin]; omega)
    (by rw [finrank_euclideanSpace_fin]; omega) one_pos 0
  rw [finrank_euclideanSpace_fin] at hUp
  refine (hUp.mul_const M).mono' ((((contDiff_bubble (m := 0) 1 0).continuous.rpow_const
    fun _ ↦ .inr (criticalExponent_pos hn).le).mul
      (hh.comp (contMDiff_stereographic'_symm_two_smul v).continuous)).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  have hU := Real.rpow_nonneg (bubble_pos one_pos 0 x).le (criticalExponent n)
  rw [norm_mul, Real.norm_of_nonneg hU]
  exact mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) hU

variable [MeasurableSpace F] [BorelSpace F]

/-- The **sharp Sobolev inequality of the round sphere**: in dimension `n > 2`, every `C¹` function
`u` on the round sphere `Sⁿ` satisfies
`Y(Sⁿ) (∫ |u| ^ pₙ) ^ (2 / pₙ) ≤ ∫ (aₙ ‖∇u‖² + n (n - 1) u²)`. -/
theorem sphereYamabeConstant_mul_rpow_le_integral_sphere (hn : 2 < n)
    {u : sphere (0 : F) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    sphereYamabeConstant n * (∫ y, |u y| ^ criticalExponent n
        ∂riemannianVolume (𝓡 n) (sphere (0 : F) 1)) ^ (2 / criticalExponent n) ≤
      ∫ y, (conformalCoefficient n * ‖mgradient (𝓡 n) u y‖ ^ 2 + n * (n - 1) * u y ^ 2)
        ∂riemannianVolume (𝓡 n) (sphere (0 : F) 1) := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Fact.out (p := finrank ℝ F = n + 1)]; omega)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : F)) (r := 1)).2 zero_le_one
  set σ := stereographic' n (⟨v, hv⟩ : sphere (0 : F) 1)
  -- Read everything in the stereographic chart `x ↦ σ⁻¹(2 x)`, where the round metric is
  -- `U ^ (4 / (n - 2))` times the Euclidean one, for the bubble `U = U_{1,0}`.
  have hf : ContDiff ℝ 1 fun y ↦ u (σ.symm ((2 / (1 : ℝ)) • (y - 0))) :=
    contMDiff_iff_contDiff.1
      (hu.comp ((contMDiff_stereographic'_symm_two_smul ⟨v, hv⟩).of_le (by simp)))
  obtain ⟨K, hK⟩ := (isCompact_range hu.continuous.abs).bddAbove
  have hpt (x : EuclideanSpace ℝ (Fin n)) := bubble_sq_mul_norm_fderiv_comp_le (by omega)
    (⟨v, hv⟩ : sphere (0 : F) 1) one_pos 0 (hu.mdifferentiable one_ne_zero) x
  have hdf : Integrable fun x ↦ bubble 1 0 x ^ 2 *
      ‖fderiv ℝ (fun y ↦ u (σ.symm ((2 / (1 : ℝ)) • (y - 0)))) x‖ ^ 2 := by
    refine (integrable_bubble_rpow_mul_comp_stereographic'_symm hn ⟨v, hv⟩
      (continuous_norm_sq_mgradient hu)).mono' ((((contDiff_bubble (m := 0) 1 0).continuous.pow
        2).mul ((hf.continuous_fderiv one_ne_zero).norm.pow 2)).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  have h := sphereYamabeConstant_mul_rpow_le_integral_bubble (E := EuclideanSpace ℝ (Fin n))
    (by rwa [finrank_euclideanSpace_fin]) one_pos 0 hf (K := K) (fun x ↦ hK ⟨_, rfl⟩) hdf
  rw [finrank_euclideanSpace_fin] at h
  rw [integral_riemannianVolume_sphere_eq_integral_bubble_rpow_smul (by omega) (by omega)
      ⟨v, hv⟩ one_pos 0,
    integral_riemannianVolume_sphere_eq_integral_bubble_rpow_smul (by omega) (by omega)
      ⟨v, hv⟩ one_pos 0]
  simp only [smul_eq_mul]
  have hc : (0 : ℝ) ≤ n * (n - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have ha := conformalCoefficient_nonneg n
  refine h.trans (integral_mono_of_nonneg (.of_forall fun x ↦ ?_)
    (integrable_bubble_rpow_mul_comp_stereographic'_symm hn ⟨v, hv⟩
      ((continuous_const.mul (continuous_norm_sq_mgradient hu)).add
        (continuous_const.mul (hu.continuous.pow 2)))) (.of_forall fun x ↦ ?_))
  · have := Real.rpow_nonneg (bubble_pos one_pos 0 x).le (criticalExponent n)
    dsimp only [Pi.zero_apply]
    positivity
  · have := mul_le_mul_of_nonneg_left (hpt x) ha
    dsimp only
    nlinarith

/-- On the round sphere of dimension `n > 2`, the Yamabe quotient of every nonzero `C¹` function is
at least `Y(Sⁿ)`. -/
theorem sphereYamabeConstant_le_yamabeQuotient_sphere (hn : 2 < n) {u : sphere (0 : F) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) (hu0 : u ≠ 0) :
    sphereYamabeConstant n ≤ yamabeQuotient (𝓡 n) u := by
  have hpos : 0 < (∫ y, |u y| ^ criticalExponent n ∂riemannianVolume (𝓡 n) (sphere (0 : F) 1)) ^
      (2 / criticalExponent n) := by
    have := integral_abs_rpow_pos (μ := riemannianVolume (𝓡 n) (sphere (0 : F) 1)) hu.continuous
      hu0 (criticalExponent_pos hn)
    positivity
  rw [yamabeQuotient_def, finrank_euclideanSpace_fin, le_div_iff₀ hpos]
  simpa only [scalarCurvature_sphere] using sphereYamabeConstant_mul_rpow_le_integral_sphere hn hu

/-- On the round sphere `Sⁿ`, the Yamabe quotient of the constant function `1` is `Y(Sⁿ)`. -/
theorem yamabeQuotient_one_sphere :
    yamabeQuotient (𝓡 n) (fun _ : sphere (0 : F) 1 ↦ (1 : ℝ)) = sphereYamabeConstant n := by
  rw [yamabeQuotient_one, finrank_euclideanSpace_fin]
  simp only [scalarCurvature_sphere, integral_const, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sphereYamabeConstant_def]
  have hV := roundSphereVolume_pos n
  rw [← riemannianTotalVolume_def, riemannianTotalVolume_sphere, sphereYamabeConstant_def,
    ← one_sub_two_div_criticalExponent hn, Real.rpow_sub hV, Real.rpow_one]
  have := Real.rpow_pos_of_pos hV (2 / criticalExponent n)
  field_simp

/-- On the round sphere of dimension `n > 2`, the constant function `1` minimizes the Yamabe
quotient among nonzero `C¹` functions. -/
theorem isMinOn_yamabeQuotient_one_sphere (hn : 2 < n) :
    IsMinOn (yamabeQuotient (𝓡 n))
      {u : sphere (0 : F) 1 → ℝ | ContMDiff (𝓡 n) 𝓘(ℝ) 1 u ∧ u ≠ 0} (fun _ ↦ 1) :=
  fun _ hu ↦ yamabeQuotient_one_sphere.trans_le
    (sphereYamabeConstant_le_yamabeQuotient_sphere hn hu.1 hu.2)

/-- The Yamabe invariant `Y(Sⁿ, [g_round])` of the round sphere of dimension `n > 2`, the infimum
of the weak Yamabe quotient over nonzero elements of `H¹(Sⁿ)`, is `Y(Sⁿ)`. -/
theorem sInf_weakYamabeQuotient_sphere (hn : 2 < n) :
    sInf (weakYamabeQuotient (𝓡 n) '' {w : SobolevH1 (𝓡 n) (sphere (0 : F) 1) | w ≠ 0}) =
      sphereYamabeConstant n := by
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Fact.out (p := finrank ℝ F = n + 1)]; omega)
  have hne : (fun _ : sphere (0 : F) 1 ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : F)) (r := 1)).2 zero_le_one
    exact Function.ne_iff.2 ⟨⟨v, hv⟩, one_ne_zero⟩
  rw [sInf_weakYamabeQuotient_eq_sInf_yamabeQuotient (by rwa [finrank_euclideanSpace_fin])]
  refine IsLeast.csInf_eq ⟨⟨_, ⟨contMDiff_const, hne⟩, yamabeQuotient_one_sphere⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact sphereYamabeConstant_le_yamabeQuotient_sphere hn (hu.1.of_le (by simp)) hu.2

/-- The smooth Yamabe invariant of the sphere of dimension `n > 2` is `σ(Sⁿ) = Y(Sⁿ)`: the round
metric attains Aubin's upper bound `σ(M) ≤ Y(Sⁿ)`. -/
theorem smoothYamabeInvariant_sphere (hn : 2 < n) :
    smoothYamabeInvariant (𝓡 n) (sphere (0 : F) 1) = sphereYamabeConstant n := by
  have hn' : 2 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  refine le_antisymm ?_ ?_
  · simpa only [finrank_euclideanSpace_fin] using smoothYamabeInvariant_le_sphereYamabeConstant
      (I := 𝓡 n) (M := sphere (0 : F) 1) hn'
  · let g := (sphereRoundMetric (E := F) (n := n)).ofLE (le_top (a := ∞))
    have h := sInf_weakYamabeQuotient_le_smoothYamabeInvariant hn' g
    rwa [sInf_weakYamabeQuotient_eq_of_riemannianIsometry
      (WithMetric.riemannianIsometryOfInner g fun x v w ↦ by
        rw [ContMDiffRiemannianMetric.ofLE_inner, inner_tangentSpace_sphere,
          sphereRoundMetric_inner]), sInf_weakYamabeQuotient_sphere hn] at h

end TauCeti.Yamabe
