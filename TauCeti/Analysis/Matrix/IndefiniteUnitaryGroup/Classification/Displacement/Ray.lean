/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.TranslationLength
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.GeodesicRay
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The displacement along geodesic rays of the unit ball

Let `γ ∈ PU(1, q)`, over `ℝ` or `ℂ`, fix a point `b` of the unit sphere. Along every geodesic ray of
the ball ending at `b`, the displacement `d(γ • x, x)` tends to the translation length of `γ`. For a
parabolic element the limit is `0`, although the displacement is positive everywhere.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.tendsto_dist_smul_of_isometry`: the limit of the
  displacement along a geodesic ray.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsParabolic.tendsto_dist_smul_of_isometry`: the
  case of a parabolic element.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Filter Metric MulAction Real Set Topology
open scoped NNReal

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {b : sphere (0 : EuclideanSpace 𝕜 q) 1}

/-- The displacement of an element fixing `b`, along the radial line ending at `b`, tends to its
translation length. -/
theorem tendsto_dist_smul_radialLine (h : γ • b = b) :
    Tendsto (fun s ↦ dist (γ • HyperbolicBall.radialLine b s) (HyperbolicBall.radialLine b s))
      atTop (𝓝 (translationLength (HyperbolicBall 𝕜 q) γ)) := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
  have hg := mem_fixedBy_sphere_mk.1 h
  have hb : ‖(b : EuclideanSpace 𝕜 q)‖ = 1 := norm_eq_of_mem_sphere b
  have hr : Tendsto (fun s : ℝ ↦ tanh (s / √2)) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_tanh_atTop.comp
      (tendsto_id.atTop_div_const (by positivity)), .of_forall fun _ ↦ tanh_lt_one _⟩
  rw [translationLength_mk_of_ballMap_eq_self hb.le hg]
  refine ((tendsto_ballDist_ballMap_smul g.property hb hg).comp hr).congr fun s ↦ ?_
  rw [dist_comm, HyperbolicBall.dist_def, HyperbolicBall.toBall_smul, coe_mk_smul_ball,
    HyperbolicBall.coe_toBall_radialLine, Function.comp_apply]

/-- **The displacement along a geodesic ray ending at a fixed point**: if `γ` fixes the point `b` of
the unit sphere, its displacement along every geodesic ray tending to `b` tends to its translation
length. -/
theorem tendsto_dist_smul_of_isometry (h : γ • b = b) {σ : ℝ≥0 → HyperbolicBall 𝕜 q}
    (hσ : Isometry σ)
    (hlim : Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 b)) :
    Tendsto (fun s ↦ dist (γ • σ s) (σ s)) atTop
      (𝓝 (translationLength (HyperbolicBall 𝕜 q) γ)) := by
  obtain ⟨g, v, rfl, hg⟩ := HyperbolicBall.exists_eq_smul_radialLine hσ hlim
  have hv : (g⁻¹ * γ * g⁻¹⁻¹) • v = v := by
    rw [inv_inv, mul_smul, mul_smul, h, inv_smul_smul]
  rw [← translationLength_conj (HyperbolicBall 𝕜 q) g⁻¹ γ]
  refine ((tendsto_dist_smul_radialLine hv).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr fun s ↦ ?_
  rw [Function.comp_apply, hg, ← dist_smul g, inv_inv, mul_smul, mul_smul, smul_inv_smul, id_eq]

/-- **The displacement of a parabolic element tends to zero** along every geodesic ray ending at its
fixed point. -/
theorem IsParabolic.tendsto_dist_smul_of_isometry (hγ : IsParabolic γ) (h : γ • b = b)
    {σ : ℝ≥0 → HyperbolicBall 𝕜 q} (hσ : Isometry σ)
    (hlim : Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 b)) :
    Tendsto (fun s ↦ dist (γ • σ s) (σ s)) atTop (𝓝 0) :=
  hγ.translationLength_eq_zero ▸
    ProjectiveIndefiniteUnitaryGroup.tendsto_dist_smul_of_isometry h hσ hlim

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
