/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.ArcLength.SpeedBound
import TauCeti.Geometry.Manifold.Riemannian.Prod.Length

/-!
# Intrinsic distance in a Riemannian product

The two projections decrease extended distance, and a slice with one coordinate fixed
preserves the distance of the other factor.
For continuous factor metrics, the squared product distance is the sum of the squared
factor distances, including across different path components.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal TauCeti Topology

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

/-- Projection to the first factor decreases intrinsic extended distance. -/
theorem riemannianEDist_fst_le_prod (p q : M × N) :
    riemannianEDist I p.1 q.1 ≤ riemannianEDist (I.prod J) p q := by
  have h (x : M × N) (v : TangentSpace (I.prod J) x) :
      ‖mfderiv (I.prod J) I Prod.fst x v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    simpa only [tangentSpaceProdEquiv_apply, mfderiv_fst_apply] using
      norm_tangentSpaceProdEquiv_fst_le x v
  simpa using riemannianEDist_le_mul (I := I.prod J) (J := I) contMDiff_fst one_ne_zero h p q

/-- Projection to the second factor decreases intrinsic extended distance. -/
theorem riemannianEDist_snd_le_prod (p q : M × N) :
    riemannianEDist J p.2 q.2 ≤ riemannianEDist (I.prod J) p q := by
  have h (x : M × N) (v : TangentSpace (I.prod J) x) :
      ‖mfderiv (I.prod J) J Prod.snd x v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    simpa only [tangentSpaceProdEquiv_apply, mfderiv_snd_apply] using
      norm_tangentSpaceProdEquiv_snd_le x v
  simpa using riemannianEDist_le_mul (I := I.prod J) (J := J) contMDiff_snd one_ne_zero h p q

/-- A slice with fixed second coordinate preserves the distance of the first factor. -/
@[simp]
theorem riemannianEDist_prod_same_right (x y : M) (z : N) :
    riemannianEDist (I.prod J) (x, z) (y, z) = riemannianEDist I x y := by
  apply le_antisymm _ (riemannianEDist_fst_le_prod (x, z) (y, z))
  have h (a : M) (v : TangentSpace I a) :
      ‖mfderiv I (I.prod J) (fun x : M ↦ (id x, z)) a v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    have hf : MDifferentiableAt I I id a := mdifferentiableAt_id
    have hg : MDifferentiableAt I J (fun _ : M ↦ z) a := mdifferentiableAt_const
    have hd : mfderiv I (I.prod J) (fun x : M ↦ (id x, z)) a v =
        (tangentSpaceProdEquiv (a, z)).symm (v, 0) := by
      rw [mfderiv_prodMk hf hg, mfderiv_id, mfderiv_const]
      exact (tangentSpaceProdEquiv_symm_apply (I := I) (J := J) (a, z) (v, 0)).symm
    rw [hd, norm_tangentSpaceProdEquiv_symm_mk_zero]
  simpa using riemannianEDist_le_mul (I := I) (J := I.prod J)
    (contMDiff_id.prodMk contMDiff_const) one_ne_zero h x y

/-- A slice with fixed first coordinate preserves the distance of the second factor. -/
@[simp]
theorem riemannianEDist_prod_same_left (x : M) (y z : N) :
    riemannianEDist (I.prod J) (x, y) (x, z) = riemannianEDist J y z := by
  apply le_antisymm _ (riemannianEDist_snd_le_prod (x, y) (x, z))
  have h (a : N) (v : TangentSpace J a) :
      ‖mfderiv J (I.prod J) (fun y : N ↦ (x, id y)) a v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    have hf : MDifferentiableAt J I (fun _ : N ↦ x) a := mdifferentiableAt_const
    have hg : MDifferentiableAt J J id a := mdifferentiableAt_id
    have hd : mfderiv J (I.prod J) (fun y : N ↦ (x, id y)) a v =
        (tangentSpaceProdEquiv (x, a)).symm (0, v) := by
      rw [mfderiv_prodMk hf hg, mfderiv_const, mfderiv_id]
      exact (tangentSpaceProdEquiv_symm_apply (I := I) (J := J) (x, a) (0, v)).symm
    rw [hd, norm_tangentSpaceProdEquiv_symm_zero_mk]
  simpa using riemannianEDist_le_mul (I := J) (J := I.prod J)
    (contMDiff_const.prodMk contMDiff_id) one_ne_zero h y z

/-- The product distance is bounded above by the sum of the two factor distances. -/
theorem riemannianEDist_prod_le_add (p q : M × N) :
    riemannianEDist (I.prod J) p q ≤ riemannianEDist I p.1 q.1 + riemannianEDist J p.2 q.2 := by
  have h := riemannianEDist_triangle (I := I.prod J) (x := p) (y := (q.1, p.2)) (z := q)
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simpa only [riemannianEDist_prod_same_right, riemannianEDist_prod_same_left] using h

section ProductMetric

variable {M N : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [PseudoEMetricSpace N] [ChartedSpace K N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]

/-- The maximum product distance is at most the intrinsic Riemannian product distance. -/
theorem edist_prod_le_riemannianEDist (x y : M × N) :
    edist x y ≤ riemannianEDist (I.prod J) x y := by
  rw [Prod.edist_eq, IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := J)]
  exact max_le (riemannianEDist_fst_le_prod x y) (riemannianEDist_snd_le_prod x y)

/-- The intrinsic Riemannian product distance is at most twice the maximum product distance. -/
theorem riemannianEDist_prod_le_two_mul_edist (x y : M × N) :
    riemannianEDist (I.prod J) x y ≤ 2 * edist x y := by
  refine (riemannianEDist_prod_le_add x y).trans ?_
  rw [← IsRiemannianManifold.out (I := I), ← IsRiemannianManifold.out (I := J), two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

end ProductMetric

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- The norm bound for product paths gives the lower bound by the sum of the factor squares. -/
private theorem riemannianEDist_prod_sq_ge (p q : M × N) :
    riemannianEDist I p.1 q.1 ^ 2 + riemannianEDist J p.2 q.2 ^ 2 ≤
      riemannianEDist (I.prod J) p q ^ 2 := by
  have hrpow (d : ℝ≥0∞) : (d ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = d := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
  rw [hrpow]
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h₀ h₁ hγ ↦ ?_
  rw [← hrpow (pathELength (I.prod J) γ 0 1)]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
  have hfst := contMDiff_fst.comp_contMDiffOn hγ
  have hsnd := contMDiff_snd.comp_contMDiffOn hγ
  have hd₁ := riemannianEDist_le_pathELength hfst (congrArg Prod.fst h₀)
    (congrArg Prod.fst h₁) zero_le_one
  have hd₂ := riemannianEDist_le_pathELength hsnd (congrArg Prod.snd h₀)
    (congrArg Prod.snd h₁) zero_le_one
  exact (add_le_add (pow_le_pow_left hd₁ 2) (pow_le_pow_left hd₂ 2)).trans
    (pathELength_prod_sq_ge hfst hsnd)

/-- Approximate factor length bounds give a product path with uniformly bounded speed. -/
private theorem riemannianEDist_prod_sq_le_of_lt (p q : M × N) {u v : ℝ}
    (hu : riemannianEDist I p.1 q.1 < ENNReal.ofReal u)
    (hv : riemannianEDist J p.2 q.2 < ENNReal.ofReal v) :
    riemannianEDist (I.prod J) p q ^ 2 ≤ ENNReal.ofReal (u ^ 2 + v ^ 2) := by
  obtain ⟨α, hα₀, hα₁, hα, hlenα⟩ := exists_lt_of_riemannianEDist_lt hu
  obtain ⟨β, hβ₀, hβ₁, hβ, hlenβ⟩ := exists_lt_of_riemannianEDist_lt hv
  obtain ⟨φ, -, hφ, hφmap, hφ₀, hφ₁, hspeedα⟩ :=
    exists_reparametrization_norm_curveVelocityWithin_le hα hlenα
  obtain ⟨ψ, -, hψ, hψmap, hψ₀, hψ₁, hspeedβ⟩ :=
    exists_reparametrization_norm_curveVelocityWithin_le hβ hlenβ
  have hα' := hα.comp (contMDiffOn_iff_contDiffOn.mpr hφ.contDiffOn) hφmap
  have hβ' := hβ.comp (contMDiffOn_iff_contDiffOn.mpr hψ.contDiffOn) hψmap
  let γ (t : ℝ) := (α (φ t), β (ψ t))
  have hγ : ContMDiffOn 𝓘(ℝ) (I.prod J) 1 γ (Icc 0 1) := hα'.prodMk hβ'
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖curveVelocityWithin (I.prod J) γ (Icc 0 1) t‖ ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact (norm_curveVelocityWithin_prod_sq (hα'.mdifferentiableOn one_ne_zero _ ht)
      (hβ'.mdifferentiableOn one_ne_zero _ ht)).le.trans
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hspeedα t ht) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hspeedβ t ht) 2))
  have hlen : pathELength (I.prod J) γ 0 1 ≤ ENNReal.ofReal (Real.sqrt (u ^ 2 + v ^ 2)) := by
    rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
    apply ENNReal.ofReal_le_ofReal
    have hcont := hγ.continuousOn_norm_curveVelocityWithin
      (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)).uniqueMDiffOn
    have hint := hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
      intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hspeed
  have hdist := riemannianEDist_le_pathELength hγ
    (show γ 0 = p by simp [γ, hφ₀, hψ₀, hα₀, hβ₀])
    (show γ 1 = q by simp [γ, hφ₁, hψ₁, hα₁, hβ₁]) zero_le_one
  exact (pow_le_pow_left (hdist.trans hlen) 2).trans_eq (by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (by positivity)])

/-- In the product Riemannian metric, the squared intrinsic extended distance is the sum of
the squared intrinsic extended distances in the factors. -/
theorem riemannianEDist_prod_sq (p q : M × N) :
    riemannianEDist (I.prod J) p q ^ 2 =
      riemannianEDist I p.1 q.1 ^ 2 + riemannianEDist J p.2 q.2 ^ 2 := by
  apply le_antisymm _ (riemannianEDist_prod_sq_ge p q)
  let d₁ := riemannianEDist I p.1 q.1
  let d₂ := riemannianEDist J p.2 q.2
  -- Use the local factor distances to isolate the infinite cases before converting to real values.
  change _ ≤ d₁ ^ 2 + d₂ ^ 2
  by_cases h₁ : d₁ = ⊤
  · simp [h₁]
  by_cases h₂ : d₂ = ⊤
  · simp [h₂]
  let f (ε : ℝ) := ENNReal.ofReal ((d₁.toReal + ε) ^ 2 + (d₂.toReal + ε) ^ 2)
  have hf : Continuous f :=
    ENNReal.continuous_ofReal.comp
      (((continuous_const.add continuous_id).pow 2).add
        ((continuous_const.add continuous_id).pow 2))
  have hzero : f 0 = d₁ ^ 2 + d₂ ^ 2 := by
    dsimp [f]
    rw [add_zero, add_zero, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
      ENNReal.ofReal_toReal h₁, ENNReal.ofReal_toReal h₂]
  rw [← hzero]
  refine ge_of_tendsto (hf.continuousAt.continuousWithinAt (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  have happrox (d : ℝ≥0∞) (hd : d ≠ ⊤) :
      d < ENNReal.ofReal (d.toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hd]
    exact ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) |>.mpr
      (lt_add_of_pos_right _ hε)
  exact riemannianEDist_prod_sq_le_of_lt p q (happrox d₁ h₁) (happrox d₂ h₂)

end TauCeti.Manifold
