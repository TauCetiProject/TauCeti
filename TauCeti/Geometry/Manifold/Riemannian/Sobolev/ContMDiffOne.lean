/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Resolvent
import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Once differentiable functions in the Riemannian Sobolev space

A continuously differentiable function on a closed smooth Riemannian manifold has an
`H¹` representative. Its Sobolev Dirichlet energy is bounded by its classical energy.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

attribute [local instance] instIsContinuousRiemannianBundleOfContMDiffInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "ν" => riemannianVolume I M

/-- The smooth shifted Laplacian `t - Δ` is onto the smooth functions when `t > 0`. -/
theorem exists_smooth_sub_laplaceBeltrami_eq {t : ℝ} (ht : 0 < t) (f : C^∞⟮I, M; ℝ⟯) :
    ∃ v : C^∞⟮I, M; ℝ⟯, ∀ x, t * v x - laplaceBeltrami I v x = f x := by
  let w := resolvent I M ht (toLp (ofSmooth f))
  have hw (φ : C^∞⟮I, M; ℝ⟯) : dirichletForm w (ofSmooth φ) +
      ∫ x, t * toLp w x * φ x ∂ν = ∫ x, f x * φ x ∂ν := by
    have h := dirichletForm_resolvent_add ht (toLp (ofSmooth f)) (ofSmooth φ)
    rw [inner_toLp_ofSmooth_right, inner_toLp_ofSmooth] at h
    simpa only [mul_assoc t, integral_const_mul] using h
  obtain ⟨v, _, hv⟩ := exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
    (V := fun _ ↦ t) contMDiff_const f.contMDiff hw
  exact ⟨v, fun x ↦ by linarith [hv x]⟩

omit [I.Boundaryless] [T2Space M] in
private theorem norm_toLp_continuousMap_sq (v : C(M, ℝ)) :
    ‖ContinuousMap.toLp 2 ν ℝ v‖ ^ 2 = ∫ x, v x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp only [conj_trivial, sq]

omit [I.Boundaryless] [T2Space M] in
private theorem integral_mul_le_norm_toLp (a b : C(M, ℝ)) :
    (∫ x, a x * b x ∂ν) ≤ ‖ContinuousMap.toLp 2 ν ℝ a‖ * ‖ContinuousMap.toLp 2 ν ℝ b‖ := by
  simpa only [ContinuousMap.inner_toLp, conj_trivial, mul_comm (b _)] using
    (real_inner_le_norm (ContinuousMap.toLp 2 ν ℝ a) (ContinuousMap.toLp 2 ν ℝ b))

omit [I.Boundaryless] [T2Space M] in
private theorem abs_integral_mul_le_norm_toLp (a b : C(M, ℝ)) :
    |∫ x, a x * b x ∂ν| ≤ ‖ContinuousMap.toLp 2 ν ℝ a‖ * ‖ContinuousMap.toLp 2 ν ℝ b‖ := by
  simpa only [ContinuousMap.inner_toLp, conj_trivial, mul_comm (b _)] using
    (abs_real_inner_le_norm (ContinuousMap.toLp 2 ν ℝ a) (ContinuousMap.toLp 2 ν ℝ b))

omit [I.Boundaryless] [T2Space M] in
private def pairingSmooth (u : C(M, ℝ)) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ where
  toFun v := ∫ x, u x * v x ∂ν
  map_add' v z := by
    simp only [ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    exact integral_add ((map_continuous u).mul (map_continuous v)).integrable_of_compactSpace
      ((map_continuous u).mul (map_continuous z)).integrable_of_compactSpace
  map_smul' c v := by
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (u _),
      integral_const_mul, RingHom.id_apply]

local notation "shift" =>
  ((LinearMap.id : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) - smoothLaplaceBeltrami I M)

private theorem gradPair_add_pairing (u : C(M, ℝ)) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (v : C^∞⟮I, M; ℝ⟯) :
    pairingSmooth u (shift v) =
      (∫ x, u x * v x ∂ν) +
        ∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ ∂ν := by
  simp only [pairingSmooth, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.id_apply, ContMDiffMap.coe_sub, Pi.sub_apply, smoothLaplaceBeltrami_apply, mul_sub]
  have huv : Integrable (fun x ↦ u x * v x) ν :=
    ((map_continuous u).mul (map_continuous v)).integrable_of_compactSpace
  have hΔ : Integrable (fun x ↦ u x * laplaceBeltrami I v x) ν := by
    have hEq : (fun x ↦ smoothLaplaceBeltrami I M v x) = laplaceBeltrami I v :=
      funext (smoothLaplaceBeltrami_apply v)
    have hcont : Continuous (laplaceBeltrami I v) :=
      hEq ▸ map_continuous (smoothLaplaceBeltrami I M v)
    exact ((map_continuous u).mul hcont).integrable_of_compactSpace
  rw [integral_sub huv hΔ]
  rw [integral_mul_laplaceBeltrami hu (HasCompactSupport.of_compactSpace _)
    (v.contMDiff.of_le (by simp)), sub_neg_eq_add]

private theorem abs_pairingSmooth_shift_le (u : C(M, ℝ))
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (v : C^∞⟮I, M; ℝ⟯) :
    |pairingSmooth u (shift v)| ≤
      Real.sqrt ((∫ x, u x ^ 2 ∂ν) + ∫ x, ‖mgradient I u x‖ ^ 2 ∂ν) * ‖ofSmooth v‖ := by
  have hv : ContMDiff I 𝓘(ℝ) 1 v := v.contMDiff.of_le (by simp)
  let gu : C(M, ℝ) := ⟨fun x ↦ ‖mgradient I u x‖, continuous_norm_mgradient hu⟩
  let gv : C(M, ℝ) := ⟨fun x ↦ ‖mgradient I v x‖, continuous_norm_mgradient hv⟩
  let A := ‖ContinuousMap.toLp 2 ν ℝ u‖
  let B := ‖ContinuousMap.toLp 2 ν ℝ gu‖
  let C := ‖ContinuousMap.toLp 2 ν ℝ (v : C(M, ℝ))‖
  let D := ‖ContinuousMap.toLp 2 ν ℝ gv‖
  have habs : |∫ x, ⟪mgradient I u x, mgradient I v x⟫_ℝ ∂ν| ≤ B * D := by
    refine abs_integral_le_integral_abs.trans ((integral_mono ?_ ?_ ?_).trans
      (integral_mul_le_norm_toLp gu gv))
    · exact (continuous_inner_mgradient hu hv).abs.integrable_of_compactSpace
    · exact ((map_continuous gu).mul (map_continuous gv)).integrable_of_compactSpace
    · exact fun _ ↦ abs_real_inner_le_norm _ _
  rw [gradPair_add_pairing u hu]
  refine (abs_add_le _ _).trans ((add_le_add (abs_integral_mul_le_norm_toLp u v) habs).trans ?_)
  have hABC : A ^ 2 + B ^ 2 = (∫ x, u x ^ 2 ∂ν) + ∫ x, ‖mgradient I u x‖ ^ 2 ∂ν := by
    change ‖ContinuousMap.toLp 2 ν ℝ u‖ ^ 2 + ‖ContinuousMap.toLp 2 ν ℝ gu‖ ^ 2 = _
    rw [norm_toLp_continuousMap_sq, norm_toLp_continuousMap_sq]
    rfl
  have hCD : ‖ofSmooth v‖ ^ 2 = C ^ 2 + D ^ 2 := by
    change _ = ‖ContinuousMap.toLp 2 ν ℝ (v : C(M, ℝ))‖ ^ 2 +
      ‖ContinuousMap.toLp 2 ν ℝ gv‖ ^ 2
    rw [norm_toLp_continuousMap_sq, norm_toLp_continuousMap_sq, norm_ofSmooth_sq]
    rfl
  rw [← hABC]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), hCD]
  nlinarith only [sq_nonneg (A * D - B * C)]

/-- A `C¹` function on a closed smooth Riemannian manifold represents an `H¹` element whose
Dirichlet form is bounded by the classical Dirichlet energy. -/
theorem exists_toLp_ae_eq_and_dirichletForm_le_of_contMDiffOne
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) :
    ∃ w : SobolevH1 I M, (toLp w =ᵐ[ν] u) ∧
      dirichletForm w w ≤ ∫ x, ‖mgradient I u x‖ ^ 2 ∂ν := by
  let uC : C(M, ℝ) := ⟨u, hu.continuous⟩
  let ℓ := (pairingSmooth uC).comp shift
  let K := Real.sqrt ((∫ x, u x ^ 2 ∂ν) + ∫ x, ‖mgradient I u x‖ ^ 2 ∂ν)
  have hℓ (v : C^∞⟮I, M; ℝ⟯) : ‖ℓ v‖ ≤ K * ‖ofSmooth v‖ :=
    abs_pairingSmooth_shift_le uC hu v
  let F := ℓ.extendOfNorm ofSmooth
  let w := (InnerProductSpace.toDual ℝ (SobolevH1 I M)).symm F
  have hpair (v : C^∞⟮I, M; ℝ⟯) : ⟪w, ofSmooth v⟫_ℝ = ℓ v := by
    change ⟪(InnerProductSpace.toDual ℝ (SobolevH1 I M)).symm F, ofSmooth v⟫_ℝ = _
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq denseRange_ofSmooth ⟨K, hℓ⟩ v
  have heq : toLp w = ContinuousMap.toLp 2 ν ℝ uC := by
    refine sub_eq_zero.mp ((ContMDiffMap.denseRange_toLp (I := I) ν ℝ).eq_zero_of_inner_left ℝ ?_)
    intro f
    obtain ⟨v, hv⟩ := exists_smooth_sub_laplaceBeltrami_eq one_pos f
    have hv' (x : M) : v x - laplaceBeltrami I v x = f x := by simpa only [one_mul] using hv x
    have hh := hpair v
    rw [inner_ofSmooth_right] at hh
    change (∫ x, toLp w x * (v x - laplaceBeltrami I v x) ∂ν) =
      pairingSmooth uC (shift v) at hh
    simp only [pairingSmooth, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.id_apply, ContMDiffMap.coe_sub, Pi.sub_apply, smoothLaplaceBeltrami_apply] at hh
    simp only [hv'] at hh
    rw [inner_sub_left, L2.inner_toLp_continuousMap, ContinuousMap.inner_toLp]
    simpa only [sub_eq_zero, conj_trivial, ContinuousMap.coe_ofClass, mul_comm (f _)] using hh
  have hval : toLp w =ᵐ[ν] u := by
    rw [heq]
    exact ContinuousMap.coeFn_toLp ν uC
  refine ⟨w, hval, ?_⟩
  have hnorm : ‖w‖ ≤ K := by
    change ‖(InnerProductSpace.toDual ℝ (SobolevH1 I M)).symm F‖ ≤ K
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
      LinearMap.norm_extendOfNorm_apply_le denseRange_ofSmooth K hℓ x
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  change ‖w‖ ^ 2 ≤ Real.sqrt ((∫ x, u x ^ 2 ∂ν) + ∫ x, ‖mgradient I u x‖ ^ 2 ∂ν) ^ 2 at hsq
  rw [norm_sq_eq_dirichletForm_add, heq, norm_toLp_continuousMap_sq,
    Real.sq_sqrt (by positivity)] at hsq
  change dirichletForm w w + (∫ x, u x ^ 2 ∂ν) ≤
    (∫ x, u x ^ 2 ∂ν) + ∫ x, ‖mgradient I u x‖ ^ 2 ∂ν at hsq
  linarith


end TauCeti.Manifold.SobolevH1
