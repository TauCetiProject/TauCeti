/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.Link
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Euclidean
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Cone.AmbientTest
import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.Integrability

/-!
# Ambient stability of a cone over a closed spherical link

The ambient stability and strict weighted stability inequalities are equivalent to
nonnegativity and positivity of the lowest link Rayleigh value plus the Hardy constant.
The tests are compactly supported smooth functions on the whole ambient space.

## References

* O. Chodosh, *Introduction to minimal surfaces*, Proposition 26.1, for the Hardy–Rayleigh
  threshold of a regular cone.
* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, §§1.1–1.5, for strict stability and the inverse-square weight.
* L. Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §4.12, for the cone coercivity comparison.
-/

public section

open Bundle CovariantDerivative MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti.Manifold.Cone

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [SecondCountableTopology M] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ} [Fact (finrank ℝ F = n + 1)]

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))
local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- The Euclidean radial weight on the ambient space. -/
def ambientRadialWeight : C(F, ℝ≥0) := ⟨fun x ↦ ‖x‖₊, continuous_nnNorm⟩

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The radial weight evaluates to the nonnegative Euclidean norm. -/
@[simp]
theorem ambientRadialWeight_apply (x : F) : ambientRadialWeight x = ‖x‖₊ := (rfl)

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [SecondCountableTopology M] [FiniteDimensional ℝ F] in
/-- The ambient norm at a point of the parametrized cone equals the positive radius. -/
theorem ambientRadialWeight_parametrization (f : M → sphere (0 : F) 1)
    (p : radiusDomain × M) :
    (ambientRadialWeight (parametrization (incl ∘ f) p) : ℝ) = p.1 := by
  rw [ambientRadialWeight_apply, coe_nnNorm]
  rw [parametrization_def, norm_smul, Real.norm_eq_abs, abs_of_pos (coe_radiusDomain_pos p.1)]
  simp only [Function.comp_apply, norm_eq_of_mem_sphere, mul_one]

variable [I.Boundaryless] [T2Space M] [Nonempty M]

/-- A regular cone is stable precisely when the least link Jacobi Rayleigh value plus the
Hardy constant is nonnegative. Strict stability with the ambient norm as weight is equivalent
to positivity of the same threshold. -/
theorem exists_ambientStable_iff_linkRayleigh
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : SmoothEmbedding I (𝓡 n) ∞ M (sphere (0 : F) 1))
    {m : ℕ} (hd : finrank ℝ E = m + 2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let ν := riemannianVolume I M
    let μ := riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)
    let χ := parametrization (incl ∘ f)
    ∃ lam : ℝ,
      IsLeast {q : ℝ | ∃ (v : M → ℝ), ContMDiff I 𝓘(ℝ) 1 v ∧
        0 < (∫ x, v x ^ 2 ∂ν) ∧
        (∫ x, ‖mgradient I v x‖ ^ 2 - V x * v x ^ 2 ∂ν) / (∫ x, v x ^ 2 ∂ν) = q} lam ∧
      (IsAmbientStable (I := 𝓘(ℝ).prod I) ∇₀ χ μ ↔ 0 ≤ lam + ((m + 1 : ℝ) / 2) ^ 2) ∧
      (IsAmbientStrictlyStable (I := 𝓘(ℝ).prod I) ∇₀ χ μ ambientRadialWeight ↔
        0 < lam + ((m + 1 : ℝ) / 2) ^ 2) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  intro V ν μ χ
  have hf := f.contMDiff
  have hinj := f.isImmersion.mfderiv_injective (by simp)
  have hV : Continuous V := (contMDiff_linkSecondFundamentalFormNormSq hf hinj).continuous
  obtain ⟨lam, hlink, _, _, hopt⟩ := exists_isGreatest_coneJacobi_lowerBound g hf hinj hd
  let T := lam + ((m + 1 : ℝ) / 2) ^ 2
  let G (ζ : F → ℝ) := fun p ↦ ‖mgradient (𝓘(ℝ).prod I) (ζ ∘ χ) p‖ ^ 2
  let K (ζ : F → ℝ) := fun p ↦ immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I) ∇₀ χ p *
    ζ (χ p) ^ 2
  let W (ζ : F → ℝ) := fun p : radiusDomain × M ↦ ((p.1 : ℝ) ^ 2)⁻¹ * ζ (χ p) ^ 2
  have hcomp (ζ : F → ℝ) : ζ ∘ χ = fun p : radiusDomain × M ↦ ζ (p.1.val • (f p.2 : F)) := by
    funext p
    simp only [Function.comp_apply, χ, parametrization_def]
  have hfinite (ζ : F → ℝ) (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) :
      Integrable (G ζ) μ ∧ Integrable (K ζ) μ ∧ Integrable (W ζ) μ := by
    let u : ℝ × M → ℝ := fun p ↦ ζ (p.1 • (f p.2 : F))
    have hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u :=
      hζ.contMDiff.comp (contMDiff_fst.smul
        ((contMDiff_coe_sphere.comp (hf.of_le (by simp))).comp contMDiff_snd))
    have huc : HasCompactSupport u :=
      hasCompactSupport_ambientTest (fun x ↦ mem_sphere_zero_iff_norm.1 (f x).property) hc
    simpa only [G, K, W, u, hcomp, χ, μ, Function.comp_apply, parametrization_def] using
      integrable_coneJacobiComponents_of_hasCompactSupport g (hf.of_le (by simp)) hu huc hd hV
  let SmoothTest := C^∞⟮𝓘(ℝ, F), F; 𝓘(ℝ), ℝ⟯
  have hC1 (ζ : SmoothTest) : ContDiff ℝ 1 ζ := (ζ.contMDiff.of_le (by simp)).contDiff
  have hset (c : ℝ) : (∀ ζ : SmoothTest, HasCompactSupport ζ →
      c * (∫ x, W ζ x ∂μ) ≤ (∫ x, G ζ x ∂μ) - ∫ x, K ζ x ∂μ) ↔
      ∀ ζ : SmoothTest, HasCompactSupport ζ →
        c * (∫ x, W ζ x ∂μ) ≤ ∫ x, G ζ x - K ζ x ∂μ := by
    refine forall_congr' fun ζ ↦ imp_congr_right fun hz ↦ ?_
    obtain ⟨hg, hk, _⟩ := hfinite ζ (hC1 ζ) hz
    rw [integral_sub hg hk]
  have hopt' : IsGreatest {c : ℝ | ∀ ζ : SmoothTest, HasCompactSupport ζ →
      c * (∫ x, W ζ x ∂μ) ≤ (∫ x, G ζ x ∂μ) - ∫ x, K ζ x ∂μ} T := by
    have hb := hopt f.isSmoothEmbedding
    refine ⟨(hset T).2 ?_, fun b hb' ↦ hb.2 ?_⟩
    · simpa only [Set.mem_ofPred_eq, T, G, K, W, hcomp, χ, μ, Function.comp_apply,
        parametrization_def]
        using hb.1
    · have hc := (hset b).1 hb'
      simpa only [Set.mem_ofPred_eq, G, K, W, hcomp, χ, μ, Function.comp_apply, parametrization_def]
        using hc
  have hW0 (ζ : F → ℝ) : 0 ≤ ∫ x, W ζ x ∂μ := integral_nonneg fun x ↦ by positivity
  have hG0 (ζ : F → ℝ) : 0 ≤ ∫ x, G ζ x ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hStable :
      IsAmbientStable (I := 𝓘(ℝ).prod I) ∇₀ χ μ ↔
        ∀ ζ : SmoothTest, HasCompactSupport ζ → (∫ x, K ζ x ∂μ) ≤ ∫ x, G ζ x ∂μ := by
    rw [isAmbientStable_def ∇₀]
    refine forall_congr' fun ζ ↦ imp_congr_right fun hz ↦ ?_
    obtain ⟨_, hk, _⟩ := hfinite ζ (hC1 ζ) hz
    rw [coe_ambientTestSecondFundamentalEnergy_eq_integral ∇₀ hk,
      ambientTestDirichletSubRicci_euclidean, EReal.coe_le_coe_iff]
  refine ⟨lam, hlink, hStable.trans ?_, ?_⟩
  · constructor
    · intro hs
      apply hopt'.2
      intro ζ hz
      simpa only [zero_mul, sub_nonneg] using hs ζ hz
    · intro ht ζ hz
      exact sub_nonneg.mp ((mul_nonneg ht (hW0 ζ)).trans (hopt'.1 ζ hz))
  · have hStrict :
        IsAmbientStrictlyStable (I := 𝓘(ℝ).prod I) ∇₀ χ μ ambientRadialWeight ↔
          ∃ d : ℝ≥0, 0 < d ∧ ∀ ζ : SmoothTest, HasCompactSupport ζ →
            (d : ℝ) * ((∫ x, G ζ x ∂μ) + ∫ x, W ζ x ∂μ) ≤
              (∫ x, G ζ x ∂μ) - ∫ x, K ζ x ∂μ := by
      rw [isAmbientStrictlyStable_def ∇₀]
      refine exists_congr fun d ↦ ?_
      rw [isAmbientStrictlyStableWith_def ∇₀]
      refine and_congr_right fun _ ↦ ?_
      refine forall_congr' fun ζ ↦ imp_congr_right fun hz ↦ ?_
      obtain ⟨hg, hk, hw⟩ := hfinite ζ (hC1 ζ) hz
      have hWt (x : radiusDomain × M) : (ambientRadialWeight (χ x) : ℝ) = x.1 :=
        ambientRadialWeight_parametrization f x
      have hWp (x : radiusDomain × M) : 0 < ambientRadialWeight (χ x) := by
        exact_mod_cast (hWt x ▸ coe_radiusDomain_pos x.1)
      have hw' : Integrable (fun x ↦
          ((ambientRadialWeight (χ x) : ℝ) ^ 2)⁻¹ * ζ (χ x) ^ 2) μ := by
        simpa only [hWt, W] using hw
      simpa only [hWt, W] using
        ambientTest_strictStability_inequality_iff_integral d hWp hg hk hw'
    rw [hStrict]
    constructor
    · rintro ⟨d, hd, h⟩
      have hdt : (d : ℝ) ≤ T := hopt'.2 fun ζ hz ↦
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hG0 ζ)) d.coe_nonneg).trans (h ζ hz)
      have hd' : 0 < (d : ℝ) := hd
      exact hd'.trans_le hdt
    · intro hT
      obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
      let C := max 0 C₀
      let L := 1 + (C + 1) / T
      have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) hT.le)
      let d : ℝ≥0 := ⟨L⁻¹, (inv_pos.mpr hL).le⟩
      refine ⟨d, inv_pos.mpr hL, fun ζ hz ↦ ?_⟩
      obtain ⟨_, hk, hw⟩ := hfinite ζ (hC1 ζ) hz
      have hK : (∫ x, K ζ x ∂μ) ≤ C * ∫ x, W ζ x ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hk (hw.const_mul C) fun x ↦ ?_
        -- Unfold the local curvature energy and cone map before rewriting the curvature norm.
        change immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I) ∇₀
          (parametrization (incl ∘ f)) x * ζ (χ x) ^ 2 ≤ _
        rw [immersionSecondFundamentalFormNormSq_parametrization_sphere g x
          ((hf x.2).of_le (by simp)), inv_pow]
        have hVx : V x.2 ≤ C := (le_abs_self _).trans
          ((hC₀ x.2 (mem_univ _)).trans (le_max_right _ _))
        have h := mul_le_mul_of_nonneg_right hVx
          (mul_nonneg (inv_nonneg.mpr (sq_nonneg (x.1 : ℝ))) (sq_nonneg (ζ (χ x))))
        simpa only [W, mul_assoc, mul_left_comm] using h
      have hwQ := hopt'.1 ζ hz
      have hW : (∫ x, W ζ x ∂μ) ≤ ((∫ x, G ζ x ∂μ) - ∫ x, K ζ x ∂μ) / T :=
        (le_div_iff₀ hT).2 (by simpa only [mul_comm] using hwQ)
      have hD : (∫ x, G ζ x ∂μ) + ∫ x, W ζ x ∂μ ≤
          L * ((∫ x, G ζ x ∂μ) - ∫ x, K ζ x ∂μ) := by
        let A := ∫ x, G ζ x ∂μ
        let B := ∫ x, K ζ x ∂μ
        let D := ∫ x, W ζ x ∂μ
        -- Use the three real integrals and expand the chosen coercivity factor.
        change A + D ≤ (1 + (C + 1) / T) * (A - B)
        have hC : 0 ≤ C + 1 := by positivity
        calc
          A + D = (A - B) + (B + D) := by ring
          _ ≤ (A - B) + (C * D + D) := add_le_add le_rfl (add_le_add hK le_rfl)
          _ = (A - B) + (C + 1) * D := by ring
          _ ≤ (A - B) + (C + 1) * ((A - B) / T) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hW hC)
          _ = (1 + (C + 1) / T) * (A - B) := by ring
      exact (inv_mul_le_iff₀ hL).2 hD

end TauCeti.Manifold.Cone
