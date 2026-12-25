/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Surgery.Conformal.Profile
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Conformal curvature comparison on a surgery neck

The flat neck profile is used to estimate the scalar and sectional curvatures of
the rescaled metric. The estimate is pointwise and uses the germ of the height function.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Real
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.Manifold

universe uE uH uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

omit [T2Space M] in
private theorem neckProfile_jets
    {F s : M → ℝ} {x : M} {C q ε : ℝ}
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hs : ContMDiffAt I 𝓘(ℝ) 2 s x)
    (heq : F =ᶠ[𝓝 x] neckConformalProfile C q ε ∘ s) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let p := deriv (neckConformalProfile C q ε) (s x)
    let t := deriv (deriv (neckConformalProfile C q ε)) (s x)
    (∀ v w : TangentSpace I x, hessian I (-F) x v w =
      -(p * hessian I s x v w + t * mvfderiv I s x v * mvfderiv I s x w)) ∧
    laplaceBeltrami I (-F) x = -(p * laplaceBeltrami I s x + t * ‖mgradient I s x‖ ^ 2) ∧
    (∀ v : TangentSpace I x, mvfderiv I (-F) x v = -(p * mvfderiv I s x v)) ∧
    ‖mgradient I (-F) x‖ ^ 2 = p ^ 2 * ‖mgradient I s x‖ ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  let φ := neckConformalProfile C q ε
  have hφ : ContDiff ℝ 2 (-φ) := (contDiff_neckConformalProfile C q ε).neg.of_le (by simp)
  have hn : (-F) =ᶠ[𝓝 x] (-φ) ∘ s := heq.mono fun _ hy ↦ congrArg Neg.neg hy
  have hFn : ContMDiffAt I 𝓘(ℝ) 2 (-F) x :=
    (hF.neg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) x
  have hdφ : DifferentiableAt ℝ (-φ) (s x) := hφ.contDiffAt.differentiableAt (by norm_num)
  have hds := hs.mdifferentiableAt (by norm_num)
  have hderiv : deriv (-φ) = -deriv φ := funext fun _ ↦ deriv.neg
  have hgrad : mgradient I (-F) x = (-deriv φ (s x)) • mgradient I s x := by
    have hlocal : mgradient I (-F) x = mgradient I ((-φ) ∘ s) x := by
      rw [mgradient_def, mgradient_def, hn.mvfderiv_eq]
    rw [hlocal, mgradient_comp_deriv hdφ hds, deriv.neg]
  have hG (v : TangentSpace I x) :
      mvfderiv I (-F) x v = -(deriv φ (s x) * mvfderiv I s x v) := by
    rw [← inner_mgradient, hgrad, real_inner_smul_left, inner_mgradient, neg_mul]
  refine ⟨fun v w ↦ ?_, ?_, hG, ?_⟩
  · rw [← I.hessianForm_apply, I.hessianForm_congr_of_eventuallyEq
      (mdifferentiableAt_mgradient hFn) hn, I.hessianForm_apply, hessian_comp hφ.contDiffAt hs,
      hderiv, Pi.neg_apply, deriv.neg]
    ring
  · rw [laplaceBeltrami_congr_of_eventuallyEq I hFn hn,
      laplaceBeltrami_comp_of_contMDiffAt hφ.contDiffAt hs, hderiv, Pi.neg_apply, deriv.neg]
    ring
  · rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]

private theorem neck_sectionalBounds {f p t k κ d H G : ℝ}
    (hf : 0 ≤ f) (hp : 0 ≤ p) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hH : -2 * k ≤ H) (hG : G ≤ 2) (hκ : -k ≤ κ)
    (hgap : d ≤ 1 / 2 → 1 / 8 ≤ κ)
    (herr : 2 * k * p + 2 * p ^ 2 ≤ t / 4)
    (hsmall : 2 * k * p + 2 * p ^ 2 < 1 / 8) (hamp : 2 * k * f ≤ t / 4) :
    let R := exp (2 * f) * (κ + p * H + t * d + p ^ 2 * d - p ^ 2 * G)
    min 0 κ ≤ R ∧ (0 < κ → 0 < R) ∧ (k < t / 4 → 0 < R) := by
  let A := κ + p * H + t * d + p ^ 2 * d - p ^ 2 * G
  have he := exp_pos (2 * f)
  have hPH := mul_le_mul_of_nonneg_left hH hp
  have hPG := mul_le_mul_of_nonneg_left hG (sq_nonneg p)
  have hpd := mul_nonneg (sq_nonneg p) hd
  by_cases h : d ≤ 1 / 2
  · have hA : 0 < A := by
      dsimp only [A]
      nlinarith only [hgap h, hsmall, hPH, hPG, hpd, mul_nonneg ht hd]
    have hR := mul_pos he hA
    exact ⟨(min_le_left _ _).trans hR.le, fun _ ↦ hR, fun _ ↦ hR⟩
  · have hA : κ + t / 4 ≤ A := by
      dsimp only [A]
      have htd := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) ht
      nlinarith only [herr, hPH, hPG, hpd, htd]
    refine ⟨?_, fun hk ↦ mul_pos he (by linarith only [hA, hk, ht]), ?_⟩
    · by_cases hk : 0 ≤ κ
      · rw [min_eq_left hk]
        exact mul_nonneg he.le (by linarith only [hA, hk, ht])
      · have hk0 : 0 ≤ -κ := neg_nonneg.mpr (le_of_not_ge hk)
        have hExp := Real.add_one_le_exp (-2 * f)
        have hε := mul_le_mul_of_nonneg_right (by linarith only [hκ] : -κ ≤ k) hf
        have hProd := mul_le_mul_of_nonneg_left
          (by linarith only [hExp] : 1 - exp (-2 * f) ≤ 2 * f) hk0
        have hx : κ * exp (-2 * f) ≤ A := by
          nlinarith only [hA, hamp, hε, hProd]
        rw [min_eq_right (le_of_not_ge hk)]
        calc
          κ = exp (2 * f) * (κ * exp (-2 * f)) := by
            rw [mul_left_comm]
            simp [← Real.exp_add, neg_mul]
          _ ≤ exp (2 * f) * A := mul_le_mul_of_nonneg_left hx he.le
    · intro hk
      exact mul_pos he (by linarith only [hκ, hA, hk])

private theorem neck_scalar_ge {f p t k R L G : ℝ}
    (hf : 0 ≤ f) (hp : 0 ≤ p) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (hL : -k ≤ L) (hG₀ : 1 / 2 ≤ G) (hG₁ : G ≤ 2)
    (herr : 2 * k * p + 2 * p ^ 2 ≤ t / 4) :
    R ≤ exp (2 * f) * (R + 4 * (p * L + t * G) - 2 * (p ^ 2 * G)) := by
  have hPL := mul_le_mul_of_nonneg_left hL hp
  have hTG := mul_le_mul_of_nonneg_left hG₀ ht
  have hPG := mul_le_mul_of_nonneg_left hG₁ (sq_nonneg p)
  have hA : R ≤ R + 4 * (p * L + t * G) - 2 * (p ^ 2 * G) := by
    nlinarith only [hPL, hTG, hPG, herr, ht]
  calc
    R ≤ exp (2 * f) * R := by
      exact le_mul_of_one_le_left hR (Real.one_le_exp_iff.mpr (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (exp_pos _).le

variable {F s : M → ℝ} {x : M} {C q ε : ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem contMDiff_exp_neg_two (hF : ContMDiff I 𝓘(ℝ) ∞ F) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ exp (2 * (-F) y)) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hF.neg)

private theorem neck_scalarCurvature_le_rescale
    (hfin : Module.finrank ℝ E = 3)
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hs : ContMDiffAt I 𝓘(ℝ) 2 s x)
    (heq : F =ᶠ[𝓝 x] neckConformalProfile C q ε ∘ s) {k : ℝ}
    (hf : 0 ≤ neckConformalProfile C q ε (s x))
    (hp : 0 ≤ deriv (neckConformalProfile C q ε) (s x))
    (ht : 0 ≤ deriv (deriv (neckConformalProfile C q ε)) (s x))
    (herr : 2 * k * deriv (neckConformalProfile C q ε) (s x) +
      2 * deriv (neckConformalProfile C q ε) (s x) ^ 2 ≤
      deriv (deriv (neckConformalProfile C q ε)) (s x) / 4)
    (hR : 0 ≤ g.scalarCurvature x)
    (hgeom :
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      (-k : ℝ) ≤ laplaceBeltrami I s x ∧ 1 / 2 ≤ ‖mgradient I s x‖ ^ 2 ∧
        ‖mgradient I s x‖ ^ 2 ≤ 2) :
    g.scalarCurvature x ≤
      (g.rescale (fun y ↦ exp (2 * (-F) y))
        (contMDiff_exp_neg_two hF) (fun _ ↦ exp_pos _)).scalarCurvature x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨_, hL, _, hG⟩ := g.neckProfile_jets hF hs heq
  obtain ⟨hL₀, hG₀, hG₁⟩ := hgeom
  rw [g.scalarCurvature_rescale _ _ (fun _ ↦ rfl), hfin, hL, hG, Pi.neg_apply, mul_neg,
    ← Real.exp_neg]
  have hvalue := heq.self_of_nhds
  rw [hvalue]
  simp only [Function.comp_apply, neg_neg]
  have h := neck_scalar_ge hf hp ht hR hL₀ hG₀ hG₁ herr
  convert h using 1
  ring

private theorem neck_sectionalCurvature_rescale
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hs : ContMDiffAt I 𝓘(ℝ) 2 s x)
    (heq : F =ᶠ[𝓝 x] neckConformalProfile C q ε ∘ s)
    (u v : TangentSpace I x)
    (huv : letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      Orthonormal ℝ ![u, v]) :
    let g' := g.rescale (fun y ↦ exp (2 * (-F) y))
      (contMDiff_exp_neg_two hF) (fun _ ↦ exp_pos _)
    let κ' := letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g'.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let κ := (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v
    let f := neckConformalProfile C q ε (s x)
    let p := deriv (neckConformalProfile C q ε) (s x)
    let t := deriv (deriv (neckConformalProfile C q ε)) (s x)
    let H := hessian I s x u u + hessian I s x v v
    let d := mvfderiv I s x u ^ 2 + mvfderiv I s x v ^ 2
    κ' = exp (2 * f) * (κ + p * H + t * d + p ^ 2 * d - p ^ 2 * ‖mgradient I s x‖ ^ 2) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hHess, _, hd, hG⟩ := g.neckProfile_jets hF hs heq
  dsimp only
  rw [g.sectionalCurvature_leviCivitaConnection_rescale_of_orthonormal _ _
    (fun _ ↦ rfl) x u v huv, hHess, hHess, hd, hd, hG, Pi.neg_apply, mul_neg, ← Real.exp_neg]
  rw [heq.self_of_nhds, neg_neg, Function.comp_apply]
  ring

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open TauCeti.Manifold Bundle.ContMDiffRiemannianMetric

universe uE uH uM

/-- For positive `K`, `q ≥ 8`, large `C` and then small positive `ε`, the neck profile
preserves or increases scalar curvature at heights `0 < s x ≤ 2` with nonnegative initial
scalar curvature. The height gradient squared lies in `[1 / 2, 2]`. The Laplacian, the
Hessian on unit vectors and sectional curvature are bounded below by `-(K * ε)`.
Planes with squared height derivatives summing to at most `1 / 2` have initial sectional
curvature at least `1 / 8`. Under these bounds the negative part of sectional curvature
does not increase, positive planes stay positive, and all planes are positive for `1 ≤ s x`.

The choices of `C₀` and `δ` precede the choice of the three-dimensional manifold and metric.
The height needs second-order regularity at the point, and the smooth exponent only needs to
agree locally with the profile. -/
theorem exists_neckConformalProfile_scalarCurvature_le_and_min_sectionalCurvature_le
    {K q : ℝ} (hK : 0 < K) (hq : 8 ≤ q) :
    ∃ C₀ : ℝ, 100 * q < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
          (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
          (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)),
          Module.finrank ℝ E = 3 →
        ∀ (x : M) (F s : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F),
          ContMDiffAt I 𝓘(ℝ) 2 s x → F =ᶠ[𝓝 x] neckConformalProfile C q ε ∘ s →
          0 < s x → s x ≤ 2 → 0 ≤ g.scalarCurvature x →
          let g' := g.rescale (fun y ↦ exp (2 * (-F) y))
            (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hF.neg)) (fun _ ↦ exp_pos _)
          let K' := letI : RiemannianBundle (TangentSpace I : M → Type _) :=
              ⟨g'.toRiemannianMetric⟩
            (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection I) x
          letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
          let Kₛ := (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) x
          1 / 2 ≤ ‖mgradient I s x‖ ^ 2 → ‖mgradient I s x‖ ^ 2 ≤ 2 →
          -(K * ε) ≤ laplaceBeltrami I s x →
          (∀ u : TangentSpace I x, ‖u‖ = 1 → -(K * ε) ≤ hessian I s x u u) →
          (∀ u v : TangentSpace I x, Orthonormal ℝ ![u, v] → -(K * ε) ≤ Kₛ u v) →
          (∀ u v : TangentSpace I x, Orthonormal ℝ ![u, v] →
            mvfderiv I s x u ^ 2 + mvfderiv I s x v ^ 2 ≤ 1 / 2 → 1 / 8 ≤ Kₛ u v) →
          g.scalarCurvature x ≤ g'.scalarCurvature x ∧
            ∀ u v : TangentSpace I x, Orthonormal ℝ ![u, v] →
              min 0 (Kₛ u v) ≤ K' u v ∧ (0 < Kₛ u v → 0 < K' u v) ∧
                (1 ≤ s x → 0 < K' u v) := by
  let C₀ := max (100 * q) (128 * K * exp q / q ^ 2) + 1
  have hC₀ : 100 * q < C₀ := (le_max_left _ _).trans_lt (lt_add_one _)
  refine ⟨C₀, hC₀, fun C hCC ↦ ?_⟩
  have hgain : 128 * K * exp q / q ^ 2 < C :=
    ((le_max_right _ _).trans_lt (lt_add_one _)).trans_le hCC
  obtain ⟨δ, hδ, hthreshold⟩ := exists_neckConformalProfile_absorption_threshold hK hq hgain
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ E _ _ _ H _ I M _ _ _ _ g hfin x F s hF hs heq hx0 hx2 hR g' K' Kₛ
    hG₀ hG₁ hLap hH hcurv hgap
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hf, hp, ht, herr, hsmall, hamp, htransition⟩ := hthreshold ε hε hεδ (s x) hx0 hx2
  refine ⟨g.neck_scalarCurvature_le_rescale hfin hF hs heq hf hp ht herr hR
    ⟨hLap, hG₀, hG₁⟩, ?_⟩
  intro u v huv
  have hu : ‖u‖ = 1 := huv.1 0
  have hv : ‖v‖ = 1 := huv.1 1
  dsimp only [Kₛ, K', g']
  rw [g.neck_sectionalCurvature_rescale hF hs heq u v huv]
  obtain ⟨hneg, hpos, hstrong⟩ := neck_sectionalBounds hf hp ht
    (d := mvfderiv I s x u ^ 2 + mvfderiv I s x v ^ 2)
    (H := hessian I s x u u + hessian I s x v v)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by linarith only [hH u hu, hH v hv]) hG₁ (hcurv u v huv) (hgap u v huv) herr hsmall hamp
  exact ⟨hneg, hpos, fun hx ↦ hstrong (htransition hx)⟩

end TauCeti
