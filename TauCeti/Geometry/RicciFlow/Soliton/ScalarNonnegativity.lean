/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.ScalarCurvature
public import TauCeti.Geometry.RicciFlow.Soliton.Regularity
import TauCeti.Geometry.RicciFlow.Soliton.DistanceComparison
import TauCeti.Analysis.Calculus.LocalMinProduct
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Scalar nonnegativity of complete gradient shrinking solitons

Localizing the scalar inequality by a cutoff in squared distance gives a
lower bound which tends to zero as the cutoff balls expand.

## References

* B.-L. Chen, *Strong uniqueness of the Ricci flow*.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

private def scalarCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

private theorem scalarCutoff_one {t : ℝ} (ht : t ≤ 1) : scalarCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem scalarCutoff_zero {t : ℝ} (ht : 2 ≤ t) : scalarCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem antitone_scalarCutoff : Antitone scalarCutoff :=
  fun _ _ h ↦ Real.smoothTransition.monotone (sub_le_sub_left h 2)

private theorem scalarCutoff_mem_Icc (t : ℝ) : scalarCutoff t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem contDiff_scalarCutoff : ContDiff ℝ ∞ scalarCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem deriv_scalarCutoff (t : ℝ) :
    deriv scalarCutoff t = -deriv Real.smoothTransition (2 - t) := by
  have h := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).smoothTransition
  unfold scalarCutoff
  simpa only [Pi.sub_apply, zero_sub, mul_neg, mul_one] using h.deriv

private theorem deriv_deriv_scalarCutoff (t : ℝ) :
    deriv (deriv scalarCutoff) t = deriv (deriv Real.smoothTransition) (2 - t) := by
  have h := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).deriv_smoothTransition.neg
  have hd : HasDerivAt (fun y ↦ -deriv Real.smoothTransition (2 - y)) _ t := h
  rw [funext deriv_scalarCutoff]
  simpa only [Pi.sub_apply, zero_sub, mul_neg, mul_one, neg_neg] using hd.deriv

private theorem cutoff_product_minimum {q u : ℝ → ℝ} {q₁ q₂ u₁ u₂ : ℝ}
    (hq : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ q s)
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ u s)
    (hq₁ : HasDerivAt q q₁ 0) (hq₂ : HasDerivAt (deriv q) q₂ 0)
    (hu₁ : HasDerivAt u u₁ 0) (hu₂ : HasDerivAt (deriv u) u₂ 0)
    (hc : 0 < scalarCutoff (q 0))
    (hmin : IsLocalMin (fun s ↦ scalarCutoff (q s) ^ 2 * u s) 0) :
    let χ := scalarCutoff (q 0)
    let χ' := deriv scalarCutoff (q 0)
    let χ'' := deriv (deriv scalarCutoff) (q 0)
    χ ^ 2 * u₁ + 2 * χ * χ' * u 0 * q₁ = 0 ∧
      0 ≤ χ ^ 2 * u₂ + (2 * χ * χ'' - 6 * χ' ^ 2) * u 0 * q₁ ^ 2 +
        2 * χ * χ' * u 0 * q₂ := by
  let a := scalarCutoff ∘ q
  have hχd := contDiff_scalarCutoff.differentiable (by simp)
  have hχ₂ : ContDiff ℝ 1 (deriv scalarCutoff) :=
    ContDiff.deriv' (contDiff_scalarCutoff.of_le (by simp))
  have ha : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ a s :=
    hq.mono fun s hs ↦ (hχd (q s)).comp s hs
  have ha₁ := (hχd (q 0)).hasDerivAt.comp 0 hq₁
  have hE : deriv a =ᶠ[𝓝 0] fun s ↦ deriv scalarCutoff (q s) * deriv q s :=
    hq.mono fun s hs ↦ ((hχd (q s)).hasDerivAt.comp s hs.hasDerivAt).deriv
  have hproduct := ((hχ₂.differentiable (by simp) (q 0)).hasDerivAt.comp 0 hq₁).mul hq₂
  have ha₂ := hproduct.congr_of_eventuallyEq hE
  obtain ⟨hfirst, hsecond⟩ := sq_mul_second_deriv_nonneg_at_localMin ha hu ha₂ hu₂ hc hmin
  rw [ha₁.deriv, hu₁.deriv] at hfirst
  rw [ha₁.deriv, hq₁.deriv] at hsecond
  dsimp only [a, Function.comp_apply] at hfirst hsecond ⊢
  constructor
  · linear_combination scalarCutoff (q 0) * hfirst
  · nlinarith only [hsecond]

private def localizedScalar {M : Type*} [MetricSpace M] (p : M) (A : ℝ) (R : M → ℝ)
    (x : M) : ℝ :=
  scalarCutoff (dist p x ^ 2 / A ^ 2) ^ 2 * R x

private theorem exists_localizedScalar_minimum {M : Type*} [MetricSpace M] [ProperSpace M]
    {p : M} {A : ℝ} (hA : 0 < A) {R : M → ℝ} (hR : Continuous R) (hp : R p < 0) :
    ∃ x : M, IsMinOn (localizedScalar p A R) univ x ∧
      localizedScalar p A R x ≤ R p ∧ R x < 0 ∧ dist p x < 2 * A := by
  have hc : Continuous (localizedScalar p A R) := by
    unfold localizedScalar
    exact ((contDiff_scalarCutoff.continuous.comp
      ((continuous_const.dist continuous_id).pow 2 |>.div_const (A ^ 2))).pow 2).mul hR
  have hAp : p ∈ closedBall p (2 * A) := mem_closedBall_self (by positivity)
  obtain ⟨x, _, hmin⟩ := (isCompact_closedBall p (2 * A)).exists_isMinOn
    ⟨p, hAp⟩ hc.continuousOn
  have hpval : localizedScalar p A R p = R p := by
    simp only [localizedScalar, dist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div,
      scalarCutoff_one (by norm_num : (0 : ℝ) ≤ 1), one_pow, one_mul]
  have hxval : localizedScalar p A R x ≤ R p := hpval ▸ hmin hAp
  have hxneg := hxval.trans_lt hp
  have houtside (y : M) (hy : 2 * A ≤ dist p y) : localizedScalar p A R y = 0 := by
    have hsquare := pow_le_pow_left₀ (show 0 ≤ 2 * A by positivity) hy 2
    have hratio : 2 ≤ dist p y ^ 2 / A ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hA)).mpr (by nlinarith only [hsquare, sq_nonneg A])
    simp [localizedScalar, scalarCutoff_zero hratio]
  have hdist : dist p x < 2 * A :=
    lt_of_not_ge fun h ↦ hxneg.ne (houtside x h)
  refine ⟨x, isMinOn_iff.mpr (fun y _ ↦ ?_), hxval, ?_, hdist⟩
  · by_cases hy : y ∈ closedBall p (2 * A)
    · exact hmin hy
    · have hy' : 2 * A ≤ dist p y := by
        rw [mem_closedBall, dist_comm] at hy
        exact (lt_of_not_ge hy).le
      rw [houtside y hy']
      exact hxneg.le
  · exact neg_of_mul_neg_right hxneg (sq_nonneg _)

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M

private theorem scalar_exponential_derivatives (x : M) (v : TangentSpace I x)
    {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    let g (s : ℝ) := u (riemannianExp I M x (s • v))
    g 0 = u x ∧ (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s) ∧
      HasDerivAt g (mvfderiv I u x v) 0 ∧
      HasDerivAt (deriv g) (hessian I u x v v) 0 := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
  have h0 : γ 0 = x := by simp [γ]
  have hγ : ContMDiffAt 𝓘(ℝ) I 2 γ 0 :=
    (contMDiffAt_riemannianExp_smul_zero x v).of_le (by simp)
  have hcurve : (fun s ↦ exponentialVariation I (fun _ ↦ x) (fun _ ↦ v) s 0) = γ :=
    funext fun s ↦ exponentialVariation_apply (fun _ ↦ x) (fun _ ↦ v) s 0
  have hacc : acceleration ∇ γ 0 = 0 :=
    hcurve ▸ acceleration_exponentialVariation_zero (fun _ ↦ x) (fun _ ↦ v) 0
  have huc : ContMDiffAt I 𝓘(ℝ) 2 u (γ 0) := h0 ▸ hu
  have hd := hasDerivAt_comp_exponentialVariation_zero
    (I := I) (fun _ : ℝ ↦ x) (fun _ ↦ v) (t := 0) (hu.mdifferentiableAt two_ne_zero)
  have hdd := hasDerivAt_deriv_comp_curve huc hγ
  have hsm := contMDiffAt_iff_contDiffAt.mp (huc.comp 0 hγ)
  refine ⟨congrArg u h0, ?_, ?_, ?_⟩
  · exact (hsm.eventually (by norm_num)).mono
      fun _ hs ↦ hs.differentiableAt two_ne_zero
  · simpa only [exponentialVariation_apply] using hd
  · have hess : hessian I u (γ 0) v v = hessian I u x v v :=
      congrArg (fun y ↦ hessian I u y (v : E) (v : E)) h0
    simp only [hacc, map_zero, add_zero, γ, curveVelocity_riemannianExp_smul_zero] at hdd
    exact hess ▸ hdd

omit [I.Boundaryless] in
private theorem trace_cutoff_minimum {ι : Type*} [Fintype ι]
    {u f : M → ℝ} {x : M} (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {T : TangentSpace I x} (hT : ‖T‖ = 1) (A : ι → ℝ)
    {k χ χ' χ'' : ℝ}
    (hfirst : ∀ i, χ ^ 2 * mvfderiv I u x (b i) +
      2 * χ * χ' * u x * (k * inner ℝ (b i) T) = 0)
    (hsecond : ∀ i, 0 ≤ χ ^ 2 * hessian I u x (b i) (b i) +
      (2 * χ * χ'' - 6 * χ' ^ 2) * u x * (k * inner ℝ (b i) T) ^ 2 +
      2 * χ * χ' * u x * A i) :
    0 ≤ χ ^ 2 * (laplaceBeltrami I u x - mvfderiv I u x (mgradient I f x)) +
      (2 * χ * χ'' - 6 * χ' ^ 2) * u x * k ^ 2 +
      2 * χ * χ' * u x * ((∑ i, A i) - k * mvfderiv I f x T) := by
  let G := mgradient I f x
  let L : TangentSpace I x →L[ℝ] ℝ :=
    χ ^ 2 • mvfderiv I u x + (2 * χ * χ' * u x * k) • innerSL ℝ T
  have hL : L.toLinearMap = 0 := by
    apply b.toBasis.ext
    intro i
    simpa only [L, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
      add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, LinearMap.zero_apply, real_inner_comm T (b i), mul_assoc]
      using hfirst i
  have hLin : χ ^ 2 * mvfderiv I u x G + 2 * χ * χ' * u x * (k * mvfderiv I f x T) = 0 := by
    have h := LinearMap.congr_fun hL G
    simpa only [L, G, ContinuousLinearMap.coe_coe, add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, LinearMap.zero_apply, inner_mgradient_right, mul_assoc] using h
  have hsq : ∑ i, (k * inner ℝ (b i) T) ^ 2 = k ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, b.sum_sq_inner_right, hT, one_pow, mul_one]
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hsecond i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← laplaceBeltrami_eq_sum_hessian,
    hsq] at hsum
  dsimp only [G] at hLin
  linarith only [hsum, hLin]

/-- At a negative minimum of the squared cutoff times curvature, the quadratic term
controls its magnitude once the radial drift is nonpositive. -/
private theorem neg_sq_mul_le_of_scalar_cutoff_minimum {R n c χ χ' χ'' W drift D₁ D₂ A : ℝ}
    (hR : R < 0) (hn : 0 < n) (hc : 0 ≤ c) (hχ : χ ∈ Set.Icc 0 1)
    (hχ' : χ' ≤ 0) (hW : W ∈ Set.Icc 0 (16 / A ^ 2)) (hDrift : drift ≤ 0)
    (hD₁ : |χ'| ≤ D₁) (hD₂ : |χ''| ≤ D₂)
    (hmin : 0 ≤ χ ^ 2 * (2 * c * R - 2 * R ^ 2 / n) +
      (2 * χ * χ'' - 6 * χ' ^ 2) * R * W + 2 * χ * χ' * R * drift) :
    -(χ ^ 2 * R) ≤ (D₂ + 3 * D₁ ^ 2) * 16 * n / A ^ 2 := by
  have hD₂₀ : 0 ≤ D₂ := (abs_nonneg _).trans hD₂
  have hprod : -(χ * χ'') ≤ D₂ := by
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hD₂) hχ.1).trans
      (mul_le_of_le_one_left hD₂₀ hχ.2)
  have hsq : χ' ^ 2 ≤ D₁ ^ 2 := by
    rw [← sq_abs χ']
    exact pow_le_pow_left₀ (abs_nonneg _) hD₁ 2
  let K := 2 * (D₂ + 3 * D₁ ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQ : -(2 * χ * χ'' - 6 * χ' ^ 2) ≤ K := by
    dsimp [K]
    linarith only [hprod, hsq]
  have hsign : 0 ≤ 2 * χ * χ' * R := by
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hχ.1) hχ') hR.le
  have hthird := mul_nonpos_of_nonneg_of_nonpos hsign hDrift
  have hfirst : χ ^ 2 * (2 * c * R - 2 * R ^ 2 / n) ≤
      -(χ ^ 2 * (2 * R ^ 2 / n)) := by
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hcR : 2 * c * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hR.le
    linarith only [hcR]
  have hsecond : (2 * χ * χ'' - 6 * χ' ^ 2) * R * W ≤
      K * (-R) * (16 / A ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hQ (neg_nonneg.mpr hR.le)
    rw [neg_mul_neg] at h
    exact (mul_le_mul_of_nonneg_right h hW.1).trans
      (mul_le_mul_of_nonneg_left hW.2 (mul_nonneg hK (neg_nonneg.mpr hR.le)))
  have hfinal : χ ^ 2 * (2 * R ^ 2 / n) ≤ K * (-R) * (16 / A ^ 2) := by
    linarith only [hmin, hfirst, hsecond, hthird]
  have hcalc : -(χ ^ 2 * R) * (2 * (-R) / n) = χ ^ 2 * (2 * R ^ 2 / n) := by ring
  rw [← hcalc] at hfinal
  have h := (div_le_iff₀ hn).mp
    (show -(χ ^ 2 * R) * (2 * (-R)) / n ≤ K * (-R) * (16 / A ^ 2) by
      rwa [mul_div_assoc])
  have htarget : (-(χ ^ 2 * R)) * (2 * (-R)) ≤
      ((D₂ + 3 * D₁ ^ 2) * 16 * n / A ^ 2) * (2 * (-R)) := by
    convert h using 1
    dsimp only [K]
    ring
  exact le_of_mul_le_mul_right htarget (mul_pos (by norm_num) (neg_pos.mpr hR))

private theorem localizedScalar_minimum_not_inner
    {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : 0 < c) {A : ℝ} (hA : 0 < A) {p x : M}
    (hmin : IsMinOn (localizedScalar p A ∇.scalarCurvature) univ x)
    (hneg : ∇.scalarCurvature x < 0) : A ≤ dist p x := by
  by_contra! hdist
  have hval (y : M) (hy : dist p y < A) :
      localizedScalar p A ∇.scalarCurvature y = ∇.scalarCurvature y := by
    have hs := pow_le_pow_left₀ dist_nonneg hy.le 2
    have hb : dist p y ^ 2 / A ^ 2 ≤ 1 :=
      (div_le_iff₀ (sq_pos_of_pos hA)).mpr (by simpa using hs)
    simp [localizedScalar, scalarCutoff_one hb]
  have hnear : ∀ᶠ y in 𝓝 x, dist p y < A :=
    (continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hdist
  have hRmin : IsLocalMin ∇.scalarCurvature x := by
    filter_upwards [hnear] with y hy
    have hxy : localizedScalar p A ∇.scalarCurvature x ≤
        localizedScalar p A ∇.scalarCurvature y := hmin (mem_univ y)
    simpa only [hval x hdist, hval y hy] using hxy
  have hR₂ : ContMDiffAt I 𝓘(ℝ) 2 ∇.scalarCurvature x :=
    (∇.contMDiff_scalarCurvature (n := ⊤)).contMDiffAt.of_le (by simp)
  have hΔ := laplaceBeltrami_nonneg_of_isLocalMin hR₂
    BoundarylessManifold.isInteriorPoint hRmin
  let v := mgradient I f x
  obtain ⟨_, _, hd, _⟩ := scalar_exponential_derivatives x v hR₂
  have hexp := (contMDiffAt_riemannianExp_smul_zero (I := I) x v).continuousAt
  have hbase : riemannianExp I M x ((0 : ℝ) • v) = x := by simp
  have hL := (hbase.symm ▸ hRmin : IsLocalMin ∇.scalarCurvature _).comp_continuous hexp
  have hgrad := hL.hasDerivAt_eq_zero hd
  have hR := hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv_le hf x
  dsimp only [v] at hgrad
  rw [hgrad, sub_zero] at hR
  have hnonneg : 0 ≤ (2 / (Module.finrank ℝ E : ℝ)) * ∇.scalarCurvature x ^ 2 := by positivity
  have hneg' := mul_neg_of_pos_of_neg (show 0 < 2 * c by positivity) hneg
  linarith

private theorem cutoff_directional_minimum {p x : M} {A : ℝ}
    (hmin : IsMinOn (localizedScalar p A ∇.scalarCurvature) univ x)
    (hRneg : ∇.scalarCurvature x < 0)
    (hχ : 0 < scalarCutoff (dist p x ^ 2 / A ^ 2)) (w : TangentSpace I x)
    {q : ℝ → ℝ} {d B : ℝ}
    (hq₀ : q 0 = dist p x ^ 2)
    (hsup : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (riemannianExp I M x (s • w)) ^ 2 ≤ q s)
    (hdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ q s)
    (hq₁ : HasDerivAt q d 0) (hq₂ : HasDerivAt (deriv q) B 0) :
    let z := dist p x ^ 2 / A ^ 2
    let χ := scalarCutoff z
    let χ' := deriv scalarCutoff z
    let χ'' := deriv (deriv scalarCutoff) z
    χ ^ 2 * mvfderiv I ∇.scalarCurvature x w +
      2 * χ * χ' * ∇.scalarCurvature x * (d / A ^ 2) = 0 ∧
    0 ≤ χ ^ 2 * hessian I ∇.scalarCurvature x w w +
      (2 * χ * χ'' - 6 * χ' ^ 2) * ∇.scalarCurvature x * (d / A ^ 2) ^ 2 +
      2 * χ * χ' * ∇.scalarCurvature x * (B / A ^ 2) := by
  let z := dist p x ^ 2 / A ^ 2
  let γ (s : ℝ) := riemannianExp I M x (s • w)
  let u := ∇.scalarCurvature ∘ γ
  let v (s : ℝ) := q s / A ^ 2
  have hv₀ : v 0 = z := by simp [v, z, hq₀]
  have hR₂ : ContMDiffAt I 𝓘(ℝ) 2 ∇.scalarCurvature x :=
    (∇.contMDiff_scalarCurvature (n := ⊤)).contMDiffAt.of_le (by simp)
  obtain ⟨hu₀, hudiff, hu₁, hu₂⟩ : u 0 = ∇.scalarCurvature x ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ u s) ∧
      HasDerivAt u (mvfderiv I ∇.scalarCurvature x w) 0 ∧
      HasDerivAt (deriv u) (hessian I ∇.scalarCurvature x w w) 0 :=
    scalar_exponential_derivatives x w hR₂
  have hγ₀ : γ 0 = x := by simp [γ]
  have hgcont :=
    (contMDiffAt_riemannianExp_smul_zero (I := I) x w).continuousAt.tendsto
  have hRcont : Continuous ∇.scalarCurvature :=
    (∇.contMDiff_scalarCurvature (n := ⊤)).continuous
  have hxneg : ∀ᶠ y in 𝓝 x, ∇.scalarCurvature y < 0 :=
    hRcont.continuousAt.eventually_lt continuousAt_const hRneg
  have hnearneg : ∀ᶠ s in 𝓝 (0 : ℝ), u s < 0 :=
    hgcont (show ∀ᶠ y in 𝓝 (γ 0), ∇.scalarCurvature y < 0 by simpa only [hγ₀] using hxneg)
  have hloc : IsLocalMin (fun s ↦ scalarCutoff (v s) ^ 2 * u s) 0 := by
    -- Express the local minimum as its eventual pointwise inequality.
    change ∀ᶠ s in 𝓝 (0 : ℝ), scalarCutoff (v 0) ^ 2 * u 0 ≤ scalarCutoff (v s) ^ 2 * u s
    filter_upwards [hsup, hnearneg] with s hs hn
    have hcut := antitone_scalarCutoff (div_le_div_of_nonneg_right hs (sq_nonneg A))
    have hsq := pow_le_pow_left₀ (scalarCutoff_mem_Icc (v s)).1 hcut 2
    have hmul := mul_le_mul_of_nonpos_right hsq hn.le
    rw [hv₀, hu₀]
    have hxy : localizedScalar p A ∇.scalarCurvature x ≤
        localizedScalar p A ∇.scalarCurvature (γ s) := hmin (mem_univ (γ s))
    exact hxy.trans hmul
  have hv₁ : HasDerivAt v (d / A ^ 2) 0 := hq₁.div_const _
  have hv₂ : HasDerivAt (deriv v) (B / A ^ 2) 0 := by
    have heq : deriv v = fun s ↦ deriv q s / A ^ 2 := by
      funext s
      exact deriv_div_const _
    rw [heq]
    exact hq₂.div_const _
  have hvdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ v s :=
    hdiff.mono fun _ h ↦ h.div_const _
  have hvpos : 0 < scalarCutoff (v 0) := hv₀.symm ▸ hχ
  have hh := cutoff_product_minimum hvdiff hudiff hv₁ hv₂ hu₁ hu₂ hvpos hloc
  simpa only [hv₀, hu₀, z] using hh

private theorem localizedScalar_at_minimum
    {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : 0 < c) {p x : M} {A : ℝ} (hA : 0 < A)
    (hmin : IsMinOn (localizedScalar p A ∇.scalarCurvature) univ x)
    (hRneg : ∇.scalarCurvature x < 0) (hGneg : localizedScalar p A ∇.scalarCurvature x < 0)
    (hnear : dist p x < 2 * A)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    {T : TangentSpace I x} (hT : ‖T‖ = 1)
    (q : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ → ℝ)
    (B : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ)
    (hq : ∀ i, q i 0 = dist p x ^ 2 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), dist p (riemannianExp I M x (s • b i)) ^ 2 ≤ q i s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (q i) s) ∧
      HasDerivAt (q i) (2 * dist p x * inner ℝ (b i) T) 0 ∧
      HasDerivAt (deriv (q i)) (B i) 0)
    (hB : (∑ i, B i) - 2 * dist p x * mvfderiv I f x T ≤ 0)
    (hn : 0 < Module.finrank ℝ E) {D₁ D₂ : ℝ}
    (hD₁ : ∀ t, |deriv scalarCutoff t| ≤ D₁)
    (hD₂ : ∀ t, |deriv (deriv scalarCutoff) t| ≤ D₂) :
    -localizedScalar p A ∇.scalarCurvature x ≤
      (D₂ + 3 * D₁ ^ 2) * 16 * Module.finrank ℝ E / A ^ 2 := by
  let r := dist p x
  let z := r ^ 2 / A ^ 2
  let k := 2 * r / A ^ 2
  let χ := scalarCutoff z
  let χ' := deriv scalarCutoff z
  let χ'' := deriv (deriv scalarCutoff) z
  have hχ : 0 < χ := by
    by_contra! h
    have hh := le_antisymm h (scalarCutoff_mem_Icc z).1
    dsimp only [localizedScalar] at hGneg
    have hs : χ ^ 2 * ∇.scalarCurvature x < 0 := hGneg
    simp [hh] at hs
  have hdir i := by
    obtain ⟨hq₀, hsup, hdiff, hq₁, hq₂⟩ := hq i
    have h := cutoff_directional_minimum hmin hRneg hχ (b i) hq₀ hsup hdiff hq₁ hq₂
    have hk : 2 * dist p x * inner ℝ (b i) T / A ^ 2 = k * inner ℝ (b i) T := by
      dsimp only [k, r]
      ring
    simpa only [hk] using h
  have htrace := trace_cutoff_minimum (f := f) b hT (fun i ↦ B i / A ^ 2)
    (fun i ↦ (hdir i).1) (fun i ↦ (hdir i).2)
  have hW : k ^ 2 ∈ Icc 0 (16 / A ^ 2) := by
    refine ⟨sq_nonneg _, ?_⟩
    have hs := pow_le_pow_left₀ dist_nonneg hnear.le 2
    dsimp only [k, r]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos (sq_pos_of_pos hA))).mpr
    have hEq : 16 / A ^ 2 * (A ^ 2) ^ 2 = 16 * A ^ 2 := by field_simp
    rw [hEq]
    nlinarith only [hs]
  have hdrift : (∑ i, B i / A ^ 2) - k * mvfderiv I f x T ≤ 0 := by
    rw [← Finset.sum_div]
    dsimp only [k, r]
    rw [div_mul_eq_mul_div, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg hB (sq_nonneg A)
  have hreac := hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv_le hf x
  have hineq := mul_le_mul_of_nonneg_left hreac (sq_nonneg χ)
  have hmin' : 0 ≤ χ ^ 2 * (2 * c * ∇.scalarCurvature x -
      2 * ∇.scalarCurvature x ^ 2 / Module.finrank ℝ E) +
      (2 * χ * χ'' - 6 * χ' ^ 2) * ∇.scalarCurvature x * k ^ 2 +
      2 * χ * χ' * ∇.scalarCurvature x * ((∑ i, B i / A ^ 2) - k * mvfderiv I f x T) := by
    rw [div_mul_eq_mul_div] at hineq
    linarith only [htrace, hineq]
  exact neg_sq_mul_le_of_scalar_cutoff_minimum hRneg (Nat.cast_pos.mpr hn) hc.le
    (scalarCutoff_mem_Icc z) (antitone_scalarCutoff.deriv_nonpos) hW hdrift
    (hD₁ z) (hD₂ z) hmin'

variable [IsRiemannianManifold I M]

/-- The scalar curvature of a complete gradient shrinking Ricci soliton is nonnegative. -/
theorem scalarCurvature_nonneg [CompleteSpace M]
    {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hc : 0 < c) (p : M) : 0 ≤ ∇.scalarCurvature p := by
  by_contra! hp
  let : ProperSpace M := properSpace_of_completeSpace I
  have hfs := hsol.contMDiff hf
  have hn : 0 < Module.finrank ℝ E := by
    by_contra! hn
    have hz : Module.finrank ℝ (TangentSpace I p) = 0 := by
      rw [TauCeti.finrank_tangentSpace]
      exact Nat.eq_zero_of_le_zero hn
    let b := stdOrthonormalBasis ℝ (TangentSpace I p)
    have hzero : ∇.scalarCurvature p = 0 := by
      rw [∇.scalarCurvature_eq_sum p b]
      simp [hz]
    exact hp.ne hzero
  obtain ⟨C, _, hC⟩ := hsol.exists_drifted_sq_dist_upperSupport_basis hf hc.le p
  obtain ⟨D₁, hD₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨D₂, hD₂⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  let K := (D₂ + 3 * D₁ ^ 2) * 16 * (Module.finrank ℝ E : ℝ)
  let A := max 1 (max (C / c) (K / (-∇.scalarCurvature p) + 1))
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hAC : C ≤ c * A := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hAK : K / (-∇.scalarCurvature p) < A :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨x, hx, hval, hneg, hnear⟩ := exists_localizedScalar_minimum hA
    (∇.contMDiff_scalarCurvature (n := ⊤)).continuous hp
  have hr := hsol.localizedScalar_minimum_not_inner hfs hc hA hx hneg
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨T, q, B, hT, hq, hB⟩ := hC x (hA₁.trans hr) b
  have hB₀ : (∑ i, B i) - 2 * dist p x * mvfderiv I f x T ≤ 0 :=
    hB.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hAC.trans (mul_le_mul_of_nonneg_left hr hc.le))))
  have hcut := hsol.localizedScalar_at_minimum hfs hc hA hx hneg (hval.trans_lt hp)
    hnear b hT q B hq hB₀ hn
    (fun t ↦ by simpa only [deriv_scalarCutoff, abs_neg, ← Real.norm_eq_abs] using hD₁ (2 - t))
    (fun t ↦ by simpa only [deriv_deriv_scalarCutoff, ← Real.norm_eq_abs] using hD₂ (2 - t))
  have hlow : -∇.scalarCurvature p ≤ K / A ^ 2 :=
    (neg_le_neg hval).trans hcut
  have hpos := neg_pos.mpr hp
  have hstrict := (div_lt_iff₀ hpos).mp hAK
  have hpow : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hA₁)]
  have hcontr := hstrict.trans_le (mul_le_mul_of_nonneg_right hpow hpos.le)
  rw [mul_comm] at hcontr
  exact hcontr.not_ge ((le_div_iff₀ (sq_pos_of_pos hA)).mp hlow)

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
