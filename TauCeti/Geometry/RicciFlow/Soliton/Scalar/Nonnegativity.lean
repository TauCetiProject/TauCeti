/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Scalar.Curvature
public import TauCeti.Geometry.RicciFlow.Soliton.Regularity
import TauCeti.Geometry.RicciFlow.Soliton.DistanceComparison
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Topology.MetricSpace.RadialCutoff

/-!
# Scalar nonnegativity of complete gradient shrinking solitons

Localizing the scalar inequality by a cutoff in squared distance gives a
lower bound which tends to zero as the cutoff balls expand.

## References

* B.-L. Chen, *Strong uniqueness of the Ricci flow*, J. Differential Geom. 82 (2009),
  363–382, Proposition 2.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

private def scalarCutoff (t : ℝ) : ℝ := neckCutoff (-1) (t - 1)

private theorem scalarCutoff_apply (t : ℝ) : scalarCutoff t = neckCutoff (-1) (t - 1) := rfl

private theorem deriv_scalarCutoff (t : ℝ) :
    deriv scalarCutoff t = -deriv Real.smoothTransition (2 - t) := by
  have h := (hasDerivAt_neckCutoff (-1) (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)
  have he : 1 + -(1 : ℝ) * (t - 1) = 2 - t := by ring
  rw [funext scalarCutoff_apply]
  simpa only [Function.comp_def, he, mul_neg_one, mul_one] using h.deriv

private theorem deriv_deriv_scalarCutoff (t : ℝ) :
    deriv (deriv scalarCutoff) t = deriv (deriv Real.smoothTransition) (2 - t) := by
  have h := ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).deriv_smoothTransition.neg
  have hneg : -(fun y : ℝ ↦ deriv Real.smoothTransition (2 - y)) =
      fun y ↦ -deriv Real.smoothTransition (2 - y) :=
    funext fun y ↦ Pi.neg_apply _ y
  rw [funext deriv_scalarCutoff]
  simpa only [Pi.sub_apply, hneg, zero_sub, mul_neg, mul_one, neg_neg] using h.deriv

private theorem contDiff_scalarCutoff : ContDiff ℝ ∞ scalarCutoff := by
  rw [funext scalarCutoff_apply]
  have h := (contDiff_neckCutoff (-1) (n := ⊤)).comp
    (contDiff_id.sub (contDiff_const (c := (1 : ℝ))))
  simpa only [Function.comp_def, id_eq] using h

private theorem antitone_scalarCutoff : Antitone scalarCutoff := by
  intro s t hst
  simp only [scalarCutoff_apply]
  exact antitone_neckCutoff_of_nonpos (a := -1) (by norm_num) (sub_le_sub_right hst 1)

local notation "localizedScalar" => sqRadialCutoffMul scalarCutoff

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M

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
  rw [← mul_div_assoc] at hfinal
  have h := (div_le_iff₀ hn).mp hfinal
  have htarget : (-(χ ^ 2 * R)) * (2 * (-R)) ≤
      ((D₂ + 3 * D₁ ^ 2) * 16 * n / A ^ 2) * (2 * (-R)) := by
    convert h using 1
    dsimp only [K]
    ring
  exact le_of_mul_le_mul_right htarget (mul_pos (by norm_num) (neg_pos.mpr hR))

private theorem radialCoefficient_sq_mem_Icc {r A : ℝ} (hr : 0 ≤ r)
    (hA : 0 < A) (hnear : r ≤ 2 * A) : (2 * r / A ^ 2) ^ 2 ∈ Icc 0 (16 / A ^ 2) := by
  refine ⟨sq_nonneg _, ?_⟩
  have hs := pow_le_pow_left₀ hr hnear 2
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos (sq_pos_of_pos hA))).mpr
  have hEq : 16 / A ^ 2 * (A ^ 2) ^ 2 = 16 * A ^ 2 := by field_simp
  rw [hEq]
  nlinarith only [hs]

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
    have hs : 0 ≤ -(1 : ℝ) * (dist p y ^ 2 / A ^ 2 - 1) := by linarith
    apply sqRadialCutoffMul_eq_self
    rw [scalarCutoff_apply]
    exact neckCutoff_eq_one hs
  have hnear : ∀ᶠ y in 𝓝 x, dist p y < A :=
    (continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hdist
  have hRmin : IsLocalMin ∇.scalarCurvature x := by
    filter_upwards [hnear] with y hy
    have hxy : localizedScalar p A ∇.scalarCurvature x ≤
        localizedScalar p A ∇.scalarCurvature y := hmin (mem_univ y)
    simpa only [hval x hdist, hval y hy] using hxy
  have hR₂ : ContMDiffAt I 𝓘(ℝ) 2 ∇.scalarCurvature x :=
    (∇.contMDiff_scalarCurvature (n := 2)).contMDiffAt
  have hΔ := laplaceBeltrami_nonneg_of_isLocalMin hR₂
    BoundarylessManifold.isInteriorPoint hRmin
  have hgrad := mem_criticalPoints.1
    (hRmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  have hR := hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv_le hf x
  rw [hgrad, zero_apply, sub_zero] at hR
  have hnonneg : 0 ≤ (2 / (Module.finrank ℝ E : ℝ)) * ∇.scalarCurvature x ^ 2 := by positivity
  have hc₂ : 0 < 2 * c := by positivity
  have hneg' := mul_neg_of_pos_of_neg hc₂ hneg
  linarith

omit [I.Boundaryless] in
private theorem isLocalMin_cutoff_mul_of_sq_dist_upper_support {p x : M} {A : ℝ}
    (hmin : IsMinOn (localizedScalar p A ∇.scalarCurvature) univ x)
    (hRneg : ∇.scalarCurvature x < 0) (w : TangentSpace I x)
    {q : ℝ → ℝ} {d B : ℝ} (hq : IsSqDistUpperSupport I p x w q d B) :
    IsLocalMin (fun s ↦ scalarCutoff (q s / A ^ 2) ^ 2 *
      ∇.scalarCurvature (riemannianExp I M x (s • w))) 0 := by
  let γ (s : ℝ) := riemannianExp I M x (s • w)
  have hγ₀ : γ 0 = x := by simp [γ]
  have hgcont := (contMDiffAt_riemannianExp_smul_zero (I := I) x w).continuousAt.tendsto
  have hRcont : Continuous ∇.scalarCurvature :=
    (∇.contMDiff_scalarCurvature (n := ⊤)).continuous
  have hxneg : ∀ᶠ y in 𝓝 x, ∇.scalarCurvature y < 0 :=
    hRcont.continuousAt.eventually_lt continuousAt_const hRneg
  have hgcont' : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := hγ₀ ▸ hgcont
  filter_upwards [hq.eventually_le, hgcont'.eventually hxneg] with s hs hn
  have hcut := antitone_scalarCutoff (div_le_div_of_nonneg_right hs (sq_nonneg A))
  have hcut₀ : 0 ≤ scalarCutoff (q s / A ^ 2) := by
    rw [scalarCutoff_apply]
    exact neckCutoff_nonneg _ _
  have hsq := pow_le_pow_left₀ hcut₀ hcut 2
  have hmul := mul_le_mul_of_nonpos_right hsq hn.le
  have hxy := hmin (mem_univ (γ s))
  simp only [sqRadialCutoffMul_apply] at hxy
  simpa only [γ, hq.eq_at_zero, zero_smul, riemannianExp_zero] using hxy.trans hmul

private theorem cutoff_directional_minimum {p x : M} {A : ℝ}
    (hmin : IsMinOn (localizedScalar p A ∇.scalarCurvature) univ x)
    (hRneg : ∇.scalarCurvature x < 0)
    (hχ : 0 < scalarCutoff (dist p x ^ 2 / A ^ 2)) (w : TangentSpace I x)
    {q : ℝ → ℝ} {d B : ℝ} (hq : IsSqDistUpperSupport I p x w q d B) :
    scalarCutoff (dist p x ^ 2 / A ^ 2) ^ 2 * mvfderiv I ∇.scalarCurvature x w +
      2 * scalarCutoff (dist p x ^ 2 / A ^ 2) * deriv scalarCutoff (dist p x ^ 2 / A ^ 2) *
        ∇.scalarCurvature x * (d / A ^ 2) = 0 ∧
    0 ≤ scalarCutoff (dist p x ^ 2 / A ^ 2) ^ 2 * hessian I ∇.scalarCurvature x w w +
      (2 * scalarCutoff (dist p x ^ 2 / A ^ 2) *
        deriv (deriv scalarCutoff) (dist p x ^ 2 / A ^ 2) -
        6 * deriv scalarCutoff (dist p x ^ 2 / A ^ 2) ^ 2) *
        ∇.scalarCurvature x * (d / A ^ 2) ^ 2 +
      2 * scalarCutoff (dist p x ^ 2 / A ^ 2) * deriv scalarCutoff (dist p x ^ 2 / A ^ 2) *
        ∇.scalarCurvature x * (B / A ^ 2) := by
  let z := dist p x ^ 2 / A ^ 2
  let γ (s : ℝ) := riemannianExp I M x (s • w)
  let u := ∇.scalarCurvature ∘ γ
  let v (s : ℝ) := q s / A ^ 2
  have hv₀ : v 0 = z := by simp [v, z, hq.eq_at_zero]
  have hR₂ : ContMDiffAt I 𝓘(ℝ) 2 ∇.scalarCurvature x :=
    (∇.contMDiff_scalarCurvature (n := 2)).contMDiffAt
  have hudiff := eventually_differentiableAt_comp_riemannianExp_smul (hR₂.of_le one_le_two) w
  have hu₁ := hasDerivAt_comp_riemannianExp_smul (hR₂.mdifferentiableAt two_ne_zero) w
  have hu₂ := hasDerivAt_deriv_comp_riemannianExp hR₂ w
  have hloc : IsLocalMin (fun s ↦ scalarCutoff (v s) ^ 2 * u s) 0 :=
    isLocalMin_cutoff_mul_of_sq_dist_upper_support hmin hRneg w hq
  have hv₁ : HasDerivAt v (d / A ^ 2) 0 := hq.hasDerivAt.div_const _
  have hv₂ : HasDerivAt (deriv v) (B / A ^ 2) 0 := by
    have heq : deriv v = fun s ↦ deriv q s / A ^ 2 := by
      funext s
      exact deriv_div_const _
    rw [heq]
    exact hq.hasDerivAt_deriv.div_const _
  have hvdiff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ v s :=
    hq.eventually_differentiableAt.mono fun _ h ↦ h.div_const _
  have hvpos : 0 < scalarCutoff (v 0) := hv₀.symm ▸ hχ
  have hcut : ContDiff ℝ 2 scalarCutoff := contDiff_scalarCutoff.of_le (by simp)
  have hcut₂ : ContDiff ℝ 1 (deriv scalarCutoff) := ContDiff.deriv' hcut
  have hh := first_and_second_order_conditions_of_isLocalMin_sq_comp_mul (s₀ := 0)
    (Filter.Eventually.of_forall (hcut.differentiable two_ne_zero))
    ((hcut₂.differentiable one_ne_zero (v 0)).hasDerivAt)
    hvdiff hudiff hv₁ hv₂ hu₁ hu₂ hvpos.ne' hloc
  simpa only [hv₀, z, zero_smul, riemannianExp_zero] using hh

private theorem localizedScalar_at_minimum
    {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : 0 ≤ c) {p x : M} {A : ℝ} (hA : 0 < A)
    (hmin : IsMinOn (localizedScalar p A ∇.scalarCurvature) univ x)
    (hGneg : localizedScalar p A ∇.scalarCurvature x < 0)
    (hnear : dist p x < 2 * A)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    {T : TangentSpace I x} (hT : ‖T‖ = 1)
    (q : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ → ℝ)
    (B : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ)
    (hq : ∀ i, IsSqDistUpperSupport I p x (b i) (q i)
      (2 * dist p x * inner ℝ (b i) T) (B i))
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
  have hneg : χ ^ 2 * ∇.scalarCurvature x < 0 := by
    simpa only [sqRadialCutoffMul_apply, χ, z, r] using hGneg
  have hRneg := neg_of_mul_neg_right hneg (sq_nonneg χ)
  have hχrange : χ ∈ Icc 0 1 := by
    dsimp only [χ]
    rw [scalarCutoff_apply]
    exact ⟨neckCutoff_nonneg _ _, neckCutoff_le_one _ _⟩
  have hχ : 0 < χ := by
    by_contra! h
    have hh := le_antisymm h hχrange.1
    simp [hh] at hneg
  -- Apply the one-variable minimum test in each basis direction.
  have hdir i := by
    have h := cutoff_directional_minimum hmin hRneg hχ (b i) (hq i)
    have hk : 2 * dist p x * inner ℝ (b i) T / A ^ 2 = k * inner ℝ (b i) T := by
      dsimp only [k, r]
      ring
    simpa only [hk] using h
  have htrace := trace_cutoff_minimum (f := f) b hT (fun i ↦ B i / A ^ 2)
    (fun i ↦ (hdir i).1) (fun i ↦ (hdir i).2)
  -- Bound the radial coefficient and keep the drift term nonpositive.
  have hW : k ^ 2 ∈ Icc 0 (16 / A ^ 2) := radialCoefficient_sq_mem_Icc dist_nonneg hA hnear.le
  have hdrift : (∑ i, B i / A ^ 2) - k * mvfderiv I f x T ≤ 0 := by
    rw [← Finset.sum_div]
    dsimp only [k, r]
    rw [div_mul_eq_mul_div, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg hB (sq_nonneg A)
  -- Insert the quadratic scalar reaction into the traced minimum inequality.
  have hreac := hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv_le hf x
  have hineq := mul_le_mul_of_nonneg_left hreac (sq_nonneg χ)
  have hmin' : 0 ≤ χ ^ 2 * (2 * c * ∇.scalarCurvature x -
      2 * ∇.scalarCurvature x ^ 2 / Module.finrank ℝ E) +
      (2 * χ * χ'' - 6 * χ' ^ 2) * ∇.scalarCurvature x * k ^ 2 +
      2 * χ * χ' * ∇.scalarCurvature x * ((∑ i, B i / A ^ 2) - k * mvfderiv I f x T) := by
    rw [div_mul_eq_mul_div] at hineq
    linarith only [htrace, hineq]
  rw [sqRadialCutoffMul_apply]
  exact neg_sq_mul_le_of_scalar_cutoff_minimum hRneg (Nat.cast_pos.mpr hn) hc
    hχrange antitone_scalarCutoff.deriv_nonpos hW hdrift (hD₁ z) (hD₂ z) hmin'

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
  obtain ⟨C, _, hC⟩ := hsol.exists_drifted_sq_dist_upper_support_basis hf hc.le p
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
  obtain ⟨x, hx, hval, hneg, hnear⟩ := exists_isMinOn_sqRadialCutoffMul
    (χ := scalarCutoff) hA contDiff_scalarCutoff.continuous
    (by rw [scalarCutoff_apply]; exact neckCutoff_eq_one (by norm_num))
    (fun t ht ↦ by rw [scalarCutoff_apply]; exact neckCutoff_eq_zero (by linarith))
    (∇.contMDiff_scalarCurvature (n := ⊤)).continuous hp
  have hr := hsol.localizedScalar_minimum_not_inner hfs hc hA hx hneg
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨T, q, B, hT, hq, hB⟩ := hC x (hA₁.trans hr) b
  have hB₀ : (∑ i, B i) - 2 * dist p x * mvfderiv I f x T ≤ 0 :=
    hB.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hAC.trans (mul_le_mul_of_nonneg_left hr hc.le))))
  have hcut := hsol.localizedScalar_at_minimum hfs hc.le hA hx (hval.trans_lt hp)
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
