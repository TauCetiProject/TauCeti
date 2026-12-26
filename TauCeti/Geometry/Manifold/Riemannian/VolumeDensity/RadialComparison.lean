/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Ricci.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Signed volume-density comparison on a normal ray

On a radial segment inside a normal domain, nonnegative radial Ricci curvature makes the
exponential Jacobian antitone. Testing its polar weight by a nonnegative function yields a
signed integral comparison. The polynomial form of the comparison retains both endpoint values
and also applies in dimension one.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 11.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

private theorem sub_le_integral_mul_deriv_add_of_antitone {a b : ℝ} {U : Set ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hU : IsOpen U) (hsub : Icc a b ⊆ U) (k : ℕ) {f J : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hJ : ContinuousOn J (Icc a b))
    (hdJ : ∀ t ∈ Ioo a b, DifferentiableAt ℝ J t) (hpos : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hanti : AntitoneOn J (Ioo a b)) :
    f b * (b ^ k * J b) - f a * (a ^ k * J a) ≤
      (∫ t in a..b, (t ^ k * J t) * deriv f t) +
      ∫ t in a..b, (k : ℝ) * t ^ (k - 1) * J t * f t := by
  let ρ := fun t : ℝ ↦ t ^ k * J t
  let A := fun t : ℝ ↦ ρ t * deriv f t
  let B := fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * J t * f t
  have hρ : ContinuousOn ρ (Icc a b) :=
    (continuousOn_id.pow k).mul hJ
  have hA : ContinuousOn A (Icc a b) :=
    hρ.mul ((hf.continuousOn_deriv_of_isOpen hU le_rfl).mono hsub)
  have hB : ContinuousOn B (Icc a b) :=
    (((continuousOn_const.mul (continuousOn_id.pow _)).mul
      hJ).mul (hf.continuousOn.mono hsub))
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s ↦ f s * ρ s)
        (deriv f t * ρ t + f t * ((k : ℝ) * t ^ (k - 1) * J t + t ^ k * deriv J t)) t := by
    have htU : U ∈ 𝓝 t := hU.mem_nhds (hsub (Ioo_subset_Icc_self ht))
    have hdf := ((hf.contDiffAt htU).differentiableAt one_ne_zero).hasDerivAt
    exact hdf.fun_mul ((hasDerivAt_pow k t).fun_mul (hdJ t ht).hasDerivAt)
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    ((hf.continuousOn.mono hsub).mul hρ) (fun t ht ↦ (hderiv t ht).hasDerivWithinAt)
    (hA.add hB).integrableOn_Icc fun t ht ↦ by
      have hJ' := hanti.derivWithin_nonpos (x := t)
      rw [derivWithin_of_isOpen isOpen_Ioo ht] at hJ'
      dsimp [A, B, ρ]
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hpos t (Ioo_subset_Icc_self ht)) (pow_nonneg (ha.trans ht.1.le) k)) hJ'
      nlinarith only [hnonpos]
  simpa only [Pi.mul_apply, Pi.add_apply, ρ, A, B,
    intervalIntegral.integral_add (hA.intervalIntegrable_of_Icc hab)
      (hB.intervalIntegrable_of_Icc hab)] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {U : Set (TangentSpace I p)} {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- Signed comparison of the polar weight along a radial segment that is normal before its
terminal point. The endpoint need only lie in the exponential domain, so the theorem allows
a singular exponential differential there.
The test derivative is the ordinary derivative of the composition with the radial exponential.
Both boundary terms are retained, with no dimension lower bound. -/
theorem sub_le_integral_polarJacobian_mul_deriv_add_of_ricci_nonneg
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (v : TangentSpace I p) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hseg : ∀ t ∈ Ico 0 c, t • v ∈ U) (hc : c • v ∈ expDomain I M p)
    (hRic : ∀ t ∈ Ioo 0 c,
      0 ≤ (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ) (hφ₀ : ∀ x, 0 ≤ φ x) :
    let n := Module.finrank ℝ E - 1
    let f := fun t : ℝ ↦ φ (riemannianExp I M p (t • v))
    let J := fun t : ℝ ↦ riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) (t • v)
    f c * (c ^ n * J c) - f a * (a ^ n * J a) ≤
      (∫ t in a..c, (t ^ n * J t) * deriv f t) +
      ∫ t in a..c, (n : ℝ) * t ^ (n - 1) * J t * f t := by
  dsimp only
  rcases eq_or_lt_of_le hac with rfl | hac'
  · simp
  let ray := fun t : ℝ ↦ t • v
  have hray : ContDiff ℝ 1 ray := contDiff_id.smul contDiff_const
  let D := expDomain I M p
  have hD := isOpen_expDomain (I := I) (M := M) p
  have hsub : Icc a c ⊆ ray ⁻¹' D := fun t ht ↦ ht.2.lt_or_eq.elim
    (fun htc ↦ h.subset_expDomain (hseg t ⟨ha.trans ht.1, htc⟩)) (fun htc ↦ htc ▸ hc)
  have he := contMDiffOn_riemannianExp (I := I) (M := M) p
  have hJc := continuousOn_riemannianJacobian b.toBasis (he.of_le (by simp)) hD
  have hJ := contDiffOn_riemannianJacobian (m := 1) b.toBasis
    (he.mono h.subset_expDomain) (by simp) h.isOpen
    (fun _ hv ↦ h.injective_mfderiv_riemannianExp hv)
  have hf := (hφ.comp_contMDiffOn ((he.of_le (by simp)).comp
    hray.contMDiff.contMDiffOn (mapsTo_preimage ray D))).contDiffOn
  have hdJ (t : ℝ) (ht : t ∈ Ioo a c) :=
    ((hJ.comp hray.contDiffOn (mapsTo_preimage ray U)).contDiffAt
      ((h.isOpen.preimage hray.continuous).mem_nhds
        (hseg t ⟨ha.trans ht.1.le, ht.2⟩))).differentiableAt one_ne_zero
  apply sub_le_integral_mul_deriv_add_of_antitone ha hac'.le (hD.preimage hray.continuous)
    hsub (Module.finrank ℝ E - 1) hf (hJc.comp hray.continuous.continuousOn hsub)
    hdJ (fun _ _ ↦ hφ₀ _)
  intro s hs t ht hst
  have hanti :=
    h.antitoneOn_pow_mul_normDet_mfderiv_riemannianExp_smul_div_curvatureSine_pow_of_ricci
      (κ := 0) v (fun r hr ↦ hseg r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (fun r hr ↦ by simpa only [mul_zero] using hRic r ⟨hr.1, hr.2.trans ht.2⟩)
  simpa only [Function.comp_apply, ray, riemannianJacobian_eq_normDet, curvatureSine_zero_left,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (ha.trans_lt ht.1).ne'),
    mul_div_cancel_left₀ _ (pow_ne_zero _ (ha.trans_lt hs.1).ne')] using
    hanti ⟨ha.trans_lt hs.1, hst⟩ ⟨ha.trans_lt ht.1, le_rfl⟩ hst

/-- Signed comparison on the open radial interval for a nonnegative test vanishing at the
pole. The upper endpoint may be singular. The integrand uses a polynomial coefficient,
including when the dimension is one. -/
theorem neg_setIntegral_polarJacobian_mul_deriv_le_of_ricci_nonneg
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (v : TangentSpace I p) {c : ℝ} (hc₀ : 0 ≤ c)
    (hseg : ∀ t ∈ Ico 0 c, t • v ∈ U) (hc : c • v ∈ expDomain I M p)
    (hRic : ∀ t ∈ Ioo 0 c,
      0 ≤ (leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) 1 φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hp : φ p = 0) :
    let n := Module.finrank ℝ E - 1
    let f := fun t : ℝ ↦ φ (riemannianExp I M p (t • v))
    let J := fun t : ℝ ↦ riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) (t • v)
    (-(∫ t in Ioo 0 c, (t ^ n * J t) * deriv f t)) ≤
      (∫ t in Ioo 0 c, (n : ℝ) * t ^ (n - 1) * J t * f t) := by
  have hcmp := h.sub_le_integral_polarJacobian_mul_deriv_add_of_ricci_nonneg
    b v (a := 0) le_rfl hc₀ hseg hc hRic hφ hφ₀
  dsimp only at hcmp ⊢
  simp only [zero_smul, riemannianExp_zero, hp, zero_mul, sub_zero,
    intervalIntegral.integral_of_le hc₀, integral_Ioc_eq_integral_Ioo] at hcmp
  have hterm := mul_nonneg (hφ₀ (riemannianExp I M p (c • v)))
    (mul_nonneg (pow_nonneg hc₀ (Module.finrank ℝ E - 1))
      (riemannianJacobian_nonneg (I := I) b.toBasis (riemannianExp I M p) (c • v)))
  exact neg_le_iff_add_nonneg.mpr (by simpa only [add_comm] using hterm.trans hcmp)

end TauCeti.Manifold.IsNormalDomain
