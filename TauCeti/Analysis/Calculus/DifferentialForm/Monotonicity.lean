/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Hermitian
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Wedge
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Liouville.Linear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# The monotonicity identity for closed two-forms on a Hermitian four-space

Let `V` be a four-dimensional real inner product space with an orthogonal complex structure `J`,
oriented as a complex space, and let `ω` be its Kähler form, `ω(u, w) = ⟪J u, w⟫`
(`TauCeti.AlmostComplexStructure.kahlerForm`). For a closed two-form `F` on `V` and a radial
cutoff `x ↦ φ(‖x‖²)`, this file proves

`∫ φ(‖x‖²) ⟪ω, F⟫ = ∫ φ'(‖x‖²) (F(x, J x) - ‖x‖² ⟪ω, F⟫)`

(`TauCeti.integral_mul_inner_kahlerForm_eq`), where `⟪ω, F⟫` is the inner product of two-forms,
so that `F ∧ ω = ⟪ω, F⟫ vol`. This is the integrated form of Stokes' theorem on balls behind
Taubes's monotonicity formula for the defect energy of large-parameter Seiberg–Witten solutions.
The radial primitive `λₓ(v) = ω(x, v) / 2` of `ω` (`ContinuousLinearMap.liouvilleFormCLM`) has
`dλ = ω`, and integration by parts moves the derivative onto the cutoff:
`∫ φ(‖x‖²) dλ ∧ F = ∫ λ ∧ d(φ(‖x‖²) F) = ∫ λ ∧ dφ(‖x‖²) ∧ F` for closed `F`. With
`dφ(‖x‖²) = 2 φ'(‖x‖²) ⟪x, ·⟫` the four-form on the right is
`φ'(‖x‖²) (J x)^♭ ∧ x^♭ ∧ F = φ'(‖x‖²) ⟪⋆(J x ∧ x), F⟫ vol`, and
`⋆(x ∧ J x) = ‖x‖² ω - x ∧ J x` (`TauCeti.AlmostComplexStructure.hodgeStar_ιMulti_apply`): for
a unit vector `x` the star is the complex line orthogonal to `x` and `J x`.

As `φ` approaches the indicator of `[0, σ²]`, the left side tends to `∫_{B_σ} ⟪ω, F⟫` and the
right side to `σ / 2` times the integral over the sphere `∂B_σ` of `F(u, J u)`, for `u` a unit
vector spanning, with `J u`, the complex line orthogonal to the radial one. The value `F(u, J u)`
is the Hermitian part `B(u, u)` of `F` (`TauCeti.AlmostComplexStructure.hermitianForm`), at most
`⟪ω, F⟫ / 2 + ‖F⁻‖ / √2` for the anti-self-dual part `F⁻`
(`TauCeti.AlmostComplexStructure.abs_hermitianForm_apply_self_sub_le`). Hence, for a cutoff
nonincreasing on `[0, ∞)` (`TauCeti.integral_mul_inner_kahlerForm_le`),

`∫ φ(‖x‖²) ⟪ω, F⟫ ≤ ∫ (-φ'(‖x‖²)) ‖x‖² (⟪ω, F⟫ / 2 + ‖F⁻‖ / √2)`.

**Balls.** Let `-c ≤ f ≤ ⟪ω, F⟫` and `0 ≤ ⟪ω, F⟫ / 2 + ‖F⁻‖ / √2 ≤ g` on a ball about `x₀`, with
`c ≥ 0`. For `σ < ρ`, a cutoff of `B_σ` vanishing off `B_ρ`, nonincreasing in the radius and with
slope at most `1 / (2 σ (ρ - σ))` in the variable `‖x - x₀‖²`
(`TauCeti.exists_contDiff_cutoff_abs_deriv_le`), gives

`∫_{B_σ} f - c (|B_ρ| - |B_σ|) ≤ ρ² / (2 σ (ρ - σ)) (∫_{B_ρ} g - ∫_{B_σ} g)`

(`TauCeti.setIntegral_closedBall_sub_le_mul_sub`). As `ρ` decreases to `σ` this becomes

`∫_{B_σ} f ≤ (σ / 2) G'(σ)`,  `G(ρ) = ∫_{B_ρ} g`,

at every `σ` where `G` has a right derivative
(`TauCeti.setIntegral_closedBall_le_mul_of_hasDerivWithinAt`). The slope bound must be sharp: a
cutoff with slope `t / (ρ² - σ²)` would give `t σ / 2` instead of `σ / 2`.

For the real curvature `F = i F_a` of a large-parameter Seiberg–Witten solution in a flat chart,
`⟪ω, F⟫ / 2` is `(r / 8) (1 - |α|² + |β|²)` up to the forcing term
(`TauCeti.SeibergWitten.inner_div_two_eq_of_add_hodgeStar_eq`), and Taubes's coarse estimate for
the anti-self-dual part `F⁻` makes `f` and `g` comparable to the defect density. The inequality on
balls then becomes Taubes's differential inequality for the defect energy `E(σ)` of the balls,
`E(σ) ≤ (σ / 2) (1 + C₁ r^(-1/2)) E'(σ) + K σ⁴`
(`TauCeti.SeibergWitten.toReal_defectMeasure_closedBall_le_mul_deriv_add`), the flat-chart case
`C = 0` of the hypothesis
`E(σ) ≤ (σ / 2) (1 + C σ) (1 + C₁ r^(-1/2)) E'(σ) + K σ⁴`
of `TauCeti.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_ae_le`, where the factor
`1 + C σ` accounts for the curvature of the metric.

Integrals are against the volume of `V`; the orientation of `V` is the one of a positively
oriented unitary frame `e`, `J e₀ = e₁`, `J e₂ = e₃`.

## Main results

* `TauCeti.integral_mul_inner_kahlerForm_eq`: the monotonicity identity.
* `TauCeti.integral_mul_inner_kahlerForm_le`: the monotonicity inequality for nonincreasing
  cutoffs.
* `TauCeti.setIntegral_closedBall_sub_le_mul_sub`: the monotonicity inequality between two balls.
* `TauCeti.setIntegral_closedBall_le_mul_of_hasDerivWithinAt`: the monotonicity inequality on
  balls, `∫_{B_σ} f ≤ (σ / 2) G'(σ)`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Module exteriorPower MeasureTheory ContinuousAlternatingMap Filter
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace AlmostComplexStructure

/-- **The radial primitive of the Kähler form**: for an orthogonal `J`, the one-form
`λₓ(v) = ω(x, v) / 2 = ⟪J x, v⟫ / 2` (`ContinuousLinearMap.liouvilleFormCLM`) has `dλ = ω`. -/
theorem extDeriv_liouvilleFormCLM_symplecticForm {J : AlmostComplexStructure V}
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (x : V) :
    extDeriv (ContinuousLinearMap.liouvilleFormCLM
      (J.symplecticForm hJ).toBilinForm.toContinuousBilinearMap) x =
        alternatingFormEquiv V 2 J.kahlerForm := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply_of_skew _ two_ne_zero
    (fun v w ↦ by simp [real_inner_comm w, inner_apply_left hJ]) x v,
    alternatingFormEquiv_apply, hv, inner_kahlerForm_ιMulti hJ]
  simp

end AlmostComplexStructure

variable [Fact (finrank ℝ V = 4)]
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V} {o : Orientation ℝ V (Fin 4)}
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o)

open AlmostComplexStructure

variable [MeasurableSpace V] [BorelSpace V]

include h₀ h₂ in
/-- **The monotonicity identity.** For a closed `C¹` two-form `F` on a Hermitian four-space and
a compactly supported `C¹` function `φ`,

`∫ φ(‖x‖²) ⟪ω, F⟫ = ∫ φ'(‖x‖²) (F(x, J x) - ‖x‖² ⟪ω, F⟫)`,

where `ω` is the Kähler form and `F` is paired with `ω` as a two-vector. -/
theorem integral_mul_inner_kahlerForm_eq {F : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hF : ContDiff ℝ 1 F)
    (hdF : ∀ x, extDeriv F x = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, φ (‖x‖ ^ 2) * ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ =
      ∫ x, deriv φ (‖x‖ ^ 2) * (F x ![x, J x] -
        ‖x‖ ^ 2 * ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫) := by
  have hJ := inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hkl : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  -- The radial primitive `λₓ(v) = ω(x, v) / 2` of the Kähler form, with `dλ = ω`.
  set B := (J.symplecticForm hJ).toBilinForm.toContinuousBilinearMap
  have hB (v w : V) : B v w = ⟪J v, w⟫ := by simp [B]
  set lam := ContinuousLinearMap.liouvilleFormCLM B
  -- The cutoff `g(x) = φ(‖x‖²)`, with `dg = 2 φ'(‖x‖²) ⟪x, ·⟫`, so
  -- `λ ∧ dg = φ'(‖x‖²) (J x)^♭ ∧ x^♭`.
  set g : V → ℝ := fun x ↦ φ (‖x‖ ^ 2)
  have hg : ContDiff ℝ 1 g := hφ.comp (contDiff_norm_sq ℝ)
  have hdg (x : V) : wedge (lam x) (ofSubsingleton ℝ V ℝ (0 : Fin 1) (fderiv ℝ g x)) =
      deriv φ (‖x‖ ^ 2) • wedge (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ (J x)))
        (ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ x)) := by
    have hd : HasFDerivAt g (deriv φ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
      (hφ.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [hd.fderiv]
    ext v
    rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm]
    simp only [wedge_apply_one_one, ContinuousLinearMap.liouvilleFormCLM_apply, hB, lam,
      ofSubsingleton_apply_apply, _root_.smul_apply, coe_innerSL_apply, smul_eq_mul, nsmul_eq_mul,
      Matrix.cons_val_fin_one, Nat.cast_ofNat]
    ring
  -- Integration by parts, `∫ dλ ∧ g F = ∫ λ ∧ d(g F)`, with `d(g F) = dg ∧ F` as `dF = 0`.
  have h := e.toBasis.integral_extDeriv_wedge_eq_integral_wedge_extDeriv (k := 1) (l := 2)
    (φ := lam) (ψ := g • F) (by norm_num) lam.contDiff (hg.smul hF)
    (hφc.comp_norm_sq).smul_right
  rw [OrthonormalBasis.addHaar_eq_volume] at h
  have hc (h' : 4 = 2 + 2) : (⇑e.toBasis ∘ Fin.cast h') = e ∘ finCongr (hkl.trans Fact.out) :=
    funext fun _ ↦ by simp
  rw [pow_one, neg_neg, one_mul] at h
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
    (h.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
  · rw [hc, extDeriv_liouvilleFormCLM_symplecticForm hJ, Pi.smul_apply', wedge_smul_right,
      smul_apply, smul_eq_mul,
      wedge_alternatingFormEquiv_kahlerForm_apply h₀ h₂ hkl]
  · dsimp only
    rw [extDeriv_function_smul (hg.differentiable one_ne_zero x) (hF.differentiable one_ne_zero x),
      hdF, smul_zero, zero_add]
    have hA : alternatizeUncurryFin ((fderiv ℝ g x).smulRight (F x)) =
        wedge (ofSubsingleton ℝ V ℝ (0 : Fin 1) (fderiv ℝ g x)) (F x) := by
      ext v
      rw [alternatizeUncurryFin_smulRight_apply_eq_wedge, Fin.cast_refl, Function.comp_id]
    have hassoc := wedge_assoc (lam x) (ofSubsingleton ℝ V ℝ (0 : Fin 1) (fderiv ℝ g x)) (F x)
      (e ∘ finCongr (hkl.trans Fact.out))
    have hcast : (e ∘ finCongr (hkl.trans Fact.out) : Fin (1 + (1 + 2)) → V) =
        (e ∘ finCongr (hkl.trans Fact.out)) ∘ Fin.cast (Nat.add_assoc 1 1 2).symm :=
      funext fun _ ↦ by simp
    rw [hc, hA, hcast, ← hassoc, hdg, wedge_smul_left, smul_apply,
      smul_eq_mul, wedge_wedge_ofSubsingleton_innerSL_apply h₀ h₂ hkl]

include h₀ h₂ hkl he in
/-- **The monotonicity inequality.** For a closed `C¹` two-form `F` on a Hermitian four-space and
a compactly supported `C¹` function `φ` nonincreasing on `[0, ∞)`,

`∫ φ(‖x‖²) ⟪ω, F⟫ ≤ ∫ (-φ'(‖x‖²)) ‖x‖² (⟪ω, F⟫ / 2 + ‖F⁻‖ / √2)`,

where `ω` is the Kähler form, `F` is paired with `ω` as a two-vector and
`F⁻ = (F - ⋆F) / 2` is its anti-self-dual part. -/
theorem integral_mul_inner_kahlerForm_le {F : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hF : ContDiff ℝ 1 F)
    (hdF : ∀ x, extDeriv F x = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφ' : ∀ t, 0 ≤ t → deriv φ t ≤ 0) :
    ∫ x, φ (‖x‖ ^ 2) * ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ ≤
      ∫ x, -deriv φ (‖x‖ ^ 2) * ‖x‖ ^ 2 *
        (⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 +
          ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ / √2) := by
  rw [integral_mul_inner_kahlerForm_eq h₀ h₂ hF hdF hφ hφc]
  -- Both integrands are continuous and vanish outside the support of `x ↦ φ'(‖x‖²)`.
  have := hφ.continuous_deriv le_rfl
  have hcc : HasCompactSupport fun x : V ↦ deriv φ (‖x‖ ^ 2) := hφc.deriv.comp_norm_sq
  have hFc := hF.continuous
  have hJc : Continuous fun x : V ↦ J x := J.toLinearMap.continuous_of_finiteDimensional
  have hF₂ : Continuous fun x ↦ (alternatingFormEquiv V 2).symm (F x) :=
    (alternatingFormEquiv V 2).symm.toLinearMap.continuous_of_finiteDimensional.comp hFc
  have hS : Continuous fun x ↦ o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)) :=
    (o.hodgeStar hkl).toLinearMap.continuous_of_finiteDimensional.comp hF₂
  refine integral_mono (Continuous.integrable_of_hasCompactSupport (by fun_prop) hcc.mul_right)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) hcc.neg.mul_right.mul_right)
    fun x ↦ ?_
  set F₂ := (alternatingFormEquiv V 2).symm (F x)
  -- Pointwise, `F(x, J x) = B(x, x) ≥ (⟪ω, F⟫ / 2 - ‖F⁻‖ / √2) ‖x‖²`.
  have hBx : J.hermitianForm F₂ x x = F x ![x, J x] := by
    rw [hermitianForm_apply_self, inner_alternatingFormEquiv_symm_ιMulti]
  have hb := (abs_le.1 (abs_hermitianForm_apply_self_sub_le h₀ h₂ hkl he F₂ x)).1
  rw [hBx] at hb
  have hd : 0 ≤ -deriv φ (‖x‖ ^ 2) := neg_nonneg.2 (hφ' _ (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left hb hd]

/-! ### From radial cutoffs to balls -/

include h₀ h₂ hkl he in
/-- The monotonicity inequality about a centre `x₀`, between integrable functions `L` and `R`
that bound its two integrands pointwise. -/
private theorem integral_le_integral_of_le_cutoff {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiff ℝ 1 F) (hdF : ∀ x, extDeriv F x = 0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφ' : ∀ t, 0 ≤ t → deriv φ t ≤ 0) {x₀ : V} {L R : V → ℝ}
    (hLi : Integrable L) (hRi : Integrable R)
    (hL : ∀ x, L x ≤ φ (‖x - x₀‖ ^ 2) * ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫)
    (hR : ∀ x, -deriv φ (‖x - x₀‖ ^ 2) * ‖x - x₀‖ ^ 2 *
      (⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 +
        ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ / √2) ≤ R x) :
    ∫ x, L x ≤ ∫ x, R x := by
  -- Apply the monotonicity inequality to the translate `z ↦ F (x₀ + z)`.
  have hF' : ContDiff ℝ 1 fun z ↦ F (x₀ + z) := hF.comp (contDiff_const.add contDiff_id)
  have hdF' (z : V) : extDeriv (fun z ↦ F (x₀ + z)) z = 0 := by
    have := extDeriv_comp_add_smul x₀ (1 : ℝ) F z
    simp only [one_smul] at this
    rw [this, hdF]
  have hFc : Continuous fun z ↦ F (x₀ + z) := hF'.continuous
  have hF₂ : Continuous fun z ↦ (alternatingFormEquiv V 2).symm (F (x₀ + z)) :=
    (alternatingFormEquiv V 2).symm.toLinearMap.continuous_of_finiteDimensional.comp hFc
  have hS : Continuous fun z ↦ o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F (x₀ + z))) :=
    (o.hodgeStar hkl).toLinearMap.continuous_of_finiteDimensional.comp hF₂
  have := hφ.continuous_deriv le_rfl
  have := hφ.continuous
  calc ∫ x, L x = ∫ z, L (x₀ + z) := (integral_add_left_eq_self L x₀).symm
    _ ≤ _ := integral_mono (hLi.comp_add_left x₀)
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) hφc.comp_norm_sq.mul_right)
        fun z ↦ by simpa using hL (x₀ + z)
    _ ≤ _ := integral_mul_inner_kahlerForm_le h₀ h₂ hkl he hF' hdF' hφ hφc hφ'
    _ ≤ ∫ z, R (x₀ + z) := integral_mono (Continuous.integrable_of_hasCompactSupport
        (by fun_prop) hφc.deriv.comp_norm_sq.neg.mul_right.mul_right) (hRi.comp_add_left x₀)
        fun z ↦ by simpa using hR (x₀ + z)
    _ = ∫ x, R x := integral_add_left_eq_self R x₀

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] [MeasurableSpace V]
  [BorelSpace V] in
/-- The cutoff integrand dominates `1_{B_σ} (f + c) - c 1_{B_ρ}`, for a profile `φ` with values in
`[0, 1]`, equal to one on `B_σ` and vanishing off `B_ρ`, when `-c ≤ f ≤ k` on `B_ρ`. -/
private theorem indicator_sub_le_mul {f k : V → ℝ} {p : ℝ} {x₀ x : V} {σ ρ c : ℝ} (hσρ : σ < ρ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hone : ‖x - x₀‖ ≤ σ → p = 1) (hzero : ρ < ‖x - x₀‖ → p = 0)
    (hf : x ∈ Metric.closedBall x₀ ρ → f x ≤ k x)
    (hfc : x ∈ Metric.closedBall x₀ ρ → -c ≤ f x) (hc : 0 ≤ c) :
    (Metric.closedBall x₀ σ).indicator (fun x ↦ f x + c) x -
      c * (Metric.closedBall x₀ ρ).indicator (fun _ ↦ (1 : ℝ)) x ≤ p * k x := by
  rw [← dist_eq_norm] at hone hzero
  by_cases h₁ : x ∈ Metric.closedBall x₀ σ
  · have h₂ := Metric.closedBall_subset_closedBall hσρ.le h₁
    rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, hone h₁]
    linarith [hf h₂]
  by_cases h₂ : x ∈ Metric.closedBall x₀ ρ
  · rw [Set.indicator_of_notMem h₁, Set.indicator_of_mem h₂]
    nlinarith [hf h₂, hfc h₂]
  · rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂, hzero (not_le.1 h₂)]
    simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] [MeasurableSpace V]
  [BorelSpace V] in
/-- The slope integrand `q ‖x - x₀‖² h(x)`, with `0 ≤ q ≤ K` and `q = 0` unless
`σ < ‖x - x₀‖ < ρ`, is dominated by `K ρ² 1_{B_ρ \ B_σ} g` when `0 ≤ h ≤ g` there. -/
private theorem mul_le_mul_indicator {g : V → ℝ} {h q K : ℝ} {x₀ x : V} {σ ρ : ℝ} (hq₀ : 0 ≤ q)
    (hqK : q ≤ K) (hq : q ≠ 0 → σ < ‖x - x₀‖ ∧ ‖x - x₀‖ < ρ)
    (hg : x ∈ Metric.closedBall x₀ ρ → h ≤ g x) (hg₀ : x ∈ Metric.closedBall x₀ ρ → 0 ≤ g x) :
    q * ‖x - x₀‖ ^ 2 * h ≤
      K * ρ ^ 2 * (Metric.closedBall x₀ ρ \ Metric.closedBall x₀ σ).indicator g x := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
    by_cases hx : x ∈ Metric.closedBall x₀ ρ \ Metric.closedBall x₀ σ
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg (mul_nonneg (hq₀.trans hqK) (sq_nonneg ρ)) (hg₀ hx.1)
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨hlo, hhi⟩ := hq h0
  rw [← dist_eq_norm] at hlo hhi ⊢
  have hx : x ∈ Metric.closedBall x₀ ρ \ Metric.closedBall x₀ σ :=
    ⟨hhi.le, fun h ↦ (not_le.2 hlo) h⟩
  rw [Set.indicator_of_mem hx]
  have h₁ := mul_le_mul_of_nonneg_left (hg hx.1) (mul_nonneg hq₀ (sq_nonneg (dist x x₀)))
  have h₂ : q * dist x x₀ ^ 2 ≤ K * ρ ^ 2 :=
    mul_le_mul hqK (pow_le_pow_left₀ dist_nonneg hhi.le 2) (sq_nonneg _) (hq₀.trans hqK)
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (hg₀ hx.1))

include h₀ h₂ hkl he in
/-- **The monotonicity inequality on balls, at a positive scale.** Let `F` be a closed `C¹`
two-form on a Hermitian four-space, with Kähler form `ω` and anti-self-dual part `F⁻`, and let
`0 < σ < ρ`. Let `f` and `g` be integrable on the ball `B_ρ` about `x₀`, with `-c ≤ f ≤ ⟪ω, F⟫`,
`c ≥ 0`, and `0 ≤ g`, `⟪ω, F⟫ / 2 + ‖F⁻‖ / √2 ≤ g` there. Then

`∫_{B_σ} f - c (|B_ρ| - |B_σ|) ≤ ρ² / (2 σ (ρ - σ)) (∫_{B_ρ} g - ∫_{B_σ} g)`.

This is `TauCeti.integral_mul_inner_kahlerForm_le` for a radial cutoff equal to one on `B_σ`,
vanishing off `B_ρ`, nonincreasing in the radius, with slope at most `1 / (2 σ (ρ - σ))` in the
variable `‖x - x₀‖²`. As `ρ` decreases to `σ`, the right side tends to `σ / 2` times the
derivative of `ρ ↦ ∫_{B_ρ} g` (`TauCeti.setIntegral_closedBall_le_mul_of_hasDerivWithinAt`). -/
theorem setIntegral_closedBall_sub_le_mul_sub {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiff ℝ 1 F) (hdF : ∀ x, extDeriv F x = 0) {f g : V → ℝ} {x₀ : V} {σ ρ c : ℝ}
    (hσ : 0 < σ) (hσρ : σ < ρ) (hc : 0 ≤ c)
    (hfi : IntegrableOn f (Metric.closedBall x₀ ρ)) (hgi : IntegrableOn g (Metric.closedBall x₀ ρ))
    (hf : ∀ x ∈ Metric.closedBall x₀ ρ,
      f x ≤ ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫)
    (hfc : ∀ x ∈ Metric.closedBall x₀ ρ, -c ≤ f x)
    (hg : ∀ x ∈ Metric.closedBall x₀ ρ,
      ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 +
        ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ / √2 ≤ g x)
    (hg₀ : ∀ x ∈ Metric.closedBall x₀ ρ, 0 ≤ g x) :
    (∫ x in Metric.closedBall x₀ σ, f x) -
        c * (volume.real (Metric.closedBall x₀ ρ) - volume.real (Metric.closedBall x₀ σ)) ≤
      ρ ^ 2 / (2 * σ * (ρ - σ)) *
        ((∫ x in Metric.closedBall x₀ ρ, g x) - ∫ x in Metric.closedBall x₀ σ, g x) := by
  have hgap : 0 < 2 * σ * (ρ - σ) := by have := sub_pos.2 hσρ; positivity
  -- The radial profile `φ`, in the variable `‖x - x₀‖²`, with slope at most `1 / (2 σ (ρ - σ))`,
  -- which exceeds `1 / (ρ² - σ²)`.
  obtain ⟨φ, hφs, hφc, hφ01, hφ1, hφ0, hφd0, hφK, hφz⟩ := exists_contDiff_cutoff_abs_deriv_le
    (a := σ ^ 2) (b := ρ ^ 2) (by nlinarith) (K := ⟨(2 * σ * (ρ - σ))⁻¹, by positivity⟩)
    (inv_strictAnti₀ hgap (by nlinarith))
  have hsq {r : ℝ} (hr : 0 ≤ r) (x : V) : |‖x - x₀‖ ^ 2| ≤ r ^ 2 ↔ ‖x - x₀‖ ≤ r := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero
  have hsub : Metric.closedBall x₀ σ ⊆ Metric.closedBall x₀ ρ :=
    Metric.closedBall_subset_closedBall hσρ.le
  have hconst (r a : ℝ) : IntegrableOn (fun _ : V ↦ a) (Metric.closedBall x₀ r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hfc' : IntegrableOn (fun x ↦ f x + c) (Metric.closedBall x₀ σ) :=
    (hfi.mono_set hsub).add (hconst σ c)
  have hLi : Integrable fun x ↦ (Metric.closedBall x₀ σ).indicator (fun x ↦ f x + c) x -
      c * (Metric.closedBall x₀ ρ).indicator (fun _ ↦ (1 : ℝ)) x :=
    (hfc'.integrable_indicator measurableSet_closedBall).sub
    (((hconst ρ 1).integrable_indicator measurableSet_closedBall).const_mul c)
  have hRi : Integrable fun x ↦ (2 * σ * (ρ - σ))⁻¹ * ρ ^ 2 *
      (Metric.closedBall x₀ ρ \ Metric.closedBall x₀ σ).indicator g x :=
    ((hgi.mono_set Set.sdiff_subset).integrable_indicator
      (measurableSet_closedBall.diff measurableSet_closedBall)).const_mul _
  have key := integral_le_integral_of_le_cutoff h₀ h₂ hkl he hF hdF (hφs.of_le (by simp)) hφc hφd0
    hLi hRi (fun x ↦ indicator_sub_le_mul (k := fun x ↦
      ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫) hσρ (hφ01 ⟨_, rfl⟩).1 (hφ01 ⟨_, rfl⟩).2
      (fun h ↦ hφ1 _ ((hsq hσ.le x).2 h))
      (fun h ↦ hφ0 _ (not_lt.1 fun h' ↦ (not_le.2 h) ((hsq (hσ.trans hσρ).le x).1 h'.le)))
      (hf x) (hfc x) hc)
    (fun x ↦ mul_le_mul_indicator (neg_nonneg.2 (hφd0 _ (by positivity)))
      ((neg_le_abs _).trans (hφK _))
      (fun h ↦ by
        obtain ⟨hlo, hhi⟩ := hφz _ (neg_ne_zero.1 h)
        exact ⟨not_le.1 fun h' ↦ (not_lt.2 ((hsq hσ.le x).2 h')) hlo,
          not_le.1 fun h' ↦ (not_lt.2 (by
            rw [abs_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (hσ.trans hσρ).le h' 2)) hhi⟩)
      (hg x) (hg₀ x))
  rw [integral_sub (hfc'.integrable_indicator measurableSet_closedBall)
      (((hconst ρ 1).integrable_indicator measurableSet_closedBall).const_mul c),
    integral_indicator measurableSet_closedBall, integral_const_mul,
    integral_indicator measurableSet_closedBall, integral_add (hfi.mono_set hsub) (hconst σ c),
    setIntegral_const, setIntegral_const, integral_const_mul,
    integral_indicator (measurableSet_closedBall.diff measurableSet_closedBall),
    setIntegral_sdiff measurableSet_closedBall hgi hsub] at key
  simp only [smul_eq_mul] at key
  rw [div_eq_inv_mul]
  linarith

include h₀ h₂ hkl he in
/-- **The monotonicity inequality on balls.** Let `F` be a closed `C¹` two-form on a Hermitian
four-space, with Kähler form `ω` and anti-self-dual part `F⁻`, and let `0 < σ < R`. Let `f` and `g`
be integrable on the ball `B_R` about `x₀`, with `-c ≤ f ≤ ⟪ω, F⟫`, `c ≥ 0`, and
`0 ≤ ⟪ω, F⟫ / 2 + ‖F⁻‖ / √2 ≤ g` there. If `G(ρ) = ∫_{B_ρ} g` has right derivative `G'(σ)` at `σ`,
then

`∫_{B_σ} f ≤ (σ / 2) G'(σ)`.

Since `G` is nondecreasing, it is differentiable at almost every `σ`. For `f` and `g` comparable
to a density `d`, this is a differential inequality `E(σ) ≤ (σ / 2) E'(σ) + O(σ⁴)` for the
energy `E(σ) = ∫_{B_σ} d`, whose integration gives quadratic growth bounds for `E`. -/
theorem setIntegral_closedBall_le_mul_of_hasDerivWithinAt {F : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiff ℝ 1 F) (hdF : ∀ x, extDeriv F x = 0) {f g : V → ℝ} {x₀ : V} {σ R c e : ℝ}
    (hσ : 0 < σ) (hσR : σ < R) (hc : 0 ≤ c)
    (hfi : IntegrableOn f (Metric.closedBall x₀ R)) (hgi : IntegrableOn g (Metric.closedBall x₀ R))
    (hf : ∀ x ∈ Metric.closedBall x₀ R,
      f x ≤ ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫)
    (hfc : ∀ x ∈ Metric.closedBall x₀ R, -c ≤ f x)
    (hg : ∀ x ∈ Metric.closedBall x₀ R,
      ⟪J.kahlerForm, (alternatingFormEquiv V 2).symm (F x)⟫ / 2 +
        ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv V 2).symm (F x) -
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (F x)))‖ / √2 ≤ g x)
    (hg₀ : ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ g x)
    (hG : HasDerivWithinAt (fun ρ ↦ ∫ x in Metric.closedBall x₀ ρ, g x) e (Set.Ici σ) σ) :
    ∫ x in Metric.closedBall x₀ σ, f x ≤ σ / 2 * e := by
  set G := fun ρ ↦ ∫ x in Metric.closedBall x₀ ρ, g x
  set Vol := fun ρ ↦ volume.real (Metric.closedBall x₀ ρ)
  -- The volume of the balls is continuous in the radius.
  have hVol : ContinuousAt Vol σ := by
    have : ∀ᶠ ρ in nhds σ, Vol ρ = ρ ^ finrank ℝ V * volume.real (Metric.ball (0 : V) 1) :=
      (lt_mem_nhds hσ).mono fun ρ hρ ↦ Measure.addHaar_real_closedBall _ _ hρ.le
    refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm this)
    fun_prop
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl σ)).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 hG)
  have hl : Filter.Tendsto (fun ρ ↦ (∫ x in Metric.closedBall x₀ σ, f x) - c * (Vol ρ - Vol σ))
      (nhdsWithin σ (Set.Ioi σ)) (nhds (∫ x in Metric.closedBall x₀ σ, f x)) := by
    have := ((hVol.tendsto.sub_const (Vol σ)).const_mul c).const_sub
      (∫ x in Metric.closedBall x₀ σ, f x)
    simp only [sub_self, mul_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hr : Filter.Tendsto (fun ρ ↦ ρ ^ 2 / (2 * σ) * slope G σ ρ)
      (nhdsWithin σ (Set.Ioi σ)) (nhds (σ ^ 2 / (2 * σ) * e)) :=
    (((continuous_pow 2).div_const _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      hslope
  have hσe : σ ^ 2 / (2 * σ) * e = σ / 2 * e := by field_simp
  rw [← hσe]
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsGT hσR] with ρ hρ
  have hsub : Metric.closedBall x₀ ρ ⊆ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall hρ.2.le
  have key := setIntegral_closedBall_sub_le_mul_sub h₀ h₂ hkl he hF hdF hσ hρ.1 hc
    (hfi.mono_set hsub) (hgi.mono_set hsub) (fun x hx ↦ hf x (hsub hx))
    (fun x hx ↦ hfc x (hsub hx)) (fun x hx ↦ hg x (hsub hx)) (fun x hx ↦ hg₀ x (hsub hx))
  have hρσ : ρ - σ ≠ 0 := (sub_pos.2 hρ.1).ne'
  have : ρ ^ 2 / (2 * σ * (ρ - σ)) * (G ρ - G σ) = ρ ^ 2 / (2 * σ) * slope G σ ρ := by
    rw [slope_def_field]
    field_simp
  exact key.trans_eq this

end TauCeti
