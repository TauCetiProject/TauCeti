/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Swap
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Measure.Haar.MultHaar.HeightIntegral
import TauCeti.MeasureTheory.Measure.Haar.MultHaar.PrefixIntegral

/-!
# From mean representations to the K-method

Splitting an intersection-valued mean representation at a positive scale bounds the
K-functional by a prefix integral in the first endpoint and a tail integral in the second.
The weighted Hardy inequalities then control the K-method norm by the two weighted norms
of a representation with the same exponent. Taking the infimum over representations gives
the continuous inclusion of the diagonal second mean domain into the K-method domain.
Together with the reverse bound
`TauCeti.CompatibleCouple.secondMean_le_one_add_exp_one_mul_kMethodENorm`, the domain of the
diagonal second mean is the K-method space
(`TauCeti.CompatibleCouple.secondMeanDomain_eq_kMethod`), and the identity of the sum space is a
continuous linear isomorphism between the second mean space and the real interpolation space
(`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`).

For unequal exponents let `0 < θ < 1`, `1 ≤ p₀ < ∞`, `1 ≤ p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, and suppose that `(1 - θ) p ≥ 1` or `θ p ≥ 1`; the first holds
for every `p₀` when `p₁ = ∞`, and their union includes every finite `p ≥ 2`.
A mean representation `u` of `x` then gives
`‖x‖_{θ,p} ≤ 2 θ ^ (θ - 1) (1 - θ) ^ (-θ) ‖t ^ (-θ) u‖_{L^{p₀}(X₀)} ^ (1 - θ)
‖t ^ (1 - θ) u‖_{L^{p₁}(X₁)} ^ θ`
(`TauCeti.CompatibleCouple.IsMeanRepresentation.kMethodENorm_le_mul_rpow_mul_rpow`), so the
`K`-method norm is at most `2 max(θ⁻¹, (1 - θ)⁻¹)` times the second mean with exponents `p₀` and
`p₁` (`TauCeti.CompatibleCouple.kMethodENorm_le_secondMean_of_one_le_mul`), and elements of finite
second mean lie in `(X₀, X₁)_{θ,p}`
(`TauCeti.CompatibleCouple.mem_kMethod_of_secondMean_lt_top_of_one_le_mul`). For `p₁ = ∞` this is
`TauCeti.CompatibleCouple.kMethodENorm_le_secondMean_top`, where `p₀ = ∞` is the diagonal case;
with the reverse bound
`TauCeti.CompatibleCouple.secondMean_top_le_four_mul_exp_one_mul_kMethodENorm` the domain of the
second mean with exponents `p₀` and `∞` is then the `K`-method space
(`TauCeti.CompatibleCouple.secondMeanDomain_top_eq_kMethod`).

For unequal exponents the split point depends on `t`. With the prefix integrals
`a(s) = ∫₀ˢ ‖u(r)‖_{X₀} dr / r` and the tail integrals `b(s) = ∫ₛ^∞ ‖u(r)‖_{X₁} dr / r`, every
`s` with `t b(s) ≤ a(s)` gives `K(t, x) ≤ 2 a(s)`. There need not be a first such `s`, so the
split approaches from above the supremum `s'` of the scales `s > 0` with `a(s) < t b(s)`, where
the right-continuity of `a` gives `K(t, x) ≤ 2 a(s')`
(`TauCeti.rpow_le_mul_setLIntegral_of_le_two_mul`). Writing `a(s') ^ p` as an integral of
`a ^ (p - 1)` and exchanging the integrals in `t` and `r`
(`TauCeti.lintegral_rpow_mul_setLIntegral_le`) bound `‖x‖_{θ,p} ^ p` by
`2 ^ p θ⁻¹ ∫ (r ^ (-θ) a(r)) ^ (Q - 1) r ^ (-θ) ‖u(r)‖_{X₀} (r ^ (1 - θ) b(r)) ^ (θ p) dr / r`
with `Q = (1 - θ) p`. Since `Q / p₀ + θ p / p₁ = 1`, Hölder's inequality with three factors
(`TauCeti.lintegral_rpow_sub_one_mul_mul_rpow_le`) and the prefix and tail Hardy inequalities
bound this integral
(`TauCeti.lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_mul_setLIntegral_Ici_rpow_le`); the
condition `Q ≥ 1` is what lets Hölder's inequality treat the power of
`r ^ (-θ) a(r)`. Endpoint reversal supplies the same bound when `θ p ≥ 1`. The case where
both `(1 - θ) p < 1` and `θ p < 1` is not covered here.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [CompleteSpace X₀] [CompleteSpace X₁]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {u : ℝ → C.inter} {x : C.SumSpace}

/-- Splitting a mean representation over a measurable set gives a decomposition in the two
endpoints, bounded by the corresponding integrals of endpoint norms. The right side may be
infinite; no global endpoint integrability is required. -/
theorem IsMeanRepresentation.ofReal_kFunctional_le (hu : C.IsMeanRepresentation u x)
    {t : ℝ} (ht : 0 < t) {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal (C.kFunctional t x) ≤
      (∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
        ENNReal.ofReal t * ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar := by
  by_cases hfin : (∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
      ENNReal.ofReal t * ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar = ∞
  · rw [hfin]; exact le_top
  have h₀ : IntegrableOn (fun r ↦ C.interFst (u r)) s multHaar :=
    ⟨C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 (ENNReal.add_ne_top.1 hfin).1)⟩
  have h₁ : IntegrableOn (fun r ↦ C.interSnd (u r)) sᶜ multHaar :=
    ⟨C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (ENNReal.lt_top_of_mul_ne_top_right
        (ENNReal.add_ne_top.1 hfin).2 (ENNReal.ofReal_pos.2 ht).ne')⟩
  have hdecomp :
      C.fstToSum (∫ r in s, C.interFst (u r) ∂multHaar) +
        C.sndToSum (∫ r in sᶜ, C.interSnd (u r) ∂multHaar) = x := by
    have hfst := (C.fstToSum.restrictScalars ℝ).integral_comp_comm h₀
    have hsnd := (C.sndToSum.restrictScalars ℝ).integral_comp_comm h₁
    simp only [ContinuousLinearMap.coe_restrictScalars', ← C.fstToSum_interFst] at hfst hsnd
    rw [← hfst, ← hsnd]
    exact (integral_add_compl hs hu.integrable).trans hu.integral_eq
  calc ENNReal.ofReal (C.kFunctional t x)
      ≤ ‖∫ r in s, C.interFst (u r) ∂multHaar‖ₑ +
          ENNReal.ofReal t * ‖∫ r in sᶜ, C.interSnd (u r) ∂multHaar‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ht.le,
          ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (kFunctional_le ht.le hdecomp)
    _ ≤ _ := add_le_add (eNorm_integral_le_lintegral_eNorm _)
      (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _)

/-- The K-functional at `t` is bounded by the prefix integral of the first endpoint norm up to
any split point `s` plus `t` times the tail integral of the second endpoint norm from `s` on, for
any mean representation. -/
theorem IsMeanRepresentation.ofReal_kFunctional_le_prefix_add_tail
    (hu : C.IsMeanRepresentation u x) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ENNReal.ofReal (C.kFunctional t x) ≤
      (∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
        ENNReal.ofReal t * ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar := by
  have hprefix : (Iic s : Set ℝ) =ᵐ[multHaar] Ioc 0 s :=
    ae_pos_multHaar.mono fun r hr ↦ by simp [hr]
  calc ENNReal.ofReal (C.kFunctional t x)
      ≤ (∫⁻ r in Iic s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
          ENNReal.ofReal t * ∫⁻ r in (Iic s)ᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar :=
        hu.ofReal_kFunctional_le ht measurableSet_Iic
    _ ≤ _ := by
      rw [setLIntegral_congr hprefix, compl_Iic]
      exact add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set (μ := multHaar)
        (f := fun r ↦ ‖C.interSnd (u r)‖ₑ) Ioi_subset_Ici_self) _)

/-- A mean representation with a common exponent `p ≥ 1` controls the K-method norm by
`θ⁻¹` times its first weighted norm plus `(1 - θ)⁻¹` times its second weighted norm.
This includes `p = ∞` and allows either weighted norm to be infinite. -/
theorem IsMeanRepresentation.kMethodENorm_le (hu : C.IsMeanRepresentation u x)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p u +
      ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p u := by
  let P := fun t ↦ ENNReal.ofReal (t ^ (-θ)) *
    ∫⁻ r in Ioc 0 t, ‖C.interFst (u r)‖ₑ ∂multHaar
  let Q := fun t ↦ ENNReal.ofReal (t ^ (1 - θ)) *
    ∫⁻ r in Ici t, ‖C.interSnd (u r)‖ₑ ∂multHaar
  calc C.kMethodENorm θ p x ≤ eLpNorm (P + Q) p multHaar := by
        rw [kMethodENorm_def]
        apply eLpNorm_mono_eNorm_ae (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x)
        filter_upwards [ae_pos_multHaar] with t ht
        have hpow : t ^ (-θ) * t = t ^ (1 - θ) := by
          rw [← Real.rpow_add_one ht.ne']
          congr 1
          ring
        simpa [P, Q, eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
          Real.eNorm_of_nonneg (kFunctional_nonneg ht.le), mul_add, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hpow] using
          mul_le_mul_right (hu.ofReal_kFunctional_le_prefix_add_tail ht t)
            (ENNReal.ofReal (t ^ (-θ)))
    _ ≤ eLpNorm P p multHaar + eLpNorm Q p multHaar := eLpNorm_add_le hp
    _ ≤ _ := by
      exact add_le_add
        ((eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ.1 hp
          (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm).trans_eq
            (congrArg (ENNReal.ofReal θ⁻¹ * ·) (meanENormFst_eq_eLpNorm_eNorm θ p u).symm))
        ((eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le (sub_pos.2 hθ.2) hp
          (C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm).trans_eq
            (congrArg (ENNReal.ofReal (1 - θ)⁻¹ * ·) (meanENormSnd_eq_eLpNorm_eNorm θ p u).symm))

/-- The K-method norm is controlled by the diagonal second mean, uniformly over all
`1 ≤ p ≤ ∞`, with constant `θ⁻¹ + (1 - θ)⁻¹`. -/
theorem kMethodENorm_le_secondMean (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (θ⁻¹ + (1 - θ)⁻¹) * C.secondMean θ p p x := by
  have hθ1 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hpos : 0 < θ⁻¹ + (1 - θ)⁻¹ := add_pos (inv_pos.2 hθ.1) (inv_pos.2 hθ1)
  rw [secondMean_def, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hpos).ne'
    ENNReal.ofReal_ne_top]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hu ↦ (hu.kMethodENorm_le hθ hp).trans ?_
  rw [ENNReal.ofReal_add (inv_nonneg.2 hθ.1.le) (inv_nonneg.2 hθ1.le), add_mul]
  exact add_le_add (mul_le_mul_right (le_max_left _ _) _)
    (mul_le_mul_right (le_max_right _ _) _)

/-- Finite diagonal second mean implies membership in the real K-method space, including
at the infinite exponent. -/
theorem mem_kMethod_of_secondMean_lt_top (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hx : C.secondMean θ p p x < ∞) : x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 ((kMethodENorm_le_secondMean hθ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

/-- For `0 < θ < 1` and `1 ≤ p ≤ ∞`, an element of the sum space has finite diagonal second mean
exactly when it lies in the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMean_lt_top_iff_mem_kMethod (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    C.secondMean θ p p x < ⊤ ↔ x ∈ C.kMethod θ p :=
  ⟨mem_kMethod_of_secondMean_lt_top hθ hp, secondMean_lt_top_of_mem_kMethod hθ hp⟩

variable (C) in
/-- For `0 < θ < 1` and `1 ≤ p ≤ ∞`, the domain of the diagonal second mean is the real
interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMeanDomain_eq_kMethod (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    C.secondMeanDomain θ p p = C.kMethod θ p :=
  Submodule.ext fun _ ↦ mem_secondMeanDomain_iff.trans (secondMean_lt_top_iff_mem_kMethod hθ hp)

/-! ### Unequal exponents -/

/-- The constant of `IsMeanRepresentation.kMethodENorm_le_mul_rpow_mul_rpow`: with `Q = (1 - θ) P`,
both sides are `2 ^ P θ ^ (-Q) (1 - θ) ^ (-θ P) α ^ Q β ^ (θ P)`. -/
private theorem two_rpow_mul_mul_eq_rpow {θ α β P Q : ℝ} (hθ : θ ∈ Ioo 0 1) (hα : 0 < α)
    (hβ : 0 < β) (hP : 0 < P) (hQP : Q = (1 - θ) * P) :
    2 ^ P * ENNReal.ofReal P * (ENNReal.ofReal (θ * P)⁻¹ *
        ((ENNReal.ofReal θ⁻¹ * ENNReal.ofReal α) ^ (Q - 1) * ENNReal.ofReal α *
          (ENNReal.ofReal (1 - θ)⁻¹ * ENNReal.ofReal β) ^ (θ * P))) =
      (ENNReal.ofReal (2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ)) * ENNReal.ofReal α ^ (1 - θ) *
        ENNReal.ofReal β ^ θ) ^ P := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  have hreal : 2 ^ P * P * ((θ * P)⁻¹ * ((θ⁻¹ * α) ^ (Q - 1) * α * ((1 - θ)⁻¹ * β) ^ (θ * P))) =
      (2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ) * α ^ (1 - θ) * β ^ θ) ^ P := by
    have hR : (2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ) * α ^ (1 - θ) * β ^ θ) ^ P =
        2 ^ P * (θ ^ Q)⁻¹ * ((1 - θ) ^ (θ * P))⁻¹ * α ^ Q * β ^ (θ * P) := by
      have hexp_θ : (θ - 1) * P = -Q := by rw [hQP]; ring
      simp (disch := positivity) only [Real.mul_rpow, ← Real.rpow_mul hθ0.le,
        ← Real.rpow_mul hθ1'.le, ← Real.rpow_mul hα.le, ← Real.rpow_mul hβ.le,
        hexp_θ, ← hQP, Real.rpow_neg, Real.inv_rpow]
    rw [hR]
    simp (disch := positivity) only [Real.mul_rpow, Real.inv_rpow, Real.rpow_sub_one]
    field_simp
  -- Lift `hreal` to `ℝ≥0∞`, splitting the coercions of products and powers on both sides.
  have h := congrArg ENNReal.ofReal hreal
  simp (disch := positivity) only [ENNReal.ofReal_mul, ← ENNReal.ofReal_rpow_of_pos,
    ENNReal.ofReal_ofNat] at h ⊢
  exact h

/-- **The balanced split at one height.** For `t > 0` and `P ≥ 1`, with the prefix integrals
`a(s) = ∫₀ˢ ‖u(r)‖_{X₀} dr / r`, finite and not all zero, and tail integrals
`b(s) = ∫ₛ^∞ ‖u(r)‖_{X₁} dr / r` tending to `0`,
`(t ^ (-θ) K(t, x)) ^ P ≤ 2 ^ P P t ^ (-θ P) ∫ a ^ (P - 1) ‖u(r)‖_{X₀} dr / r`, integrated over the
`r > 0` with `a(r) < t b(r)`. -/
private theorem IsMeanRepresentation.eNorm_rpow_neg_mul_kFunctional_rpow_le
    (hu : C.IsMeanRepresentation u x) {θ P t : ℝ} (hP : 1 ≤ P) (ht : 0 < t)
    (hfin : ∀ s, ∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar ≠ ⊤) {s₁ : ℝ}
    (hs₁ : ∫⁻ r in Ioc 0 s₁, ‖C.interFst (u r)‖ₑ ∂multHaar ≠ 0)
    (hb0 : Tendsto (fun s ↦ ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar) atTop (𝓝 0)) :
    ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P ≤ 2 ^ P * ENNReal.ofReal P *
      (ENNReal.ofReal (t ^ (-(θ * P))) * ∫⁻ r in {r | 0 < r ∧
        ∫⁻ v in Ioc 0 r, ‖C.interFst (u v)‖ₑ ∂multHaar <
          ENNReal.ofReal t * ∫⁻ v in Ici r, ‖C.interSnd (u v)‖ₑ ∂multHaar},
        (∫⁻ v in Ioc 0 r, ‖C.interFst (u v)‖ₑ ∂multHaar) ^ (P - 1) * ‖C.interFst (u r)‖ₑ
          ∂multHaar) := by
  have hPpos : 0 < P := by linarith
  have hexp : -θ * P = -(θ * P) := by ring
  simp only [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
    Real.eNorm_of_nonneg (kFunctional_nonneg ht.le), ENNReal.mul_rpow_of_nonneg _ _ hPpos.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) hPpos.le,
    ← Real.rpow_mul ht.le, hexp]
  rw [mul_left_comm]
  have hlim : Tendsto (fun s ↦ ENNReal.ofReal t *
      ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hb0 (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨S, hS0, hSs₁, hS⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop s₁).and
      (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hs₁))))).exists
  -- Splitting at any `s > 0` with `t b(s) ≤ a(s)` gives `K(t, x) ≤ 2 a(s)`.
  refine mul_le_mul_right (rpow_le_mul_setLIntegral_of_le_two_mul
    (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm
    (antitone_setLIntegral_Ici _) hP
    ⟨S, hS0, hfin S, hS.le.trans (monotone_setLIntegral_Ioc _ _ hSs₁)⟩ fun s _ hs ↦ ?_) _
  exact (hu.ofReal_kFunctional_le_prefix_add_tail ht s).trans
    ((add_le_add le_rfl hs).trans_eq (two_mul _).symm)

/-- The endpoint case `p₁ = ∞` of the exponents: if `1 / p = (1 - θ) / p₀` with `1 ≤ p₀ < ∞` and
`θ < 1`, then `(1 - θ) p = p₀ ≥ 1`. -/
private theorem one_le_one_sub_mul_toReal_of_inv_eq {θ : ℝ} (hθ1 : θ < 1) {p₀ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) :
    1 ≤ (1 - θ) * p.toReal := by
  rw [eq_ofReal_toReal_div_of_inv_eq_mul_inv hp₀top hθ1 hp,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg (sub_pos.2 hθ1).le),
    mul_div_cancel₀ _ (sub_pos.2 hθ1).ne']
  simpa using ENNReal.toReal_mono hp₀top hp₀

/-- The exponents of `IsMeanRepresentation.kMethodENorm_le_mul_rpow_mul_rpow`: if
`1 / p = (1 - θ) / p₀ + θ / p₁` and `(1 - θ) p ≥ 1` with `0 < θ < 1`, then `p` is finite,
`p > 1`, and `(1 - θ) p / p₀ + θ p / p₁ = 1`. -/
private theorem one_lt_toReal_and_eq_one {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpθ : 1 ≤ (1 - θ) * p.toReal) :
    p ≠ ⊤ ∧ 1 < p.toReal ∧ (1 - θ) * p.toReal / p₀.toReal + θ * p.toReal * (p₁⁻¹).toReal = 1 := by
  have hPpos : 0 < p.toReal := pos_of_mul_pos_right (one_pos.trans_le hpθ) (sub_pos.2 hθ.2).le
  have hP1 : 1 < p.toReal := by nlinarith [mul_pos hθ.1 hPpos]
  have hptop : p ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hPpos).2.ne
  refine ⟨hptop, hP1, ?_⟩
  rw [ENNReal.toReal_inv]
  linear_combination one_sub_mul_toReal_div_add_mul_toReal_div_eq_one hp₀ hp₁
    (Ioo_subset_Icc_self hθ) hp hptop

/-- The `p`-th power of the `K`-method norm against a mean representation, before the constants
are collected: with `P = p.toReal`, `Q = (1 - θ) P ≥ 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and
finite weighted norms `A` and `B` of `u`, `‖x‖_{θ,p} ^ P ≤ 2 ^ P P (θ P)⁻¹ (θ⁻¹ A) ^ (Q - 1) A
((1 - θ)⁻¹ B) ^ (θ P)`. -/
private theorem IsMeanRepresentation.kMethodENorm_rpow_le (hu : C.IsMeanRepresentation u x)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpθ : 1 ≤ (1 - θ) * p.toReal)
    (hA0 : C.meanENormFst θ p₀ u ≠ 0) (hAtop : C.meanENormFst θ p₀ u ≠ ⊤)
    (hBtop : C.meanENormSnd θ p₁ u ≠ ⊤) :
    C.kMethodENorm θ p x ^ p.toReal ≤ 2 ^ p.toReal * ENNReal.ofReal p.toReal *
      (ENNReal.ofReal (θ * p.toReal)⁻¹ *
        ((ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p₀ u) ^ ((1 - θ) * p.toReal - 1) *
          C.meanENormFst θ p₀ u *
            (ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p₁ u) ^ (θ * p.toReal))) := by
  obtain ⟨hptop, hP1, hQP₀⟩ := one_lt_toReal_and_eq_one hθ (zero_lt_one.trans_le hp₀).ne'
    (zero_lt_one.trans_le hp₁).ne' hp hpθ
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  set P := p.toReal with hPdef
  have hPpos : 0 < P := by linarith
  -- The prefix integrals `a(s) = ∫₀ˢ ‖u(r)‖_{X₀} dr / r` are finite and not all zero; the tail
  -- integrals `b(s) = ∫ₛ^∞ ‖u(r)‖_{X₁} dr / r` are finite for `s > 0` and tend to zero.
  set ψ₀ : ℝ → ℝ≥0∞ := fun r ↦ ‖C.interFst (u r)‖ₑ
  set ψ₁ : ℝ → ℝ≥0∞ := fun r ↦ ‖C.interSnd (u r)‖ₑ
  have hψ₀ : AEMeasurable ψ₀ multHaar :=
    (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm
  have hψ₁ : AEMeasurable ψ₁ multHaar :=
    (C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm
  have hA : C.meanENormFst θ p₀ u =
      eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ₀ r) p₀ multHaar :=
    meanENormFst_eq_eLpNorm_eNorm θ p₀ u
  have hB : C.meanENormSnd θ p₁ u =
      eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (1 - θ)) * ψ₁ r) p₁ multHaar :=
    meanENormSnd_eq_eLpNorm_eNorm θ p₁ u
  have hfin := setLIntegral_Ioc_multHaar_ne_top hθ0 hp₀ (hA ▸ hAtop)
  have hψ0 : ¬ψ₀ =ᵐ[multHaar] 0 := fun h ↦ hA0 (by
    rw [hA, ← eLpNorm_zero (ε := ℝ≥0∞) (p := p₀) (μ := multHaar)]
    exact eLpNorm_congr_ae (h.mono fun r hr ↦ by simp [hr]))
  obtain ⟨s₁, hs₁⟩ := exists_setLIntegral_Ioc_multHaar_ne_zero hψ₀ hψ0
  set b : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ici s, ψ₁ r ∂multHaar
  have hbfin (r : ℝ) (hr : 0 < r) : b r ≠ ⊤ :=
    setLIntegral_Ici_multHaar_ne_top hθ1' hp₁ (hB ▸ hBtop) hr
  have hb0 : Tendsto b atTop (𝓝 0) :=
    multHaar.tendsto_setLIntegral_Ici_atTop (fun _ ↦ measurableSet_Ici) ψ₁ ⟨1, hbfin 1 one_pos⟩
  -- Integrate the balanced bound in `t`, exchange the integrals, and apply Hölder and Hardy.
  rw [kMethodENorm_def, ← lintegral_rpow_enorm_eq_eLpNorm_rpow
    (ENNReal.toReal_pos_iff.1 hPpos).1.ne' hptop
    (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x), ← hPdef, hA, hB]
  calc ∫⁻ t, ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P ∂multHaar
      ≤ ∫⁻ t, 2 ^ P * ENNReal.ofReal P * (ENNReal.ofReal (t ^ (-(θ * P))) *
          ∫⁻ r in {r | 0 < r ∧ ∫⁻ v in Ioc 0 r, ψ₀ v ∂multHaar < ENNReal.ofReal t * b r},
            (∫⁻ v in Ioc 0 r, ψ₀ v ∂multHaar) ^ (P - 1) * ψ₀ r ∂multHaar) ∂multHaar := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos_multHaar] with t ht
        exact hu.eNorm_rpow_neg_mul_kFunctional_rpow_le hP1.le ht hfin hs₁ hb0
    _ = 2 ^ P * ENNReal.ofReal P * ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P))) *
          ∫⁻ r in {r | 0 < r ∧ ∫⁻ v in Ioc 0 r, ψ₀ v ∂multHaar < ENNReal.ofReal t * b r},
            (∫⁻ v in Ioc 0 r, ψ₀ v ∂multHaar) ^ (P - 1) * ψ₀ r ∂multHaar ∂multHaar :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hPpos.le ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top)
    _ ≤ _ := mul_le_mul_right ((lintegral_rpow_mul_setLIntegral_le hψ₀ hθ0
          (antitone_setLIntegral_Ici ψ₁).measurable hPpos rfl).trans (mul_le_mul_right
            (lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_mul_setLIntegral_Ici_rpow_le hθ0 hθ1'
              hp₀ hp₀top hp₁ hψ₀ hψ₁ hpθ (by positivity) hQP₀) _)) _

/-- **The K-method norm against a mean representation.** Let `0 < θ < 1`, `1 ≤ p₀ < ∞`,
`1 ≤ p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, with `(1 - θ) p ≥ 1`. If `x = ∫ u(t) dt / t`,
then
`‖x‖_{θ,p} ≤ 2 θ ^ (θ - 1) (1 - θ) ^ (-θ) ‖t ^ (-θ) u‖_{L^{p₀}(X₀)} ^ (1 - θ)
‖t ^ (1 - θ) u‖_{L^{p₁}(X₁)} ^ θ`.
The condition `(1 - θ) p ≥ 1` holds for instance when `p₁ = ∞`, or when `p ≥ (1 - θ)⁻¹`. -/
private theorem IsMeanRepresentation.kMethodENorm_le_mul_rpow_mul_rpow_of_one_le_mul
    (hu : C.IsMeanRepresentation u x)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpθ : 1 ≤ (1 - θ) * p.toReal) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ)) *
      C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hP : 0 < p.toReal := by nlinarith [ENNReal.toReal_nonneg (a := p)]
  set A := C.meanENormFst θ p₀ u with hAdef
  set B := C.meanENormSnd θ p₁ u with hBdef
  have hK₀ : 0 < 2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ) := by positivity
  -- If one weighted norm vanishes, so does `x`; if one is infinite, so is the bound.
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff hp₀0).1 hA0), kMethodENorm_zero]
    exact zero_le
  rcases eq_or_ne B 0 with hB0 | hB0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormSnd_eq_zero_iff hp₁0).1 hB0), kMethodENorm_zero]
    exact zero_le
  have hAθ : A ^ (1 - θ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hA0, not_lt.2 hθ1'.le]
  have hBθ : B ^ θ ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hB0, not_lt.2 hθ0.le]
  rcases eq_or_ne A ⊤ with hAtop | hAtop
  · rw [hAtop, ENNReal.top_rpow_of_pos hθ1', ENNReal.mul_top (ENNReal.ofReal_pos.2 hK₀).ne',
      ENNReal.top_mul hBθ]
    exact le_top
  rcases eq_or_ne B ⊤ with hBtop | hBtop
  · rw [hBtop, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top (mul_ne_zero
      (ENNReal.ofReal_pos.2 hK₀).ne' hAθ)]
    exact le_top
  obtain ⟨α, hα, hAα⟩ : ∃ α : ℝ, 0 < α ∧ A = ENNReal.ofReal α :=
    ⟨A.toReal, ENNReal.toReal_pos hA0 hAtop, (ENNReal.ofReal_toReal hAtop).symm⟩
  obtain ⟨β, hβ, hBβ⟩ : ∃ β : ℝ, 0 < β ∧ B = ENNReal.ofReal β :=
    ⟨B.toReal, ENNReal.toReal_pos hB0 hBtop, (ENNReal.ofReal_toReal hBtop).symm⟩
  -- The bound of `kMethodENorm_rpow_le` is the `p`-th power of the claimed right-hand side.
  have h := hu.kMethodENorm_rpow_le ⟨hθ0, hθ1⟩ hp₀ hp₀top hp₁ hp hpθ hA0 hAtop hBtop
  rw [← hAdef, ← hBdef, hAα, hBβ] at h
  rw [← ENNReal.rpow_le_rpow_iff hP, hAα, hBβ]
  exact h.trans_eq (two_rpow_mul_mul_eq_rpow ⟨hθ0, hθ1⟩ hα hβ hP rfl)

/-- **The K-method norm against a mean representation.** For `0 < θ < 1`, `1 ≤ p₀ < ∞`,
`1 ≤ p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, either `(1 - θ) p ≥ 1` or `θ p ≥ 1`
suffices for the bound
`‖x‖_{θ,p} ≤ 2 θ ^ (θ - 1) (1 - θ) ^ (-θ) ‖t ^ (-θ) u‖_{L^{p₀}(X₀)} ^ (1 - θ)
‖t ^ (1 - θ) u‖_{L^{p₁}(X₁)} ^ θ` for a mean representation `u` of `x`. -/
theorem IsMeanRepresentation.kMethodENorm_le_mul_rpow_mul_rpow (hu : C.IsMeanRepresentation u x)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpθ : 1 ≤ (1 - θ) * p.toReal ∨ 1 ≤ θ * p.toReal) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ)) *
      C.meanENormFst θ p₀ u ^ (1 - θ) * C.meanENormSnd θ p₁ u ^ θ := by
  rcases hpθ with hpθ | hpθ
  · exact hu.kMethodENorm_le_mul_rpow_mul_rpow_of_one_le_mul hθ hp₀ hp₀top hp₁ hp hpθ
  rcases eq_or_ne p₁ ⊤ with rfl | hp₁top
  · have hpexp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ := by simpa using hp
    exact hu.kMethodENorm_le_mul_rpow_mul_rpow_of_one_le_mul hθ hp₀ hp₀top le_top hp
      (one_le_one_sub_mul_toReal_of_inv_eq hθ.2 hp₀ hp₀top hpexp)
  have hθ' : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hθ.2, by linarith [hθ.1]⟩
  have hp' : p⁻¹ = ENNReal.ofReal (1 - (1 - θ)) * p₁⁻¹ +
      ENNReal.ofReal (1 - θ) * p₀⁻¹ := by simpa only [sub_sub_cancel, add_comm] using hp
  have h := hu.interSwap_comp_inv.kMethodENorm_le_mul_rpow_mul_rpow_of_one_le_mul
    hθ' hp₁ hp₁top hp₀ hp' (by simpa only [sub_sub_cancel] using hpθ)
  have hconst : 2 * (1 - θ) ^ (1 - θ - 1) * (1 - (1 - θ)) ^ (-(1 - θ)) =
      2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ) := by
    have he₀ : 1 - θ - 1 = -θ := by ring
    have he₁ : -(1 - θ) = θ - 1 := by ring
    rw [sub_sub_cancel, he₀, he₁]
    ring
  rw [hconst] at h
  simpa only [kMethodENorm_swap, meanENormFst_interSwap_comp_inv,
    meanENormSnd_interSwap_comp_inv, sub_sub_cancel, mul_right_comm] using h

/-- **The K-method norm is controlled by the second mean.** For `0 < θ < 1`, `1 ≤ p₀ < ∞`,
`1 ≤ p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁` with `(1 - θ) p ≥ 1` or `θ p ≥ 1`, the
`K`-method norm of `(X₀, X₁)_{θ,p}` is at most `2 max(θ⁻¹, (1 - θ)⁻¹)` times the second mean
with exponents `p₀` and `p₁`. -/
theorem kMethodENorm_le_secondMean_of_one_le_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p₁ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpθ : 1 ≤ (1 - θ) * p.toReal ∨ 1 ≤ θ * p.toReal) (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (2 * max θ⁻¹ (1 - θ)⁻¹) * C.secondMean θ p₀ p₁ x := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  have hm : 0 < 2 * max θ⁻¹ (1 - θ)⁻¹ :=
    mul_pos two_pos (lt_max_of_lt_left (inv_pos.2 hθ0))
  have hm' : ENNReal.ofReal (2 * max θ⁻¹ (1 - θ)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  -- A weighted geometric mean of `θ⁻¹` and `(1 - θ)⁻¹` is at most their maximum.
  have hconst : 2 * θ ^ (θ - 1) * (1 - θ) ^ (-θ) ≤ 2 * max θ⁻¹ (1 - θ)⁻¹ := by
    have h := rpow_mul_rpow_le_max (inv_nonneg.2 hθ0.le) (inv_nonneg.2 hθ1'.le) ⟨hθ0.le, hθ1.le⟩
    rw [Real.inv_rpow hθ0.le, Real.inv_rpow hθ1'.le, ← Real.rpow_neg hθ0.le,
      ← Real.rpow_neg hθ1'.le, neg_sub] at h
    linarith
  rw [secondMean_eq_iInf_mul ⟨hθ0, hθ1⟩ (zero_lt_one.trans_le hp₀).ne'
    (zero_lt_one.trans_le hp₁).ne', ENNReal.mul_iInf_of_ne hm' ENNReal.ofReal_ne_top]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hm' ENNReal.ofReal_ne_top]
  refine le_iInf fun hu ↦ (hu.kMethodENorm_le_mul_rpow_mul_rpow ⟨hθ0, hθ1⟩ hp₀ hp₀top hp₁ hp
    hpθ).trans ?_
  rw [mul_assoc (ENNReal.ofReal _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _

/-- For `0 < θ < 1`, `1 ≤ p₀ < ∞`, `1 ≤ p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁` with
`(1 - θ) p ≥ 1` or `θ p ≥ 1`, an element with finite second mean for the exponents `p₀` and `p₁`
lies in the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem mem_kMethod_of_secondMean_lt_top_of_one_le_mul {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp₁ : 1 ≤ p₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hpθ : 1 ≤ (1 - θ) * p.toReal ∨ 1 ≤ θ * p.toReal) (hx : C.secondMean θ p₀ p₁ x < ⊤) :
    x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 ((kMethodENorm_le_secondMean_of_one_le_mul hθ hp₀ hp₀top hp₁ hp hpθ x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

/-- **The K-method norm is controlled by the second mean with second exponent `∞`.** For
`0 < θ < 1`, `1 ≤ p₀ ≤ ∞` and `1 / p = (1 - θ) / p₀`, the `K`-method norm of `(X₀, X₁)_{θ,p}` is
at most `2 max(θ⁻¹, (1 - θ)⁻¹)` times the second mean with exponents `p₀` and `∞`. -/
theorem kMethodENorm_le_secondMean_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (2 * max θ⁻¹ (1 - θ)⁻¹) * C.secondMean θ p₀ ⊤ x := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  -- For `p₀ = ∞` also `p = ∞`, the diagonal case.
  rcases eq_or_ne p₀ ⊤ with rfl | hp₀top
  · obtain rfl : p = ⊤ := by simpa using hp
    refine (kMethodENorm_le_secondMean ⟨hθ0, hθ1⟩ le_top x).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    linarith [le_max_left θ⁻¹ (1 - θ)⁻¹, le_max_right θ⁻¹ (1 - θ)⁻¹]
  -- Otherwise `(1 - θ) p = p₀ ≥ 1`.
  refine kMethodENorm_le_secondMean_of_one_le_mul ⟨hθ0, hθ1⟩ hp₀ hp₀top le_top
    (by rw [ENNReal.inv_top, mul_zero, add_zero]; exact hp)
    (Or.inl (one_le_one_sub_mul_toReal_of_inv_eq hθ1 hp₀ hp₀top hp)) x

/-- For `0 < θ < 1`, `1 ≤ p₀ ≤ ∞` and `1 / p = (1 - θ) / p₀`, an element with finite second
mean for the exponents `p₀` and `∞` lies in the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem mem_kMethod_of_secondMean_top_lt_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹)
    (hx : C.secondMean θ p₀ ⊤ x < ⊤) : x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 ((kMethodENorm_le_secondMean_top hθ hp₀ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

variable (C) in
/-- For `0 < θ < 1`, `1 ≤ p₀ ≤ ∞` and `1 / p = (1 - θ) / p₀`, the domain of the second mean with
exponents `p₀` and `∞` is the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem secondMeanDomain_top_eq_kMethod {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) :
    C.secondMeanDomain θ p₀ ⊤ = C.kMethod θ p :=
  Submodule.ext fun _ ↦ mem_secondMeanDomain_iff.trans
    ⟨mem_kMethod_of_secondMean_top_lt_top hθ hp₀ hp,
      secondMean_top_lt_top_of_mem_kMethod hθ hp₀ hp⟩

namespace MeanSpace

variable {θ : ℝ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hθ : Fact (θ ∈ Ioo 0 1)]

/-- The bound `‖y‖_{θ,p} ≤ (θ⁻¹ + (1 - θ)⁻¹) ‖y‖` on the diagonal second mean space. -/
private theorem toReal_kMethodENorm_toSumₗ_le (y : C.MeanSpace θ p p) :
    (C.kMethodENorm θ p (toSumₗ y)).toReal ≤ (θ⁻¹ + (1 - θ)⁻¹) * ‖y‖ := by
  have hc : 0 ≤ θ⁻¹ + (1 - θ)⁻¹ :=
    add_nonneg (inv_nonneg.2 hθ.out.1.le) (inv_nonneg.2 (sub_pos.2 hθ.out.2).le)
  rw [norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (mem_secondMeanDomain_iff.1 (toSumₗ_mem y)).ne)
    (kMethodENorm_le_secondMean hθ.out hp.out _)

/-- The bound `secondMean θ p p z ≤ (1 + e) ‖z‖_{θ,p}` on the real interpolation space. -/
private theorem toReal_secondMean_toSumₗ_le (z : C.KMethodSpace θ p) :
    (C.secondMean θ p p (KMethodSpace.toSumₗ z)).toReal ≤ (1 + Real.exp 1) * ‖z‖ := by
  rw [KMethodSpace.norm_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 + Real.exp 1),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem z)).ne)
    (secondMean_le_one_add_exp_one_mul_kMethodENorm hθ.out hp.out _)

variable (C θ p) in
/-- The diagonal second mean space `MeanSpace θ p p` and the real interpolation space
`(X₀, X₁)_{θ,p}` are the same subspace of the sum space, with equivalent norms: the identity of the
sum space is a continuous linear isomorphism between them. -/
def equivKMethodSpace : C.MeanSpace θ p p ≃L[𝕜] C.KMethodSpace θ p :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun y := KMethodSpace.mk (toSumₗ y)
        (mem_kMethod_of_secondMean_lt_top hθ.out hp.out
          (mem_secondMeanDomain_iff.1 (toSumₗ_mem y)))
      invFun z := mk (KMethodSpace.toSumₗ z)
        (mem_secondMeanDomain_iff.2
          (secondMean_lt_top_of_mem_kMethod hθ.out hp.out (KMethodSpace.toSumₗ_mem z)))
      map_add' y z := KMethodSpace.ext (by simp [KMethodSpace.toSumₗ_mk])
      map_smul' c y := KMethodSpace.ext (by simp [KMethodSpace.toSumₗ_mk])
      left_inv y := ext (by simp [KMethodSpace.toSumₗ_mk])
      right_inv z := KMethodSpace.ext (by simp [toSumₗ_mk]) }
    (θ⁻¹ + (1 - θ)⁻¹) (1 + Real.exp 1)
    (fun y ↦ (KMethodSpace.norm_mk _ _).trans_le (toReal_kMethodENorm_toSumₗ_le y))
    (fun z ↦ (norm_mk _ _).trans_le (toReal_secondMean_toSumₗ_le z))

@[simp]
theorem toSumₗ_equivKMethodSpace (y : C.MeanSpace θ p p) :
    KMethodSpace.toSumₗ (equivKMethodSpace C θ p y) = toSumₗ y :=
  KMethodSpace.toSumₗ_mk (toSumₗ y) _

@[simp]
theorem toSumₗ_equivKMethodSpace_symm (z : C.KMethodSpace θ p) :
    toSumₗ ((equivKMethodSpace C θ p).symm z) = KMethodSpace.toSumₗ z :=
  toSumₗ_mk (KMethodSpace.toSumₗ z) _

/-- The norm of `(X₀, X₁)_{θ,p}` is at most `θ⁻¹ + (1 - θ)⁻¹` times the diagonal second mean. -/
theorem norm_equivKMethodSpace_le (y : C.MeanSpace θ p p) :
    ‖equivKMethodSpace C θ p y‖ ≤ (θ⁻¹ + (1 - θ)⁻¹) * ‖y‖ := by
  rw [KMethodSpace.norm_def, toSumₗ_equivKMethodSpace]
  exact toReal_kMethodENorm_toSumₗ_le y

/-- The diagonal second mean is at most `1 + e` times the norm of `(X₀, X₁)_{θ,p}`. -/
theorem norm_equivKMethodSpace_symm_le (z : C.KMethodSpace θ p) :
    ‖(equivKMethodSpace C θ p).symm z‖ ≤ (1 + Real.exp 1) * ‖z‖ := by
  rw [norm_def, toSumₗ_equivKMethodSpace_symm]
  exact toReal_secondMean_toSumₗ_le z

end MeanSpace

end TauCeti.CompatibleCouple
