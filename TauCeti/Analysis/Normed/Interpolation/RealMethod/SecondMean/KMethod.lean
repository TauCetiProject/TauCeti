/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.ExponentialPartition
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Hardy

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

For the exponents `1 ≤ p₀ < ∞` and `p₁ = ∞`, with `1 / p = (1 - θ) / p₀`, the Hardy inequalities
no longer reach the exponent `p`, and the split point has to depend on the representation. With
`a(s) = ∫₀ˢ ‖u(r)‖_{X₀} dr / r` and `‖t ^ (1 - θ) u‖_{L^∞(X₁)} ≤ β`, a split at any `s` with
`s ^ (1 - θ) a(s) > c t`, `c = β / (1 - θ)`, gives `K(t, x) ≤ 2 a(s)`; letting `s` decrease to the
supremum of the `r` with `r ^ (1 - θ) a(r) ≤ c t` bounds `K(t, x)` by twice `a` there. Writing
`a(s) ^ p = p ∫₀ˢ a ^ (p - 1) ‖u‖_{X₀} dr / r`
(`TauCeti.setLIntegral_Ioc_multHaar_rpow_add_one`) and exchanging the integrals in `t` and `r`,
Hölder's inequality and the prefix Hardy inequality
(`TauCeti.lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_le`) give
`‖x‖_{θ,p} ≤ 2 (β / (1 - θ)) ^ θ θ ^ (θ - 1) ‖t ^ (-θ) u‖_{L^{p₀}(X₀)} ^ (1 - θ)`
(`TauCeti.CompatibleCouple.IsMeanRepresentation.kMethodENorm_le_of_meanENormSnd_top_le`).
Balancing the two weighted norms then bounds the `K`-method norm by `2 max(θ⁻¹, (1 - θ)⁻¹)` times
the second mean (`TauCeti.CompatibleCouple.kMethodENorm_le_secondMean_top`), so elements of
finite second mean lie in `(X₀, X₁)_{θ,p}`
(`TauCeti.CompatibleCouple.mem_kMethod_of_secondMean_top_lt_top`).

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

/-! ### An infinite second exponent -/

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T1Space V] [CompleteSpace X₀] [CompleteSpace X₁] in
/-- With the second exponent `∞`, the tail integrals of the second endpoint norm of `u` decay like
`s ^ (θ - 1)`: `∫_s^∞ ‖u(r)‖_{X₁} dr / r ≤ s ^ (θ - 1) / (1 - θ) ‖t ^ (1 - θ) u‖_{L^∞(X₁)}`. -/
theorem setLIntegral_Ici_eNorm_interSnd_le {θ : ℝ} (hθ : θ < 1) (u : ℝ → C.inter) {s : ℝ}
    (hs : 0 < s) :
    ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar ≤
      ENNReal.ofReal (s ^ (θ - 1) / (1 - θ)) * C.meanENormSnd θ ⊤ u := by
  set B := C.meanENormSnd θ ⊤ u
  have hae : ∀ᵐ r ∂multHaar, ‖C.interSnd (u r)‖ₑ ≤ ENNReal.ofReal (r ^ (θ - 1)) * B := by
    filter_upwards [ae_pos_multHaar, ae_le_eLpNormEssSup (μ := multHaar)
      (f := fun r ↦ r ^ (1 - θ) * ‖C.interSnd (u r)‖)] with r hr hle
    have hB : eLpNormEssSup (fun r ↦ r ^ (1 - θ) * ‖C.interSnd (u r)‖) multHaar ≤ B := by
      simp only [B, meanENormSnd_def]
      exact eLpNormEssSup_le_eLpNorm_top
    have hpow : r ^ (θ - 1) * r ^ (1 - θ) = 1 := by
      rw [← Real.rpow_add hr, show θ - 1 + (1 - θ) = 0 by ring, Real.rpow_zero]
    calc ‖C.interSnd (u r)‖ₑ
        = ENNReal.ofReal (r ^ (θ - 1)) * ‖r ^ (1 - θ) * ‖C.interSnd (u r)‖‖ₑ := by
          rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _), eNorm_norm, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hpow, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (r ^ (θ - 1)) * B := mul_le_mul_right (hle.trans hB) _
  have hint : ∫⁻ r in Ici s, ENNReal.ofReal (r ^ (θ - 1)) ∂multHaar =
      ENNReal.ofReal (s ^ (θ - 1) / (1 - θ)) := by
    have := lintegral_Ici_multHaar_rpow_neg (θ := 1 - θ) (by linarith) hs
    rwa [neg_sub, ← div_eq_mul_inv] at this
  calc ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar
      ≤ ∫⁻ r in Ici s, ENNReal.ofReal (r ^ (θ - 1)) * B ∂multHaar :=
        setLIntegral_mono_ae' measurableSet_Ici (hae.mono fun r hr _ ↦ hr)
    _ = _ := by
        rw [lintegral_mul_const B
          (by fun_prop : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (θ - 1))), hint]

/-- If `a` is monotone with `a(s₁)` neither `0` nor `∞`, then the set of `r > 0` with
`r ^ (1 - θ) a(r) ≤ b` is bounded above. -/
private theorem bddAbove_setOf_ofReal_rpow_mul_le {θ : ℝ} {a : ℝ → ℝ≥0∞} (ha : Monotone a)
    (hθ : θ < 1) {s₁ : ℝ} (hs₁ : a s₁ ≠ 0) (hs₁' : a s₁ ≠ ⊤) (b : ℝ) :
    BddAbove {r : ℝ | 0 < r ∧ ENNReal.ofReal (r ^ (1 - θ)) * a r ≤ ENNReal.ofReal b} := by
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ
  have hα₁ : 0 < (a s₁).toReal := ENNReal.toReal_pos hs₁ hs₁'
  refine ⟨max s₁ ((max b 0 / (a s₁).toReal) ^ (1 - θ)⁻¹), fun r hr ↦ ?_⟩
  by_contra hrM
  rw [not_le, max_lt_iff] at hrM
  have hlt : max b 0 < r ^ (1 - θ) * (a s₁).toReal := by
    rw [← div_lt_iff₀ hα₁]
    calc max b 0 / (a s₁).toReal
        = ((max b 0 / (a s₁).toReal) ^ (1 - θ)⁻¹) ^ (1 - θ) :=
          (Real.rpow_inv_rpow (by positivity) hθ1'.ne').symm
      _ < r ^ (1 - θ) := Real.rpow_lt_rpow (by positivity) hrM.2 hθ1'
  refine hr.2.not_gt ((ENNReal.ofReal_le_ofReal (le_max_left b 0)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right b 0)).2 hlt) |>.trans_le ?_)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ENNReal.ofReal_toReal hs₁']
  exact mul_le_mul_right (ha hrM.1.le) _

/-- **Balancing the split.** Let `a(s) = ∫₀ˢ ψ(r) dr / r` be finite and not identically zero, and
let `k` be at most `2 a(s)` whenever `r ^ (1 - θ) a(r)` exceeds `c t` at `r = s`. Then `k ^ P` is at
most `2 ^ P P ∫ a ^ (P - 1) ψ dr / r` over the `r > 0` with `r ^ (1 - θ) a(r) ≤ c t`: take `s`
just above the supremum `s'` of these `r`, use the right-continuity of `a` at `s'` and write
`a(s') ^ P = P ∫₀^{s'} a ^ (P - 1) ψ dr / r`. -/
private theorem rpow_le_setLIntegral_of_balance {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : θ < 1) {c P t : ℝ} (hP : 1 < P)
    (hfin : ∀ s, ∫⁻ r in Ioc 0 s, ψ r ∂multHaar ≠ ⊤)
    {s₁ : ℝ} (hs₁ : ∫⁻ r in Ioc 0 s₁, ψ r ∂multHaar ≠ 0) {k : ℝ≥0∞}
    (hk : ∀ s, 0 < s → ENNReal.ofReal (c * t) <
      ENNReal.ofReal (s ^ (1 - θ)) * ∫⁻ r in Ioc 0 s, ψ r ∂multHaar →
        k ≤ 2 * ∫⁻ r in Ioc 0 s, ψ r ∂multHaar) :
    k ^ P ≤ 2 ^ P * ENNReal.ofReal P * ∫⁻ r in {r | 0 < r ∧ ENNReal.ofReal (r ^ (1 - θ)) *
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar ≤ ENNReal.ofReal (c * t)},
      (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r ∂multHaar := by
  set a : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar
  have ha_mono : Monotone a := monotone_setLIntegral_Ioc ψ 0
  set E : Set ℝ := {r | 0 < r ∧ ENNReal.ofReal (r ^ (1 - θ)) * a r ≤ ENNReal.ofReal (c * t)}
  have hE_bdd : BddAbove E := bddAbove_setOf_ofReal_rpow_mul_le ha_mono hθ hs₁ (hfin s₁) _
  set s' := sSup E with hs'def
  have hs'0 : 0 ≤ s' := Real.sSup_nonneg fun r hr ↦ hr.1.le
  -- Above `s'` the hypothesis applies, and `a` is right-continuous at `s'`.
  have hKs : k ≤ 2 * a s' := by
    refine ge_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_setLIntegral_Ioc_multHaar hfin s')
      (Or.inr ENNReal.ofNat_ne_top)) (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hs0 : 0 < s := hs'0.trans_lt hs
    have hnot := notMem_of_csSup_lt hs hE_bdd
    simp only [E, mem_ofPred_eq, not_and, not_le] at hnot
    exact hk s hs0 (hnot hs0)
  have hpow : a s' ^ P = ENNReal.ofReal P *
      ∫⁻ r in Ioc 0 s', a r ^ (P - 1) * ψ r ∂multHaar := by
    have := setLIntegral_Ioc_multHaar_rpow_add_one hψ (q := P - 1) (by linarith) (hfin s')
    rwa [sub_add_cancel] at this
  -- Below `s'` every `r > 0` lies in `E`, and `s'` itself is null.
  have hsub : Ioo 0 s' ⊆ E := by
    intro r hr
    have hne : E.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hs'def, hne, Real.sSup_empty] at hr
      exact absurd hr.1 (not_lt.2 hr.2.le)
    obtain ⟨e, he, hre⟩ := exists_lt_of_lt_csSup hne hr.2
    exact ⟨hr.1, (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.1.le hre.le
      (sub_pos.2 hθ).le)) (ha_mono hre.le)).trans he.2⟩
  calc k ^ P ≤ (2 * a s') ^ P := ENNReal.rpow_le_rpow hKs (by linarith)
    _ = 2 ^ P * (ENNReal.ofReal P * ∫⁻ r in Ioo 0 s', a r ^ (P - 1) * ψ r ∂multHaar) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hpow,
          setLIntegral_congr Ioo_ae_eq_Ioc]
    _ ≤ 2 ^ P * (ENNReal.ofReal P * ∫⁻ r in E, a r ^ (P - 1) * ψ r ∂multHaar) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hsub) _) _
    _ = _ := by ring

/-- The pointwise identity behind the exchange of integrals: for `r > 0`, `P₀ = (1 - θ) P ≥ 1` and
finite `y`, `y ^ (P - 1) z (r ^ (1 - θ) y) ^ (-θ P) ≤ (r ^ (-θ) y) ^ (P₀ - 1) r ^ (-θ) z`, with
equality unless `y = 0`. -/
private theorem rpow_sub_one_mul_mul_rpow_neg_le {θ r P P₀ : ℝ} (hr : 0 < r) (hP : 1 < P)
    (hP₀ : 1 ≤ P₀) (hP₀P : P₀ = (1 - θ) * P) {y : ℝ≥0∞} (hy : y ≠ ⊤) (z : ℝ≥0∞) :
    y ^ (P - 1) * z * (ENNReal.ofReal (r ^ (1 - θ)) * y) ^ (-(θ * P)) ≤
      (ENNReal.ofReal (r ^ (-θ)) * y) ^ (P₀ - 1) * (ENNReal.ofReal (r ^ (-θ)) * z) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < P - 1)]
  have hr' : ENNReal.ofReal (r ^ (1 - θ)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
  refine le_of_eq ?_
  calc y ^ (P - 1) * z * (ENNReal.ofReal (r ^ (1 - θ)) * y) ^ (-(θ * P))
      = ENNReal.ofReal (r ^ (-θ * P₀)) * ((y ^ (P - 1) * y ^ (-(θ * P))) * z) := by
        rw [ENNReal.mul_rpow_of_ne_zero hr' hy0,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
          show (1 - θ) * -(θ * P) = -θ * P₀ by rw [hP₀P]; ring]
        ring
    _ = ENNReal.ofReal (r ^ (-θ * (P₀ - 1))) * ENNReal.ofReal (r ^ (-θ)) * (y ^ (P₀ - 1) * z) := by
        rw [← ENNReal.rpow_add _ _ hy0 hy, show P - 1 + -(θ * P) = P₀ - 1 by rw [hP₀P]; ring,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
        congr 3
        ring
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ P₀ - 1),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le _) (by linarith),
          ← Real.rpow_mul hr.le]
        ring

/-- **Exchanging the integrals.** Integrating the sets of `rpow_le_setLIntegral_of_balance`
against `t ^ (-θ P) dt / t` and exchanging the integrals gives `c ^ (θ P) / (θ P)` times
`∫ (r ^ (-θ) a(r)) ^ (P₀ - 1) r ^ (-θ) ψ(r) dr / r`, where `P₀ = (1 - θ) P`. -/
private theorem lintegral_rpow_mul_setLIntegral_le {θ : ℝ} {ψ : ℝ → ℝ≥0∞}
    (hψ : AEMeasurable ψ multHaar) (hθ : 0 < θ) {c P P₀ : ℝ} (hc : 0 < c) (hP : 1 < P)
    (hP₀ : 1 ≤ P₀)
    (hP₀P : P₀ = (1 - θ) * P) (hfin : ∀ s, ∫⁻ r in Ioc 0 s, ψ r ∂multHaar ≠ ⊤) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P))) * ∫⁻ r in {r | 0 < r ∧ ENNReal.ofReal (r ^ (1 - θ)) *
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar ≤ ENNReal.ofReal (c * t)},
        (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r ∂multHaar ∂multHaar ≤
      ENNReal.ofReal (c ^ (θ * P) / (θ * P)) * ∫⁻ r, (ENNReal.ofReal (r ^ (-θ)) *
        ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P₀ - 1) * (ENNReal.ofReal (r ^ (-θ)) * ψ r)
          ∂multHaar := by
  set a : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioc 0 s, ψ r ∂multHaar
  have ha_mono : Monotone a := monotone_setLIntegral_Ioc ψ 0
  set G : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (1 - θ)) * a r
  have hG : Measurable G := (measurable_id.pow_const _).ennreal_ofReal.mul ha_mono.measurable
  set F : ℝ → ℝ≥0∞ := fun r ↦ a r ^ (P - 1) * ψ r
  have hF : AEMeasurable F multHaar := (ha_mono.measurable.pow_const _).aemeasurable.mul hψ
  set S : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ G q.2 ≤ ENNReal.ofReal (c * q.1)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le
      (hG.comp measurable_snd) ((measurable_const.mul measurable_fst).ennreal_ofReal))
  set Φ : ℝ → ℝ → ℝ≥0∞ := fun t r ↦
    ENNReal.ofReal (t ^ (-(θ * P))) * S.indicator (fun q ↦ F q.2) (t, r)
  have hΦ : AEMeasurable (Function.uncurry Φ) (multHaar.prod multHaar) :=
    ((measurable_fst.pow_const _).ennreal_ofReal.aemeasurable).mul (hF.comp_snd.indicator hS)
  have hθP : 0 < θ * P := mul_pos hθ (by linarith)
  -- For fixed `r > 0`, the heights `t` with `G r ≤ c t` carry `c ^ (θ P) / (θ P) G(r) ^ (-θ P)`.
  have hinner (r : ℝ) (hr : 0 < r) :
      ∫⁻ t, Φ t r ∂multHaar =
        F r * (ENNReal.ofReal (c ^ (θ * P) / (θ * P)) * G r ^ (-(θ * P))) := by
    set T : Set ℝ := {t | G r ≤ ENNReal.ofReal (c * t)}
    have hpt (t : ℝ) : Φ t r = F r * T.indicator (fun t ↦ ENNReal.ofReal (t ^ (-(θ * P)))) t := by
      by_cases hGt : G r ≤ ENNReal.ofReal (c * t)
      · simp only [Φ]
        rw [indicator_of_mem (show (t, r) ∈ S from ⟨hr, hGt⟩),
          indicator_of_mem (show t ∈ T from hGt), mul_comm]
      · simp only [Φ]
        rw [indicator_of_notMem (show (t, r) ∉ S from fun h ↦ hGt h.2),
          indicator_of_notMem (show t ∉ T from hGt), mul_zero, mul_zero]
    have hT : MeasurableSet T := measurableSet_le measurable_const (by fun_prop)
    simp_rw [hpt]
    rw [lintegral_const_mul _ ((by fun_prop : Measurable fun t : ℝ ↦
      ENNReal.ofReal (t ^ (-(θ * P)))).indicator hT),
      lintegral_indicator_le_ofReal_mul_rpow_neg_multHaar hc hθP]
  calc _ = ∫⁻ t, ∫⁻ r, Φ t r ∂multHaar ∂multHaar := by
        refine lintegral_congr fun t ↦ ?_
        have hE : MeasurableSet {r | 0 < r ∧ G r ≤ ENNReal.ofReal (c * t)} :=
          hS.preimage measurable_prodMk_left
        simp only [Φ]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hE]
        -- The set integrated over is the slice `Prod.mk t ⁻¹' S`, where `F` is the integrand.
        exact congrArg _ (lintegral_congr fun r ↦ indicator_comp_right (s := S)
          (g := fun q ↦ F q.2) (Prod.mk t) (x := r))
    _ = ∫⁻ r, ∫⁻ t, Φ t r ∂multHaar ∂multHaar := lintegral_lintegral_swap hΦ
    _ ≤ ∫⁻ r, ENNReal.ofReal (c ^ (θ * P) / (θ * P)) * ((ENNReal.ofReal (r ^ (-θ)) * a r) ^
          (P₀ - 1) * (ENNReal.ofReal (r ^ (-θ)) * ψ r)) ∂multHaar := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_pos_multHaar] with r hr
        rw [hinner r hr, mul_left_comm]
        exact mul_le_mul_right (rpow_sub_one_mul_mul_rpow_neg_le hr hP hP₀ hP₀P (hfin r) _) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The constant of `IsMeanRepresentation.kMethodENorm_le_of_meanENormSnd_top_le`: with
`P₀ = (1 - θ) P`, both sides are `2 ^ P c ^ (θ P) θ ^ (-P₀) α ^ P₀`. -/
private theorem two_rpow_mul_mul_eq_rpow {θ c α P P₀ : ℝ} (hθ : θ ∈ Ioo 0 1) (hc : 0 < c)
    (hα : 0 < α) (hP : 0 < P) (hP₀ : 1 ≤ P₀) (hP₀P : P₀ = (1 - θ) * P) :
    2 ^ P * ENNReal.ofReal P * (ENNReal.ofReal (c ^ (θ * P) / (θ * P)) *
        ((ENNReal.ofReal θ⁻¹ * ENNReal.ofReal α) ^ (P₀ - 1) * ENNReal.ofReal α)) =
      (ENNReal.ofReal (2 * c ^ θ * θ ^ (θ - 1)) * ENNReal.ofReal α ^ (1 - θ)) ^ P := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hreal : 2 ^ P * P * (c ^ (θ * P) / (θ * P) * ((θ⁻¹ * α) ^ (P₀ - 1) * α)) =
      (2 * c ^ θ * θ ^ (θ - 1) * α ^ (1 - θ)) ^ P := by
    have hR : (2 * c ^ θ * θ ^ (θ - 1) * α ^ (1 - θ)) ^ P =
        2 ^ P * c ^ (θ * P) * (θ ^ P₀)⁻¹ * α ^ P₀ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
        ← Real.rpow_mul hθ0.le, ← Real.rpow_mul hα.le, show (θ - 1) * P = -P₀ by rw [hP₀P]; ring,
        show (1 - θ) * P = P₀ by rw [hP₀P], Real.rpow_neg hθ0.le]
    rw [hR, Real.mul_rpow (inv_nonneg.2 hθ0.le) hα.le, Real.inv_rpow hθ0.le,
      Real.rpow_sub_one hθ0.ne', Real.rpow_sub_one hα.ne']
    field_simp
  calc _ = ENNReal.ofReal (2 ^ P) * ENNReal.ofReal P * (ENNReal.ofReal (c ^ (θ * P) / (θ * P)) *
          (ENNReal.ofReal ((θ⁻¹ * α) ^ (P₀ - 1)) * ENNReal.ofReal α)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hθ0.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_rpow_of_nonneg zero_le_two hP.le, ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (2 ^ P * P * (c ^ (θ * P) / (θ * P) * ((θ⁻¹ * α) ^ (P₀ - 1) * α))) := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ P * P),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ P),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ c ^ (θ * P) / (θ * P)),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (θ⁻¹ * α) ^ (P₀ - 1))]
    _ = _ := by
        rw [hreal, ENNReal.ofReal_rpow_of_nonneg hα.le (by linarith),
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) hP.le]

/-- The exponent `p` with `1 / p = (1 - θ) / p₀`, for `0 < θ < 1` and `1 ≤ p₀ < ∞`, is finite and
nonzero, and `p₀ = (1 - θ) p > 1 - θ` with `p > 1`. -/
private theorem exponent_facts {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀top : p₀ ≠ ⊤) (hp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal) :
    p ≠ 0 ∧ p ≠ ⊤ ∧ p₀.toReal = (1 - θ) * p.toReal ∧ 1 < p.toReal := by
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ.2
  have hP₀ : 1 ≤ p₀.toReal := by simpa using ENNReal.toReal_mono hp₀top hp₀
  have hpinv : (p⁻¹).toReal = (1 - θ) / p₀.toReal := by rw [hp, ENNReal.toReal_inv]; ring
  have hpinv_pos : 0 < (p⁻¹).toReal := by rw [hpinv]; exact div_pos hθ1' (by linarith)
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hpinv_pos
  have hptop : p ≠ ⊤ := fun h ↦ by simp [h] at hpinv_pos
  have hPpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hP₀P : p₀.toReal = (1 - θ) * p.toReal := by
    have hPinv : p.toReal⁻¹ = (1 - θ) / p₀.toReal := by rw [← ENNReal.toReal_inv, hpinv]
    field_simp at hPinv
    linarith
  exact ⟨hp0, hptop, hP₀P, by nlinarith [hθ.1]⟩

/-- **The balanced split.** With `‖t ^ (1 - θ) u‖_{L^∞(X₁)} ≤ β` and `c = β / (1 - θ)`, if the
split point `s > 0` has `s ^ (1 - θ) a(s) > c t`, where `a(s) = ∫₀ˢ ‖u(r)‖_{X₀} dr / r`, then
`K(t, x) ≤ 2 a(s)`: the tail term `t ∫_s^∞ ‖u(r)‖_{X₁} dr / r ≤ c t s ^ (θ - 1)` is at most
`a(s)`. -/
private theorem IsMeanRepresentation.ofReal_kFunctional_le_two_mul
    (hu : C.IsMeanRepresentation u x) {θ : ℝ} (hθ : θ < 1) {β c : ℝ}
    (hB : C.meanENormSnd θ ⊤ u ≤ ENNReal.ofReal β) {t s : ℝ} (ht : 0 < t) (hs0 : 0 < s)
    (hc : c = β / (1 - θ))
    (hGs : ENNReal.ofReal (c * t) <
      ENNReal.ofReal (s ^ (1 - θ)) * ∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar) :
    ENNReal.ofReal (C.kFunctional t x) ≤ 2 * ∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar := by
  subst hc
  have htail : ENNReal.ofReal t * ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar ≤
      ∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar := by
    calc ENNReal.ofReal t * ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar
        ≤ ENNReal.ofReal t * (ENNReal.ofReal (s ^ (θ - 1) / (1 - θ)) * ENNReal.ofReal β) :=
          mul_le_mul_right ((setLIntegral_Ici_eNorm_interSnd_le hθ u hs0).trans
            (mul_le_mul_right hB _)) _
      _ = ENNReal.ofReal (s ^ (θ - 1)) * ENNReal.ofReal (β / (1 - θ) * t) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal (s ^ (θ - 1)) *
            (ENNReal.ofReal (s ^ (1 - θ)) * ∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar) :=
          mul_le_mul_right hGs.le _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← Real.rpow_add hs0,
            show θ - 1 + (1 - θ) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  calc ENNReal.ofReal (C.kFunctional t x)
      ≤ (∫⁻ r in Ioc 0 s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
          ENNReal.ofReal t * ∫⁻ r in Ici s, ‖C.interSnd (u r)‖ₑ ∂multHaar :=
        hu.ofReal_kFunctional_le_prefix_add_tail ht s
    _ ≤ _ := (add_le_add le_rfl htail).trans_eq (two_mul _).symm

/-- **The K-method norm against a mean representation with second exponent `∞`.** Let
`0 < θ < 1`, `1 ≤ p₀ < ∞` and `1 / p = (1 - θ) / p₀`. If `x = ∫ u(t) dt / t` with
`‖t ^ (1 - θ) u‖_{L^∞(X₁)} ≤ β`, then
`‖x‖_{θ,p} ≤ 2 (β / (1 - θ)) ^ θ θ ^ (θ - 1) ‖t ^ (-θ) u‖_{L^{p₀}(X₀)} ^ (1 - θ)`. -/
theorem IsMeanRepresentation.kMethodENorm_le_of_meanENormSnd_top_le
    (hu : C.IsMeanRepresentation u x) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀top : p₀ ≠ ⊤)
    (hp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal) {β : ℝ} (hβ : 0 < β)
    (hB : C.meanENormSnd θ ⊤ u ≤ ENNReal.ofReal β) :
    C.kMethodENorm θ p x ≤
      ENNReal.ofReal (2 * (β / (1 - θ)) ^ θ * θ ^ (θ - 1)) * C.meanENormFst θ p₀ u ^ (1 - θ) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  -- The exponents: `P₀ = p₀ ≥ 1` and `P = p = P₀ / (1 - θ) > 1`.
  obtain ⟨hp0, hptop, hP₀P, hP1⟩ := exponent_facts ⟨hθ0, hθ1⟩ hp₀ hp₀top hp
  set P₀ := p₀.toReal
  set P := p.toReal with hPdef
  have hP₀ : 1 ≤ P₀ := by simpa using ENNReal.toReal_mono hp₀top hp₀
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hPpos : 0 < P := by linarith
  -- The trivial cases `A = ∞` and `A = 0` of the first weighted norm `A`.
  set A := C.meanENormFst θ p₀ u
  have hK₀ : 0 < 2 * (β / (1 - θ)) ^ θ * θ ^ (θ - 1) := by positivity
  rcases eq_or_ne A ⊤ with hAtop | hAtop
  · rw [hAtop, ENNReal.top_rpow_of_pos hθ1', ENNReal.mul_top (ENNReal.ofReal_pos.2 hK₀).ne']
    exact le_top
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff hp₀0).1 hA0), kMethodENorm_zero]
    exact zero_le
  obtain ⟨α, hα, hAα⟩ : ∃ α : ℝ, 0 < α ∧ A = ENNReal.ofReal α :=
    ⟨A.toReal, ENNReal.toReal_pos hA0 hAtop, (ENNReal.ofReal_toReal hAtop).symm⟩
  -- The prefix integrals `a(s) = ∫₀ˢ ‖u(r)‖_{X₀} dr / r` are finite and not all zero.
  set ψ : ℝ → ℝ≥0∞ := fun r ↦ ‖C.interFst (u r)‖ₑ
  have hψ : AEMeasurable ψ multHaar :=
    (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm
  have hA : A = eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ψ r) p₀ multHaar :=
    meanENormFst_eq_eLpNorm_eNorm θ p₀ u
  have hfin := setLIntegral_Ioc_multHaar_ne_top hψ hθ0 hp₀ hp₀top (hA ▸ hAtop)
  obtain ⟨s₁, hs₁⟩ := exists_setLIntegral_Ioc_multHaar_ne_zero hψ (hA ▸ hA0)
  set c := β / (1 - θ)
  have hc : 0 < c := div_pos hβ hθ1'
  have hkey (t : ℝ) (ht : 0 < t) (s : ℝ) (hs0 : 0 < s) := hu.ofReal_kFunctional_le_two_mul hθ1 hB ht
    hs0 (c := c) rfl
  -- Integrate the balanced bound in `t`, exchange the integrals, and apply Hölder and Hardy.
  have htotal : C.kMethodENorm θ p x ^ P ≤ 2 ^ P * ENNReal.ofReal P *
      (ENNReal.ofReal (c ^ (θ * P) / (θ * P)) * ((ENNReal.ofReal θ⁻¹ * A) ^ (P₀ - 1) * A)) := by
    have hc₀ : (2 : ℝ≥0∞) ^ P * ENNReal.ofReal P ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hPpos.le ENNReal.ofNat_ne_top)
        ENNReal.ofReal_ne_top
    have hholder : ∫⁻ r, (ENNReal.ofReal (r ^ (-θ)) * ∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P₀ - 1) *
        (ENNReal.ofReal (r ^ (-θ)) * ψ r) ∂multHaar ≤ (ENNReal.ofReal θ⁻¹ * A) ^ (P₀ - 1) * A := by
      rw [hA]
      exact lintegral_rpow_neg_mul_setLIntegral_Ioc_rpow_mul_le hθ0 hp₀ hp₀top hψ
    rw [kMethodENorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x), ← hPdef, ← ENNReal.rpow_mul,
      one_div_mul_cancel hPpos.ne', ENNReal.rpow_one]
    calc ∫⁻ t, ‖t ^ (-θ) * C.kFunctional t x‖ₑ ^ P ∂multHaar
        ≤ ∫⁻ t, 2 ^ P * ENNReal.ofReal P * (ENNReal.ofReal (t ^ (-(θ * P))) *
            ∫⁻ r in {r | 0 < r ∧ ENNReal.ofReal (r ^ (1 - θ)) * ∫⁻ v in Ioc 0 r, ψ v ∂multHaar ≤
              ENNReal.ofReal (c * t)}, (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r
                ∂multHaar) ∂multHaar := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_pos_multHaar] with t ht
          rw [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
            Real.eNorm_of_nonneg (kFunctional_nonneg ht.le),
            ENNReal.mul_rpow_of_nonneg _ _ hPpos.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) hPpos.le,
            ← Real.rpow_mul ht.le, neg_mul, mul_left_comm]
          exact mul_le_mul_right (rpow_le_setLIntegral_of_balance hψ hθ1 hP1 hfin hs₁
            fun s hs0 hGs ↦ hkey t ht s hs0 hGs) _
      _ = 2 ^ P * ENNReal.ofReal P * ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P))) *
            ∫⁻ r in {r | 0 < r ∧ ENNReal.ofReal (r ^ (1 - θ)) * ∫⁻ v in Ioc 0 r, ψ v ∂multHaar ≤
              ENNReal.ofReal (c * t)}, (∫⁻ v in Ioc 0 r, ψ v ∂multHaar) ^ (P - 1) * ψ r
                ∂multHaar ∂multHaar := lintegral_const_mul' _ _ hc₀
      _ ≤ _ := mul_le_mul_right ((lintegral_rpow_mul_setLIntegral_le hψ hθ0 hc hP1 hP₀ hP₀P
            hfin).trans (mul_le_mul_right hholder _)) _
  -- Both sides of the claim, raised to the power `P`, are `2 ^ P c ^ (θ P) θ ^ (-P₀) α ^ P₀`.
  rw [← ENNReal.rpow_le_rpow_iff hPpos]
  refine htotal.trans_eq ?_
  rw [hAα]
  exact two_rpow_mul_mul_eq_rpow ⟨hθ0, hθ1⟩ hc hα hPpos hP₀ hP₀P

/-- **The K-method norm is controlled by the second mean with second exponent `∞`.** For
`0 < θ < 1`, `1 ≤ p₀ < ∞` and `1 / p = (1 - θ) / p₀`, the `K`-method norm of `(X₀, X₁)_{θ,p}` is
at most `2 max(θ⁻¹, (1 - θ)⁻¹)` times the second mean with exponents `p₀` and `∞`. -/
theorem kMethodENorm_le_secondMean_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀top : p₀ ≠ ⊤) (hp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal) (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (2 * max θ⁻¹ (1 - θ)⁻¹) * C.secondMean θ p₀ ⊤ x := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  have hm : 0 < 2 * max θ⁻¹ (1 - θ)⁻¹ :=
    mul_pos two_pos (lt_max_of_lt_left (inv_pos.2 hθ0))
  have hm' : ENNReal.ofReal (2 * max θ⁻¹ (1 - θ)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  rw [secondMean_eq_iInf_mul ⟨hθ0, hθ1⟩ hp₀0 ENNReal.top_ne_zero,
    ENNReal.mul_iInf_of_ne hm' ENNReal.ofReal_ne_top]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hm' ENNReal.ofReal_ne_top]
  refine le_iInf fun hu ↦ ?_
  -- If a weighted norm vanishes, so does `x`; if the second one is infinite, the bound is `∞`.
  rcases eq_or_ne (C.meanENormFst θ p₀ u) 0 with hA0 | hA0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff hp₀0).1 hA0), kMethodENorm_zero]
    exact zero_le
  rcases eq_or_ne (C.meanENormSnd θ ⊤ u) 0 with hB0 | hB0
  · rw [hu.eq_zero_of_ae_eq_zero ((meanENormSnd_eq_zero_iff ENNReal.top_ne_zero).1 hB0),
      kMethodENorm_zero]
    exact zero_le
  rcases eq_or_ne (C.meanENormSnd θ ⊤ u) ⊤ with hBtop | hBtop
  · rw [hBtop, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top (by
      simp [ENNReal.rpow_eq_zero_iff, hA0, hθ1'.not_gt]), ENNReal.mul_top hm']
    exact le_top
  set β := (C.meanENormSnd θ ⊤ u).toReal
  have hβ : 0 < β := ENNReal.toReal_pos hB0 hBtop
  refine (hu.kMethodENorm_le_of_meanENormSnd_top_le ⟨hθ0, hθ1⟩ hp₀ hp₀top hp hβ
    (ENNReal.ofReal_toReal hBtop).ge).trans ?_
  have hconst : 2 * (β / (1 - θ)) ^ θ * θ ^ (θ - 1) ≤ 2 * max θ⁻¹ (1 - θ)⁻¹ * β ^ θ := by
    rw [div_eq_mul_inv, Real.mul_rpow hβ.le (inv_nonneg.2 hθ1'.le)]
    -- A weighted geometric mean of `(1 - θ)⁻¹` and `θ⁻¹` is at most their maximum.
    have : (1 - θ)⁻¹ ^ θ * θ ^ (θ - 1) ≤ max θ⁻¹ (1 - θ)⁻¹ := by
      rw [show θ ^ (θ - 1) = θ⁻¹ ^ (1 - θ) by
        rw [Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le, neg_sub]]
      refine (Real.geom_mean_le_arith_mean2_weighted hθ0.le hθ1'.le (by positivity)
        (by positivity) (by ring)).trans ?_
      linarith [mul_le_mul_of_nonneg_left (le_max_right θ⁻¹ (1 - θ)⁻¹) hθ0.le,
        mul_le_mul_of_nonneg_left (le_max_left θ⁻¹ (1 - θ)⁻¹) hθ1'.le]
    have hβθ : 0 < β ^ θ := Real.rpow_pos_of_pos hβ θ
    nlinarith
  calc ENNReal.ofReal (2 * (β / (1 - θ)) ^ θ * θ ^ (θ - 1)) * C.meanENormFst θ p₀ u ^ (1 - θ)
      ≤ ENNReal.ofReal (2 * max θ⁻¹ (1 - θ)⁻¹ * β ^ θ) * C.meanENormFst θ p₀ u ^ (1 - θ) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _
    _ = _ := by
        rw [ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_rpow_of_nonneg hβ.le hθ0.le,
          ENNReal.ofReal_toReal hBtop]
        ring

/-- An element with finite second mean for the exponents `p₀ < ∞` and `∞` lies in the real
interpolation space `(X₀, X₁)_{θ,p}`, `1 / p = (1 - θ) / p₀`. -/
theorem mem_kMethod_of_secondMean_top_lt_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p₀ p : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₀top : p₀ ≠ ⊤) (hp : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal)
    (hx : C.secondMean θ p₀ ⊤ x < ⊤) : x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 ((kMethodENorm_le_secondMean_top hθ hp₀ hp₀top hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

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
