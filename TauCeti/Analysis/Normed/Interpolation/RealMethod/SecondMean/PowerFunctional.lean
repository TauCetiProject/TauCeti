/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.Lebesgue.MonotoneDeriv

/-!
# The `K`-method norm is dominated by the second mean

For a compatible couple `(X₀, X₁)` of Banach spaces, `0 < θ < 1`, exponents `1 ≤ p₀ ≤ p₁ < ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, this file proves the bound

`‖x‖_{θ,p} ≤ 4 max(1 / θ, 1 / (1 - θ)) secondMean θ p₀ p₁ x`

between the real interpolation norm and the Lions–Peetre second mean
(`TauCeti.CompatibleCouple.kMethodENorm_le_four_mul_secondMean`). It is one of the two
inequalities identifying the domain of the second mean with the real interpolation space
`(X₀, X₁)_{θ,p}`: every element of finite second mean lies in `(X₀, X₁)_{θ,p}`
(`TauCeti.CompatibleCouple.mem_kMethod_of_secondMean_lt_top_of_ne_top`).

When `p₀ < p₁` the exponent `p` lies strictly between them, and the prefix and tail Hardy
inequalities, which preserve the exponent, cannot be applied to a representation directly. The
proof passes through the *power functional*
`E(t, x) = inf {‖x₀‖ ^ p₀ + t ‖x₁‖ ^ p₁ | x = x₀ + x₁}`, which increases with `t` while
`E(t, x) / t` decreases:

* every decomposition gives `K(s, x) ≤ E(t, x) ^ (1 / p₀) + s (E(t, x) / t) ^ (1 / p₁)`. The
  substitution `s = t ^ (1 / p₁) E(t, x) ^ (1 / p₀ - 1 / p₁)` makes both terms equal. It is
  monotone and Lipschitz in logarithmic variables, so the change of variables
  `MeasureTheory.lintegral_eq_lintegral_deriv_mul_of_monotone` applies; followed by an
  integration by parts for the increasing function `E(·, x)`
  (`Monotone.lintegral_exp_mul_deriv_le`), it bounds `‖x‖_{θ,p} ^ p` by a multiple of
  `∫ t ^ (-θ p / p₁) E(t, x) dt / t`;
* splitting a mean representation `u` of `x` at `τ = t ^ (p / (p₀ p₁))` and applying the Hardy
  inequalities with the exponents `p₀` and `p₁` separately bounds this integral by the weighted
  norms of `u`.

The constants combine exactly into
`‖x‖_{θ,p} ^ p ≤ 2 ^ p ((A₀ / θ) ^ p₀ + (A₁ / (1 - θ)) ^ p₁)` for the two weighted norms `A₀`,
`A₁` of `u` (`TauCeti.CompatibleCouple.IsMeanRepresentation.kMethodENorm_rpow_le`), and rescaling
`x` gives the comparison with constant `4 max(1 / θ, 1 / (1 - θ))`. This is one half of
Holmstedt's power theorem for the couple `(X₀ ^ p₀, X₁ ^ p₁)`.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3 (Theorem C.3.14).
* T. Holmstedt, *Interpolation of quasi-normed spaces*, Math. Scand. 26 (1970), 177–199.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

/-! ### The power functional -/

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]

/-- The power functional `E(t, x) = inf {‖x₀‖ ^ a + t ‖x₁‖ ^ b | x = x₀ + x₁}`. -/
private def powerK (C : CompatibleCouple 𝕜 X₀ X₁ V) (a b t : ℝ) (x : C.SumSpace) : ℝ :=
  ⨅ d : {d : X₀ × X₁ // C.fstToSum d.1 + C.sndToSum d.2 = x}, ‖d.val.1‖ ^ a + t * ‖d.val.2‖ ^ b

variable {C : CompatibleCouple 𝕜 X₀ X₁ V} {a b s t : ℝ} {x : C.SumSpace}

private instance (x : C.SumSpace) :
    Nonempty {d : X₀ × X₁ // C.fstToSum d.1 + C.sndToSum d.2 = x} :=
  let ⟨x₀, x₁, h⟩ := C.exists_fstToSum_add_sndToSum_eq x
  ⟨⟨(x₀, x₁), h⟩⟩

private theorem bddBelow_powerK (ht : 0 ≤ t) :
    BddBelow (range fun d : {d : X₀ × X₁ // C.fstToSum d.1 + C.sndToSum d.2 = x} ↦
      ‖d.val.1‖ ^ a + t * ‖d.val.2‖ ^ b) :=
  ⟨0, by rintro _ ⟨d, rfl⟩; positivity⟩

private theorem powerK_le (ht : 0 ≤ t) {x₀ : X₀} {x₁ : X₁}
    (h : C.fstToSum x₀ + C.sndToSum x₁ = x) : C.powerK a b t x ≤ ‖x₀‖ ^ a + t * ‖x₁‖ ^ b :=
  ciInf_le (bddBelow_powerK ht) ⟨(x₀, x₁), h⟩

private theorem powerK_nonneg (ht : 0 ≤ t) : 0 ≤ C.powerK a b t x :=
  le_ciInf fun _ ↦ by positivity

private theorem powerK_mono (ht : 0 ≤ t) {t' : ℝ} (htt' : t ≤ t') :
    C.powerK a b t x ≤ C.powerK a b t' x :=
  ciInf_mono (bddBelow_powerK ht) fun _ ↦ by gcongr

/-- `t ↦ E(t, x) / t` is antitone. -/
private theorem powerK_le_div_mul (ht : 0 < t) {t' : ℝ} (htt' : t ≤ t') :
    C.powerK a b t' x ≤ t' / t * C.powerK a b t x := by
  have h1 : 1 ≤ t' / t := (one_le_div ht).2 htt'
  rw [powerK, powerK, Real.mul_iInf_of_nonneg (by positivity)]
  refine ciInf_mono (bddBelow_powerK (ht.le.trans htt')) fun d ↦ ?_
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
  gcongr
  exact le_mul_of_one_le_left (by positivity) h1

/-- Every decomposition is controlled by the power functional:
`K(s, x) ≤ E(t, x) ^ (1 / a) + s (E(t, x) / t) ^ (1 / b)`. -/
private theorem kFunctional_le_powerK (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 < t) :
    C.kFunctional s x ≤
      C.powerK a b t x ^ a⁻¹ + s * (C.powerK a b t x / t) ^ b⁻¹ := by
  set φ : ℝ → ℝ := fun e ↦ e ^ a⁻¹ + s * (e / t) ^ b⁻¹
  have hφ : ContinuousAt φ (C.powerK a b t x) := by
    refine ((Real.continuousAt_rpow_const _ _ (Or.inr (inv_pos.2 ha).le)).add
      (continuousAt_const.mul ?_))
    exact (Real.continuousAt_rpow_const _ _ (Or.inr (inv_pos.2 hb).le)).comp
      (continuousAt_id.div_const t)
  -- each decomposition with power value `e` gives `K(s, x) ≤ φ e`
  have hdec (d : {d : X₀ × X₁ // C.fstToSum d.1 + C.sndToSum d.2 = x}) :
      C.kFunctional s x ≤ φ (‖d.val.1‖ ^ a + t * ‖d.val.2‖ ^ b) := by
    refine (kFunctional_le hs d.property).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hs))
    · calc ‖d.val.1‖ = (‖d.val.1‖ ^ a) ^ a⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) ha.ne').symm
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · calc ‖d.val.2‖ = (t * ‖d.val.2‖ ^ b / t) ^ b⁻¹ := by
            rw [mul_div_cancel_left₀ _ ht.ne', Real.rpow_rpow_inv (norm_nonneg _) hb.ne']
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hφ.eventually (gt_mem_nhds hlt))
  obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (C.powerK a b t x) hε)
  have hEd : C.powerK a b t x ≤ ‖d.val.1‖ ^ a + t * ‖d.val.2‖ ^ b :=
    ciInf_le (bddBelow_powerK ht.le) d
  refine (hdec d).not_gt (hball ?_)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hEd)]
  linarith

/-- If `x ≠ 0`, the power functional is positive. -/
private theorem powerK_pos [T1Space V] (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hx : x ≠ 0) :
    0 < C.powerK a b t x := by
  refine (powerK_nonneg ht.le).lt_of_ne fun h ↦ hx ?_
  have := kFunctional_le_powerK (C := C) (x := x) ha hb zero_le_one ht
  rw [← h, zero_div, Real.zero_rpow (inv_pos.2 ha).ne', Real.zero_rpow (inv_pos.2 hb).ne',
    mul_zero, add_zero, kFunctional_one] at this
  exact norm_le_zero_iff.1 this

/-! ### From the `K`-functional to the power functional -/

/-- The substitution `L(u) = a u + δ log F(u)` for a positive increasing `F` whose logarithm grows
at most linearly, `F(u') ≤ e ^ (u' - u) F(u)` for `u ≤ u'`, and `a > 0`, `δ ≥ 0`: `L` is monotone,
Lipschitz and onto, with derivative `a + δ F' / F` almost everywhere. -/
private theorem logSubstitution {F : ℝ → ℝ} (hFpos : ∀ u, 0 < F u) (hFmono : Monotone F)
    (hFle : ∀ u u', u ≤ u' → F u' ≤ Real.exp (u' - u) * F u) {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) :
    Monotone (fun u ↦ a * u + δ * Real.log (F u)) ∧
      (∃ K, LipschitzWith K fun u ↦ a * u + δ * Real.log (F u)) ∧
      Function.Surjective (fun u ↦ a * u + δ * Real.log (F u)) ∧
      ∀ᵐ u, deriv (fun u ↦ a * u + δ * Real.log (F u)) u = a + δ * (deriv F u / F u) := by
  have hℓ {u u' : ℝ} (h : u ≤ u') :
      Real.log (F u) ≤ Real.log (F u') ∧ Real.log (F u') ≤ Real.log (F u) + (u' - u) := by
    refine ⟨Real.log_le_log (hFpos u) (hFmono h), ?_⟩
    calc Real.log (F u') ≤ Real.log (Real.exp (u' - u) * F u) :=
          Real.log_le_log (hFpos u') (hFle u u' h)
      _ = Real.log (F u) + (u' - u) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (hFpos u).ne', Real.log_exp, add_comm]
  have hmono : Monotone (fun u ↦ a * u + δ * Real.log (F u)) := fun u u' h ↦ by
    have := (hℓ h).1
    dsimp only
    gcongr
  have hlip : LipschitzWith ⟨a + δ, by positivity⟩ fun u ↦ a * u + δ * Real.log (F u) := by
    refine LipschitzWith.of_dist_le_mul fun u u' ↦ ?_
    simp only [Real.dist_eq]
    wlog h : u' ≤ u generalizing u u'
    · rw [abs_sub_comm, abs_sub_comm u]
      exact this u' u (le_of_not_ge h)
    rw [abs_of_nonneg (sub_nonneg.2 (hmono h)), abs_of_nonneg (sub_nonneg.2 h)]
    -- the coercion of the Lipschitz constant is `a + δ` by definition
    change a * u + δ * Real.log (F u) - (a * u' + δ * Real.log (F u')) ≤ (a + δ) * (u - u')
    nlinarith [mul_le_mul_of_nonneg_left (hℓ h).2 hδ]
  refine ⟨hmono, ⟨_, hlip⟩, hlip.continuous.surjective ?_ ?_, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (δ * Real.log (F 0))
      (tendsto_id.const_mul_atTop ha))
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := (hℓ hu).1
    simp only [id]
    gcongr
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (δ * Real.log (F 0))
      (tendsto_id.const_mul_atBot ha))
    filter_upwards [eventually_le_atBot 0] with u hu
    have := (hℓ hu).1
    simp only [id]
    gcongr
  · filter_upwards [hFmono.ae_differentiableAt] with u hu
    have h1 : HasDerivAt (fun y ↦ a * y) a u := by simpa using (hasDerivAt_id u).const_mul a
    exact (h1.add ((hu.hasDerivAt.log (hFpos u).ne').const_mul δ)).deriv

/-- **Balancing the two terms.** With `δ = 1 / P₀ - 1 / P₁` and `1 / P = (1 - θ) / P₀ + θ / P₁`,
put `s = t ^ (1 / P₁) E(t, x) ^ δ`. Then the two terms of `kFunctional_le_powerK` agree, and
`(s ^ (-θ) K(s, x)) ^ P ≤ 2 ^ P t ^ (-θ P / P₁) E(t, x)`; here `t = e ^ u` and `s = e ^ v`. -/
private theorem rpow_kFunctional_exp_le {θ P₀ P₁ P : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hP0 : 0 < P) (hP : P⁻¹ = (1 - θ) * P₀⁻¹ + θ * P₁⁻¹) {u : ℝ}
    (hE : 0 < C.powerK P₀ P₁ (Real.exp u) x) :
    (Real.exp (P₁⁻¹ * u + (P₀⁻¹ - P₁⁻¹) * Real.log (C.powerK P₀ P₁ (Real.exp u) x)) ^ (-θ) *
        C.kFunctional (Real.exp (P₁⁻¹ * u + (P₀⁻¹ - P₁⁻¹) *
          Real.log (C.powerK P₀ P₁ (Real.exp u) x))) x) ^ P ≤
      2 ^ P * (Real.exp (-(θ * P / P₁) * u) * C.powerK P₀ P₁ (Real.exp u) x) := by
  set E := C.powerK P₀ P₁ (Real.exp u) x
  set v := P₁⁻¹ * u + (P₀⁻¹ - P₁⁻¹) * Real.log E
  have hK : C.kFunctional (Real.exp v) x ≤ 2 * Real.exp (P₀⁻¹ * Real.log E) := by
    refine (kFunctional_le_powerK hP₀ hP₁ (Real.exp_pos _).le (Real.exp_pos u)).trans_eq ?_
    rw [Real.rpow_def_of_pos hE, Real.rpow_def_of_pos (div_pos hE (Real.exp_pos u)),
      ← Real.exp_add, Real.log_div hE.ne' (Real.exp_ne_zero u), Real.log_exp, two_mul]
    congr 2
    · ring
    · simp only [v]
      ring
  have key : P * ((1 - θ) * P₀⁻¹ + θ * P₁⁻¹) = 1 := by rw [← hP, mul_inv_cancel₀ hP0.ne']
  calc (Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) x) ^ P
      ≤ (Real.exp v ^ (-θ) * (2 * Real.exp (P₀⁻¹ * Real.log E))) ^ P := by
        gcongr
        exact mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
          (kFunctional_nonneg (Real.exp_pos _).le)
    _ = 2 ^ P * Real.exp ((v * (-θ) + P₀⁻¹ * Real.log E) * P) := by
        rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add, Real.mul_rpow zero_le_two
          (Real.exp_pos _).le, ← Real.exp_mul]
    _ = 2 ^ P * (Real.exp (-(θ * P / P₁) * u) * E) := by
        rw [← Real.exp_log hE, ← Real.exp_add, Real.log_exp]
        congr 2
        simp only [v]
        linear_combination Real.log E * key

/-- The derivative `a + δ F' / F` of `u ↦ a u + δ log F(u)`, multiplied by `c w F`, splits as
`c a · w F + c δ · w F'`. -/
private theorem ofReal_add_mul_div_mul_eq {a δ c w F d : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (hF : 0 < F) (hd : 0 ≤ d) :
    ENNReal.ofReal (a + δ * (d / F)) * ENNReal.ofReal (c * (w * F)) =
      ENNReal.ofReal (c * a) * ENNReal.ofReal (w * F) +
        ENNReal.ofReal (c * δ) * ENNReal.ofReal (w * d) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp

/-- **Change of variables.** Let `x ≠ 0`, `θ > 0`, `0 < P₀ ≤ P₁` and
`1 / P = (1 - θ) / P₀ + θ / P₁`, and put `δ = 1 / P₀ - 1 / P₁`, `η = θ P / P₁`. In logarithmic
variables, `∫ (s ^ (-θ) K(s, x)) ^ P ds / s ≤ 2 ^ P (1 / P₁ + δ η) ∫ t ^ (-η) E(t, x) dt / t`: the
substitution `s = t ^ (1 / P₁) E(t, x) ^ δ` has `ds / s = (1 / P₁) dt / t + δ dE / E`, and the
second part integrates by parts. -/
private theorem lintegral_kFunctional_rpow_le [T1Space V] (hx : x ≠ 0) {θ P₀ P₁ P : ℝ}
    (hθ : 0 < θ) (hP₀ : 0 < P₀) (hle : P₀ ≤ P₁) (hP0 : 0 < P)
    (hP : P⁻¹ = (1 - θ) * P₀⁻¹ + θ * P₁⁻¹) :
    ∫⁻ v, ENNReal.ofReal ((Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) x) ^ P) ≤
      ENNReal.ofReal (2 ^ P * (P₁⁻¹ + (P₀⁻¹ - P₁⁻¹) * (θ * P / P₁))) *
        ∫⁻ u, ENNReal.ofReal (Real.exp (-(θ * P / P₁) * u) * C.powerK P₀ P₁ (Real.exp u) x) := by
  have hP₁ : 0 < P₁ := hP₀.trans_le hle
  have hδ : 0 ≤ P₀⁻¹ - P₁⁻¹ := sub_nonneg.2 (inv_anti₀ hP₀ hle)
  have hη : 0 < θ * P / P₁ := by positivity
  -- the power functional in logarithmic variables, and the substitution `L`
  set F : ℝ → ℝ := fun u ↦ C.powerK P₀ P₁ (Real.exp u) x
  have hFpos (u : ℝ) : 0 < F u := powerK_pos hP₀ hP₁ (Real.exp_pos u) hx
  have hFmono : Monotone F := fun u u' h ↦ powerK_mono (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have hFle (u u' : ℝ) (h : u ≤ u') : F u' ≤ Real.exp (u' - u) * F u := by
    simpa only [← Real.exp_sub] using powerK_le_div_mul (C := C) (a := P₀) (b := P₁) (x := x)
      (Real.exp_pos u) (Real.exp_le_exp.2 h)
  obtain ⟨hLmono, ⟨K, hLlip⟩, hLsurj, hLderiv⟩ :=
    logSubstitution hFpos hFmono hFle (inv_pos.2 hP₁) hδ
  have hFmeas : Measurable F := hFmono.measurable
  calc _ = ∫⁻ u, ENNReal.ofReal (deriv (fun u ↦ P₁⁻¹ * u + (P₀⁻¹ - P₁⁻¹) * Real.log (F u)) u) *
          ENNReal.ofReal ((Real.exp (P₁⁻¹ * u + (P₀⁻¹ - P₁⁻¹) * Real.log (F u)) ^ (-θ) *
            C.kFunctional (Real.exp (P₁⁻¹ * u + (P₀⁻¹ - P₁⁻¹) * Real.log (F u))) x) ^ P) :=
        lintegral_eq_lintegral_deriv_mul_of_monotone hLmono hLlip hLsurj _
    _ ≤ ∫⁻ u, ENNReal.ofReal (2 ^ P * P₁⁻¹) *
          ENNReal.ofReal (Real.exp (-(θ * P / P₁) * u) * F u) +
            ENNReal.ofReal (2 ^ P * (P₀⁻¹ - P₁⁻¹)) *
              ENNReal.ofReal (Real.exp (-(θ * P / P₁) * u) * deriv F u) := by
        refine lintegral_mono_ae (hLderiv.mono fun u hu ↦ ?_)
        rw [hu, ← ofReal_add_mul_div_mul_eq (inv_pos.2 hP₁).le hδ (by positivity)
          (Real.exp_pos _).le (hFpos u) hFmono.deriv_nonneg]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
          (rpow_kFunctional_exp_le hP₀ hP₁ hP0 hP (hFpos u))) _
    _ ≤ ENNReal.ofReal (2 ^ P * P₁⁻¹) *
          (∫⁻ u, ENNReal.ofReal (Real.exp (-(θ * P / P₁) * u) * F u)) +
            ENNReal.ofReal (2 ^ P * (P₀⁻¹ - P₁⁻¹)) * (ENNReal.ofReal (θ * P / P₁) *
              ∫⁻ u, ENNReal.ofReal (Real.exp (-(θ * P / P₁) * u) * F u)) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
        gcongr
        simpa using hFmono.lintegral_exp_mul_deriv_le (c := 0) (fun u ↦ (hFpos u).le) hη
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hδ), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg (by positivity) hδ)
            hη.le)]
        congr 2
        ring

/-- The `p`-th power of the `K`-method norm in logarithmic variables. -/
private theorem kMethodENorm_rpow_eq_lintegral {θ : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (x : C.SumSpace) :
    C.kMethodENorm θ p x ^ p.toReal =
      ∫⁻ v, ENNReal.ofReal ((Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) x) ^ p.toReal) := by
  rw [kMethodENorm_def, eLpNorm_eq_eLpNorm' hp0 hp
    (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x),
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp), ← map_volume_exp,
    (Real.continuous_exp.measurableEmbedding Real.exp_injective).lintegral_map]
  refine lintegral_congr fun v ↦ ?_
  have h0 : 0 ≤ Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) x :=
    mul_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _) (kFunctional_nonneg (Real.exp_pos v).le)
  rw [Real.eNorm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 ENNReal.toReal_nonneg]

omit [ContinuousAdd V] in
/-- The two weighted norms of a mean representation as `L^q(dt / t)` norms of
`[0, ∞]`-valued functions. -/
private theorem meanENorm_eq_eLpNorm_ofReal {u : ℝ → C.inter}
    (hu : AEStronglyMeasurable u multHaar) (θ : ℝ) (q : ℝ≥0∞) :
    C.meanENormFst θ q u =
        eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (-θ)) * ‖C.interFst (u s)‖ₑ) q multHaar ∧
      C.meanENormSnd θ q u =
        eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (1 - θ)) * ‖C.interSnd (u s)‖ₑ) q multHaar := by
  have hm₀ := (C.interFst.continuous.comp_aestronglyMeasurable hu).eNorm
  have hm₁ := (C.interSnd.continuous.comp_aestronglyMeasurable hu).eNorm
  rw [meanENormFst_def, meanENormSnd_def]
  refine ⟨eLpNorm_congr_eNorm_ae (aestronglyMeasurable_rpow_mul_norm_interFst hu _)
    ((measurable_id'.pow_const _).ennreal_ofReal.aemeasurable.mul hm₀).aestronglyMeasurable
    (ae_pos_multHaar.mono fun s hs ↦ ?_),
    eLpNorm_congr_eNorm_ae (aestronglyMeasurable_rpow_mul_norm_interSnd hu _)
    ((measurable_id'.pow_const _).ennreal_ofReal.aemeasurable.mul hm₁).aestronglyMeasurable
    (ae_pos_multHaar.mono fun s hs ↦ ?_)⟩ <;>
  simp [eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs.le _)]

/-! ### From mean representations to the power functional -/

section Representation

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedSpace ℝ X₁]
  [IsScalarTower ℝ 𝕜 X₁] [T1Space V] [CompleteSpace X₀] [CompleteSpace X₁] {u : ℝ → C.inter}

/-- **Splitting a mean representation.** If `u` represents `x` and `s` is measurable, then
`x = x₀ + x₁` with `‖x₀‖_{X₀} ≤ ∫_s ‖u‖_{X₀} dt / t` and `‖x₁‖_{X₁} ≤ ∫_{sᶜ} ‖u‖_{X₁} dt / t`,
provided both integrals are finite. -/
theorem IsMeanRepresentation.exists_decomposition_le (hu : C.IsMeanRepresentation u x)
    {s : Set ℝ} (hs : MeasurableSet s) (h₀ : ∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar ≠ ∞)
    (h₁ : ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar ≠ ∞) :
    ∃ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = x ∧
      ‖x₀‖ₑ ≤ ∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar ∧
      ‖x₁‖ₑ ≤ ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar := by
  have hi₀ : IntegrableOn (fun r ↦ C.interFst (u r)) s multHaar :=
    ⟨C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h₀)⟩
  have hi₁ : IntegrableOn (fun r ↦ C.interSnd (u r)) sᶜ multHaar :=
    ⟨C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 h₁)⟩
  refine ⟨∫ r in s, C.interFst (u r) ∂multHaar, ∫ r in sᶜ, C.interSnd (u r) ∂multHaar,
    ?_, eNorm_integral_le_lintegral_eNorm _, eNorm_integral_le_lintegral_eNorm _⟩
  have hfst := (C.fstToSum.restrictScalars ℝ).integral_comp_comm hi₀
  have hsnd := (C.sndToSum.restrictScalars ℝ).integral_comp_comm hi₁
  simp only [ContinuousLinearMap.coe_restrictScalars', ← C.fstToSum_interFst] at hfst hsnd
  rw [← hfst, ← hsnd]
  exact (integral_add_compl hs hu.integrable).trans hu.integral_eq

/-- `E(t, x) ≤ (∫₀^τ ‖u‖_{X₀} dr / r) ^ P₀ + t (∫_τ^∞ ‖u‖_{X₁} dr / r) ^ P₁` for every mean
representation `u` of `x` and every `τ`. -/
private theorem IsMeanRepresentation.ofReal_powerK_le (hu : C.IsMeanRepresentation u x)
    {P₀ P₁ t : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (ht : 0 < t) (τ : ℝ) :
    ENNReal.ofReal (C.powerK P₀ P₁ t x) ≤
      (∫⁻ r in Ioc 0 τ, ‖C.interFst (u r)‖ₑ ∂multHaar) ^ P₀ +
        ENNReal.ofReal t * (∫⁻ r in Ici τ, ‖C.interSnd (u r)‖ₑ ∂multHaar) ^ P₁ := by
  have hA : ∫⁻ r in Iic τ, ‖C.interFst (u r)‖ₑ ∂multHaar =
      ∫⁻ r in Ioc 0 τ, ‖C.interFst (u r)‖ₑ ∂multHaar :=
    setLIntegral_congr (ae_pos_multHaar.mono fun r hr ↦ by simp [hr])
  have hB : ∫⁻ r in (Iic τ)ᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar ≤
      ∫⁻ r in Ici τ, ‖C.interSnd (u r)‖ₑ ∂multHaar :=
    lintegral_mono_set (by rw [compl_Iic]; exact Ioi_subset_Ici_self)
  rcases eq_or_ne (∫⁻ r in Ioc 0 τ, ‖C.interFst (u r)‖ₑ ∂multHaar) ⊤ with h₀ | h₀
  · rw [h₀, ENNReal.top_rpow_of_pos hP₀, top_add]
    exact le_top
  rcases eq_or_ne (∫⁻ r in Ici τ, ‖C.interSnd (u r)‖ₑ ∂multHaar) ⊤ with h₁ | h₁
  · rw [h₁, ENNReal.top_rpow_of_pos hP₁, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne',
      add_top]
    exact le_top
  obtain ⟨x₀, x₁, hx, hx₀, hx₁⟩ :=
    hu.exists_decomposition_le measurableSet_Iic (hA ▸ h₀) (ne_top_of_le_ne_top h₁ hB)
  calc ENNReal.ofReal (C.powerK P₀ P₁ t x) ≤ ENNReal.ofReal (‖x₀‖ ^ P₀ + t * ‖x₁‖ ^ P₁) :=
        ENNReal.ofReal_le_ofReal (powerK_le ht.le hx)
    _ = ‖x₀‖ₑ ^ P₀ + ENNReal.ofReal t * ‖x₁‖ₑ ^ P₁ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ht.le,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP₀.le,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP₁.le, ofReal_norm, ofReal_norm]
    _ ≤ _ := by
        rw [← hA]
        gcongr
        exact hx₁.trans hB

/-- The pointwise form of `lintegral_powerK_le`: splitting a mean representation at `τ = t ^ κ`
bounds `t ^ (-η) E(t, x)` by `(τ ^ (-θ) ∫₀^τ ‖u‖_{X₀}) ^ P₀ + (τ ^ (1 - θ) ∫_τ^∞ ‖u‖_{X₁}) ^ P₁`
when `κ θ P₀ = η` and `κ (1 - θ) P₁ = 1 - η`. -/
private theorem IsMeanRepresentation.ofReal_rpow_mul_powerK_le (hu : C.IsMeanRepresentation u x)
    {θ P₀ P₁ κ η t : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (ht : 0 < t)
    (hκ₀ : κ * (-θ) * P₀ = -η) (hκ₁ : κ * (1 - θ) * P₁ = -η + 1) :
    ENNReal.ofReal (t ^ (-η) * C.powerK P₀ P₁ t x) ≤
      (ENNReal.ofReal ((t ^ κ) ^ (-θ)) *
          ∫⁻ r in Ioc 0 (t ^ κ), ‖C.interFst (u r)‖ₑ ∂multHaar) ^ P₀ +
        (ENNReal.ofReal ((t ^ κ) ^ (1 - θ)) *
          ∫⁻ r in Ici (t ^ κ), ‖C.interSnd (u r)‖ₑ ∂multHaar) ^ P₁ := by
  have htκ := Real.rpow_pos_of_pos ht κ
  have e₀ : ((t ^ κ) ^ (-θ)) ^ P₀ = t ^ (-η) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, hκ₀]
  have e₁ : ((t ^ κ) ^ (1 - θ)) ^ P₁ = t ^ (-η) * t := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, hκ₁, Real.rpow_add ht, Real.rpow_one]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  refine (mul_le_mul_right (hu.ofReal_powerK_le hP₀ hP₁ ht (t ^ κ)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hP₀.le, ENNReal.mul_rpow_of_nonneg _ _ hP₁.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg htκ.le _) hP₀.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg htκ.le _) hP₁.le, e₀, e₁,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), mul_add, mul_assoc]

/-- **Integrating the power functional.** With `κ = P / (P₀ P₁)` and `η = θ P / P₁`, splitting
a mean representation at `τ = t ^ κ` and the prefix and tail Hardy inequalities give
`∫ t ^ (-η) E(t, x) dt / t ≤ (P₀ P₁ / P) ((A₀ / θ) ^ P₀ + (A₁ / (1 - θ)) ^ P₁)`, where `A₀` and
`A₁` are the two weighted norms of the representation. -/
private theorem IsMeanRepresentation.lintegral_powerK_le (hu : C.IsMeanRepresentation u x)
    {θ P₀ P₁ P : ℝ} (hθ : θ ∈ Ioo 0 1) (hP₀ : 1 ≤ P₀) (hP₁ : 1 ≤ P₁) (hP0 : 0 < P)
    (hP : P⁻¹ = (1 - θ) * P₀⁻¹ + θ * P₁⁻¹) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P / P₁)) * C.powerK P₀ P₁ t x) ∂multHaar ≤
      ENNReal.ofReal (P₀ * P₁ / P) *
        ((ENNReal.ofReal θ⁻¹ * C.meanENormFst θ (ENNReal.ofReal P₀) u) ^ P₀ +
          (ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ (ENNReal.ofReal P₁) u) ^ P₁) := by
  have hP₀0 : 0 < P₀ := by linarith
  have hP₁0 : 0 < P₁ := by linarith
  have hκ0 : 0 < P / (P₀ * P₁) := by positivity
  have hκ₁ : P / (P₀ * P₁) * (1 - θ) * P₁ = -(θ * P / P₁) + 1 := by
    have key : P * ((1 - θ) * P₀⁻¹ + θ * P₁⁻¹) = 1 := by rw [← hP, mul_inv_cancel₀ hP0.ne']
    field_simp
    field_simp at key
    linear_combination key
  set A : ℝ → ℝ≥0∞ := fun τ ↦
    ENNReal.ofReal (τ ^ (-θ)) * ∫⁻ r in Ioc 0 τ, ‖C.interFst (u r)‖ₑ ∂multHaar
  set B : ℝ → ℝ≥0∞ := fun τ ↦
    ENNReal.ofReal (τ ^ (1 - θ)) * ∫⁻ r in Ici τ, ‖C.interSnd (u r)‖ₑ ∂multHaar
  have hAm : Measurable A := (measurable_id.pow_const _).ennreal_ofReal.mul
    (Monotone.measurable fun _ _ h ↦ lintegral_mono_set (Ioc_subset_Ioc le_rfl h))
  have hBm : Measurable B := (measurable_id.pow_const _).ennreal_ofReal.mul
    (Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ici_subset_Ici.2 h))
  -- the substitution `τ = t ^ κ`, and `∫ g ^ q = ‖g‖_q ^ q`
  have hsub (h : ℝ → ℝ≥0∞) (hh : Measurable h) : ∫⁻ t, h (t ^ (P / (P₀ * P₁))) ∂multHaar =
      ENNReal.ofReal (P₀ * P₁ / P) * ∫⁻ τ, h τ ∂multHaar := by
    rw [← lintegral_map hh (measurable_id'.pow_const _), map_multHaar_rpow hκ0.ne',
      lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 hκ0), inv_div]
  have hpow {g : ℝ → ℝ≥0∞} (hg : Measurable g) {q : ℝ} (hq : 0 < q) :
      ∫⁻ τ, g τ ^ q ∂multHaar = eLpNorm g (ENNReal.ofReal q) multHaar ^ q := by
    rw [eLpNorm_eq_eLpNorm' (by simpa using hq) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq]
    rfl
  have hmeas := hu.aestronglyMeasurable
  calc ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P / P₁)) * C.powerK P₀ P₁ t x) ∂multHaar
      ≤ ∫⁻ t, A (t ^ (P / (P₀ * P₁))) ^ P₀ + B (t ^ (P / (P₀ * P₁))) ^ P₁ ∂multHaar :=
        lintegral_mono_ae (ae_pos_multHaar.mono fun t ht ↦
          hu.ofReal_rpow_mul_powerK_le hP₀0 hP₁0 ht (by field_simp) hκ₁)
    _ = ENNReal.ofReal (P₀ * P₁ / P) *
          ((∫⁻ τ, A τ ^ P₀ ∂multHaar) + ∫⁻ τ, B τ ^ P₁ ∂multHaar) := by
        rw [lintegral_add_left (f := fun t ↦ A (t ^ (P / (P₀ * P₁))) ^ P₀)
          ((hAm.pow_const _).comp (measurable_id'.pow_const _)),
          hsub _ (hAm.pow_const _), hsub _ (hBm.pow_const _), mul_add]
    _ ≤ _ := by
        rw [hpow hAm hP₀0, hpow hBm hP₁0, (meanENorm_eq_eLpNorm_ofReal hmeas θ _).1,
          (meanENorm_eq_eLpNorm_ofReal hmeas θ _).2]
        gcongr
        · exact eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ.1
            (ENNReal.one_le_ofReal.2 hP₀)
            (C.interFst.continuous.comp_aestronglyMeasurable hmeas).eNorm
        · exact eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le (sub_pos.2 hθ.2)
            (ENNReal.one_le_ofReal.2 hP₁)
            (C.interSnd.continuous.comp_aestronglyMeasurable hmeas).eNorm

/-! ### The `K`-method norm is dominated by the second mean -/

variable {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}

/-- The real exponents behind `1 / p = (1 - θ) / p₀ + θ / p₁` for `0 < θ < 1` and
`1 ≤ p₀ ≤ p₁ < ∞`. -/
private theorem exponents_of_inv_eq (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hle : p₀ ≤ p₁)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    p₀ ≠ ∞ ∧ p ≠ 0 ∧ p ≠ ∞ ∧ 1 ≤ p₀.toReal ∧ p₀.toReal ≤ p₁.toReal ∧ 1 ≤ p.toReal ∧
      p.toReal⁻¹ = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ := by
  have hp₀_top : p₀ ≠ ∞ := ne_top_of_le_ne_top hp₁ hle
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀ (hp₀.trans hle) (Ioo_subset_Icc_self hθ) hp
  have hp_top : p ≠ ∞ := (mem_Icc_and_ne_top_of_inv_eq hle hp₀_top hθ hp).2
  exact ⟨hp₀_top, (zero_lt_one.trans_le hp1).ne', hp_top,
    by simpa using ENNReal.toReal_mono hp₀_top hp₀, ENNReal.toReal_mono hp₁ hle,
    by simpa using ENNReal.toReal_mono hp_top hp1,
    inv_toReal_eq_of_inv_eq (zero_lt_one.trans_le hp₀).ne'
      (zero_lt_one.trans_le (hp₀.trans hle)).ne' (Ioo_subset_Icc_self hθ) hp⟩

/-- **Representations bound the `K`-method norm.** For `0 < θ < 1`, exponents
`1 ≤ p₀ ≤ p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, every mean representation `u` of `x`
satisfies `‖x‖_{θ,p} ^ p ≤ 2 ^ p ((A₀ / θ) ^ p₀ + (A₁ / (1 - θ)) ^ p₁)`, where
`A₀ = ‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and `A₁ = ‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}`. -/
theorem IsMeanRepresentation.kMethodENorm_rpow_le (hu : C.IsMeanRepresentation u x)
    (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hle : p₀ ≤ p₁) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    C.kMethodENorm θ p x ^ p.toReal ≤
      2 ^ p.toReal * ((ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p₀ u) ^ p₀.toReal +
        (ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p₁ u) ^ p₁.toReal) := by
  obtain ⟨hp₀_top, hp0, hp_top, hP₀, hP₀₁, hP, hPinv⟩ := exponents_of_inv_eq hθ hp₀ hle hp₁ hp
  have h2 := hu.lintegral_powerK_le hθ hP₀ (hP₀.trans hP₀₁) (by positivity) hPinv
  rw [ENNReal.ofReal_toReal hp₀_top, ENNReal.ofReal_toReal hp₁] at h2
  set P₀ := p₀.toReal
  set P₁ := p₁.toReal
  set P := p.toReal
  rcases eq_or_ne x 0 with rfl | hx
  · rw [kMethodENorm_zero, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hE : ∫⁻ u, ENNReal.ofReal (Real.exp (-(θ * P / P₁) * u) * C.powerK P₀ P₁ (Real.exp u) x) =
      ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P / P₁)) * C.powerK P₀ P₁ t x) ∂multHaar := by
    rw [← map_volume_exp,
      (Real.continuous_exp.measurableEmbedding Real.exp_injective).lintegral_map]
    refine lintegral_congr fun u ↦ ?_
    rw [← Real.exp_mul, mul_comm u]
  -- the constants of the two steps multiply to `2 ^ P`
  have hconst : 2 ^ P * (P₁⁻¹ + (P₀⁻¹ - P₁⁻¹) * (θ * P / P₁)) * (P₀ * P₁ / P) = 2 ^ P := by
    have hP₀0 : P₀ ≠ 0 := by positivity
    have hP₁0 : P₁ ≠ 0 := (zero_lt_one.trans_le (hP₀.trans hP₀₁)).ne'
    have hP0 : P ≠ 0 := by positivity
    have key : P * ((1 - θ) * P₀⁻¹ + θ * P₁⁻¹) = 1 := by rw [← hPinv, mul_inv_cancel₀ hP0]
    field_simp
    field_simp at key
    linear_combination -key
  have hθ0 : 0 < θ := hθ.1
  have hδ : 0 ≤ P₀⁻¹ - P₁⁻¹ := sub_nonneg.2 (inv_anti₀ (by positivity) hP₀₁)
  calc C.kMethodENorm θ p x ^ P
      = ∫⁻ v, ENNReal.ofReal ((Real.exp v ^ (-θ) * C.kFunctional (Real.exp v) x) ^ P) :=
        kMethodENorm_rpow_eq_lintegral hp0 hp_top x
    _ ≤ ENNReal.ofReal (2 ^ P * (P₁⁻¹ + (P₀⁻¹ - P₁⁻¹) * (θ * P / P₁))) *
          ∫⁻ t, ENNReal.ofReal (t ^ (-(θ * P / P₁)) * C.powerK P₀ P₁ t x) ∂multHaar := by
        rw [← hE]
        exact lintegral_kFunctional_rpow_le hx hθ0 (by positivity) hP₀₁ (by positivity) hPinv
    _ ≤ ENNReal.ofReal (2 ^ P * (P₁⁻¹ + (P₀⁻¹ - P₁⁻¹) * (θ * P / P₁))) *
          (ENNReal.ofReal (P₀ * P₁ / P) *
            ((ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p₀ u) ^ P₀ +
              (ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p₁ u) ^ P₁)) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
          (add_nonneg (by positivity) (mul_nonneg hδ (by positivity)))), hconst,
          ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- A mean representation whose two weighted norms are at most `θ` and `1 - θ` represents an
element of `K`-method norm at most `4`. -/
private theorem IsMeanRepresentation.kMethodENorm_le_four (hu : C.IsMeanRepresentation u x)
    (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hle : p₀ ≤ p₁) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (h₀ : ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p₀ u ≤ 1)
    (h₁ : ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p₁ u ≤ 1) :
    C.kMethodENorm θ p x ≤ 4 := by
  obtain ⟨-, -, -, -, -, hP, -⟩ := exponents_of_inv_eq hθ hp₀ hle hp₁ hp
  have hP0 : 0 < p.toReal := zero_lt_one.trans_le hP
  -- `K ^ p ≤ 2 ^ p · 2`, so `K ≤ 2 · 2 ^ (1 / p) ≤ 4`
  have h2 : C.kMethodENorm θ p x ^ p.toReal ≤ 2 ^ p.toReal * 2 := by
    refine (hu.kMethodENorm_rpow_le hθ hp₀ hle hp₁ hp).trans (mul_le_mul_right ?_ _)
    calc _ ≤ (1 : ℝ≥0∞) ^ p₀.toReal + 1 ^ p₁.toReal := by gcongr
      _ = 2 := by rw [ENNReal.one_rpow, ENNReal.one_rpow, one_add_one_eq_two]
  calc C.kMethodENorm θ p x = (C.kMethodENorm θ p x ^ p.toReal) ^ p.toReal⁻¹ :=
        (ENNReal.rpow_rpow_inv hP0.ne' _).symm
    _ ≤ (2 ^ p.toReal * 2) ^ p.toReal⁻¹ := by gcongr
    _ = 2 * 2 ^ p.toReal⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hP0.le), ENNReal.rpow_rpow_inv hP0.ne']
    _ ≤ 2 * 2 ^ (1 : ℝ) := by
        gcongr
        · norm_num
        · exact inv_le_one_of_one_le₀ hP
    _ = 4 := by norm_num

/-- **The `K`-method norm is dominated by the second mean** (Lions–Peetre; Hytönen, van Neerven,
Veraar and Weis, Theorem C.3.14). For `0 < θ < 1`, exponents `1 ≤ p₀ ≤ p₁ < ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, `‖x‖_{θ,p} ≤ 4 max(1 / θ, 1 / (1 - θ)) secondMean θ p₀ p₁ x` for
every element `x` of the sum space. -/
theorem kMethodENorm_le_four_mul_secondMean (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀) (hle : p₀ ≤ p₁)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (4 * max θ⁻¹ (1 - θ)⁻¹) * C.secondMean θ p₀ p₁ x := by
  have hc0 : 0 < max θ⁻¹ (1 - θ)⁻¹ := lt_max_of_lt_left (inv_pos.2 hθ.1)
  have h4 : ENNReal.ofReal (4 * max θ⁻¹ (1 - θ)⁻¹) ≠ 0 := by positivity
  rw [secondMean_def, ENNReal.mul_iInf_of_ne h4 ENNReal.ofReal_ne_top]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h4 ENNReal.ofReal_ne_top]
  refine le_iInf fun hu ↦ ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  set A₀ := C.meanENormFst θ p₀ u
  set A₁ := C.meanENormSnd θ p₁ u
  -- `m = max(1 / θ, 1 / (1 - θ)) max(A₀, A₁)` bounds both normalized weighted norms
  set m := ENNReal.ofReal (max θ⁻¹ (1 - θ)⁻¹) * max A₀ A₁
  rcases eq_or_ne m ⊤ with hmt | hmt
  · rw [hmt, ENNReal.mul_top (by norm_num)]
    exact le_top
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hA₀ : A₀ = 0 := by
      rcases mul_eq_zero.1 hm0 with h | h
      · exact absurd h (by positivity)
      · exact nonpos_iff_eq_zero.1 ((le_max_left _ _).trans h.le)
    rw [hu.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff
      (zero_lt_one.trans_le hp₀).ne').1 hA₀), kMethodENorm_zero]
    exact zero_le
  -- rescale `x` by `1 / m`
  have hr : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  set a : 𝕜 := algebraMap ℝ 𝕜 m.toReal⁻¹
  have ha : ‖a‖ₑ = m⁻¹ := by
    rw [← ofReal_norm, norm_algebraMap', Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal hmt]
  have hb (c : ℝ) (hc : c ≤ max θ⁻¹ (1 - θ)⁻¹) (A : ℝ≥0∞) (hA : A ≤ max A₀ A₁) :
      ENNReal.ofReal c * (‖a‖ₑ * A) ≤ 1 := by
    rw [ha, mul_left_comm, ← ENNReal.div_eq_inv_mul]
    exact ENNReal.div_le_of_le_mul ((mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hA).trans_eq
      (one_mul m).symm)
  have h4' := (hu.smul a).kMethodENorm_le_four hθ hp₀ hle hp₁ hp
    (by rw [meanENormFst_smul]; exact hb _ (le_max_left _ _) _ (le_max_left _ _))
    (by rw [meanENormSnd_smul]; exact hb _ (le_max_right _ _) _ (le_max_right _ _))
  rw [kMethodENorm_smul, ha] at h4'
  calc C.kMethodENorm θ p x = m * (m⁻¹ * C.kMethodENorm θ p x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
    _ ≤ m * 4 := by gcongr
    _ = 4 * m := mul_comm _ _

/-- For `0 < θ < 1`, exponents `1 ≤ p₀ ≤ p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, every element
of finite second mean lies in the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem mem_kMethod_of_secondMean_lt_top_of_ne_top (hθ : θ ∈ Ioo 0 1) (hp₀ : 1 ≤ p₀)
    (hle : p₀ ≤ p₁) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hx : C.secondMean θ p₀ p₁ x < ∞) : x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 ((kMethodENorm_le_four_mul_secondMean hθ hp₀ hle hp₁ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

end Representation

end TauCeti.CompatibleCouple
