/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Multiplier
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.EtaQuotient
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne

/-!
# The elliptic integral of the second kind as a theta expression

Write `θⱼ = θⱼ(0|τ)` for the theta constants, `θ = q d/dq = (π i)⁻¹ d/dτ` for the Euler operator
in the nome `q = e^{π i τ}` (`TauCeti.nomeDeriv`), and `λ` for the modular lambda
function. Calegari, Dimitrov and Tang observe that the second-kind integral pulled back along
`λ` is the theta expression

  `(2/π) E(λ) = ₂F₁(-1/2, 1/2; 1; λ) = (θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³`.

The displayed identity records CDT's parameter-style identification with the theta pullback.
It is not a global equality between Mathlib's series-totalized `₂F₁` and that quotient. The native
series identification below is local at the cusp; no global classical branch is selected here.

This file studies the right-hand side, `TauCeti.ModularForm.ellipticSecondKindTheta`, which is
holomorphic on the whole upper half-plane. Its equality with `E₀(λ/16)` near the cusp is proved
in `TauCeti.NumberTheory.ModularForms.EllipticIntegral.SecondKind.CuspLocal`.

The logarithmic Euler derivative of `θ₃` is a combination of weight-two Eisenstein series: from
the eta
quotient `θ₃(τ) = η(τ)⁵ / (η(τ/2)² η(2τ)²)` and `(log η)′ = (π i / 12) E₂`,

  `12 θ θ₃ / θ₃ = P(τ) := 5 E₂(τ) - E₂(τ/2) - 4 E₂(2τ)`

(`TauCeti.ModularForm.secondKindE2Combination`). Hence
`ellipticSecondKindTheta = (1 - λ) θ₃² + P / (3 θ₃²)`. In terms of the corrected weight-two
Eisenstein series `E₂⁽ᵗ⁾(w) = E₂(w) - t E₂(t w)` on `Γ₀(t)`
(`TauCeti.EisensteinSeries.correctedE2`), at `w = τ/2`,

  `P(τ) = E₂(w)/2 - (5/2) E₂⁽²⁾(w) + E₂⁽⁴⁾(w)`,

so `P` has exactly the anomaly `6 c (c τ + d) / (π i)` of `E₂` on `Γ(2)`, and its period-two
`q`-coefficients are explicit divisor sums. Since `θ₃²` has weight one with character `χ₄(d)` on
`Γ(2)` and `λ` is invariant there, `ellipticSecondKindTheta` is a weight-one quasimodular form:

  `ellipticSecondKindTheta (γ τ) = χ₄(d) ((c τ + d) ellipticSecondKindTheta τ + 2 c / (π i θ₃²))`

for `γ = (a b; c d) ∈ Γ(2)`, with trivial character on `Γ(4)`, hence on `Γ(12)`.

## Main results

* `TauCeti.ModularForm.nomeDeriv_jacobiThetaThree_zero_eq_secondKindE2Combination_mul`:
  `θ θ₃ = (P / 12) θ₃`.
* `TauCeti.ModularForm.secondKindE2Combination_smul_of_mem_Gamma_two`: the transformation law of
  `P` on `Γ(2)`.
* `ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_secondKindE2Combination_div`
  (in `TauCeti.ModularForm`): `ellipticSecondKindTheta = (1 - λ) θ₃² + P / (3 θ₃²)`.
* `TauCeti.ModularForm.ellipticSecondKindTheta_smul_of_mem_Gamma_two`,
  `TauCeti.ModularForm.ellipticSecondKindTheta_smul_of_mem_Gamma_four`,
  `TauCeti.ModularForm.ellipticSecondKindTheta_smul_of_mem_Gamma_twelve`: the quasimodular
  transformation laws.
* `TauCeti.ModularForm.mdifferentiable_ellipticSecondKindTheta`,
  `TauCeti.ModularForm.hasSum_qExpansion_ellipticSecondKindTheta`,
  `TauCeti.ModularForm.qExpansion_ellipticSecondKindTheta_coeff_zero`: holomorphy, the convergent
  period-two `q`-expansion, and its constant coefficient `1`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), no. 3, 627–702, §7.4.2 (arXiv:2109.09040v4, §7.4.2), where the
  theta expression above is stated as an element of the weakly holomorphic quasimodular forms for
  `Γ(12)`, with expansion `1 - 4q + 20q² - 64q³ + ⋯`.
* D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of Modular Forms*,
  Springer, 2008, §5.2 (quasimodular forms).
-/

public section

open Complex Filter
open scoped Manifold MatrixGroups ModularForm Real UpperHalfPlane

namespace TauCeti.ModularForm

/-! ### The weight-two combination `5 E₂(τ) - E₂(τ/2) - 4 E₂(2τ)` -/

/-- The combination `5 E₂(τ) - E₂(τ/2) - 4 E₂(2τ)` of Mathlib's normalized weight-two Eisenstein
series, which is `12` times the logarithmic Euler derivative of `θ₃(0|τ)`
(`TauCeti.ModularForm.nomeDeriv_jacobiThetaThree_zero_eq_secondKindE2Combination_mul`). -/
noncomputable def secondKindE2Combination (z : ℍ) : ℂ :=
  5 * EisensteinSeries.E2 z - EisensteinSeries.E2 ((scaleGL 2)⁻¹ • z) -
    4 * EisensteinSeries.E2 (scaleGL 2 • z)

/-- The defining formula of `TauCeti.ModularForm.secondKindE2Combination`. -/
theorem secondKindE2Combination_def (z : ℍ) :
    secondKindE2Combination z =
      5 * EisensteinSeries.E2 z - EisensteinSeries.E2 ((scaleGL 2)⁻¹ • z) -
        4 * EisensteinSeries.E2 (scaleGL 2 • z) := (rfl)

/-- `secondKindE2Combination` with the points `τ/2` and `2τ` written out. -/
theorem secondKindE2Combination_apply (z : ℍ) :
    secondKindE2Combination z =
      5 * EisensteinSeries.E2 z -
        EisensteinSeries.E2 ⟨2⁻¹ * (z : ℂ), by simpa using z.im_pos⟩ -
        4 * EisensteinSeries.E2 ⟨2 * (z : ℂ), by simpa using z.im_pos⟩ := by
  rw [secondKindE2Combination_def]
  congr 3 <;> apply UpperHalfPlane.ext <;> simp [div_eq_inv_mul]

/-- **`P` through the corrected Eisenstein series**: at `w = τ/2`,
`5 E₂(τ) - E₂(τ/2) - 4 E₂(2τ) = E₂(w)/2 - (5/2) E₂⁽²⁾(w) + E₂⁽⁴⁾(w)`, where
`E₂⁽ᵗ⁾(w) = E₂(w) - t E₂(t w)` is `TauCeti.EisensteinSeries.correctedE2 t`. -/
theorem secondKindE2Combination_eq_E2_div_sub_correctedE2_add_correctedE2 (z : ℍ) :
    secondKindE2Combination z =
      EisensteinSeries.E2 ((scaleGL 2)⁻¹ • z) / 2 -
        5 / 2 * TauCeti.EisensteinSeries.correctedE2 2 ((scaleGL 2)⁻¹ • z) +
        TauCeti.EisensteinSeries.correctedE2 4 ((scaleGL 2)⁻¹ • z) := by
  have h44 : scaleGL 4 = scaleGL 2 * scaleGL 2 := scaleGL_mul 2 2
  have h4 : scaleGL 4 • ((scaleGL 2)⁻¹ • z) = scaleGL 2 • z := by
    rw [h44, mul_smul, smul_inv_smul]
  rw [TauCeti.EisensteinSeries.correctedE2_apply, TauCeti.EisensteinSeries.correctedE2_apply,
    smul_inv_smul, h4, secondKindE2Combination_def]
  push_cast
  ring

/-- `P` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_secondKindE2Combination :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) secondKindE2Combination := by
  have hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ scaleGL 2 • z) :=
    UpperHalfPlane.mdifferentiable_smul val_det_scaleGL_pos
  have hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ (scaleGL 2)⁻¹ • z) :=
    UpperHalfPlane.mdifferentiable_smul (by simp)
  exact ((mdifferentiable_const.mul E2_mdifferentiable).sub (E2_mdifferentiable.comp hi)).sub
    (mdifferentiable_const.mul (E2_mdifferentiable.comp hs))

/-- **The transformation law of `P` on `Γ(2)`**: for `γ = (a b; c d) ∈ Γ(2)`,
`P(γ τ) = (c τ + d)² P(τ) + 6 c (c τ + d) / (π i)`, the anomaly of `E₂`. With `b = 2 b'`, the
conjugate `δ = (a, b'; 2c, d)` lies in `Γ₀(4)` and sends `τ/2` to `γ τ / 2`; the corrected
series `E₂⁽²⁾` and `E₂⁽⁴⁾` are invariant under `δ`, and only `E₂(w)/2` contributes an anomaly
(`TauCeti.ModularForm.secondKindE2Combination_eq_E2_div_sub_correctedE2_add_correctedE2`). -/
theorem secondKindE2Combination_smul_of_mem_Gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    secondKindE2Combination (γ • z) =
      UpperHalfPlane.denom γ z ^ 2 * secondKindE2Combination z +
        6 * γ 1 0 * UpperHalfPlane.denom γ z / (π * I) := by
  have hγm := CongruenceSubgroup.Gamma_mem.mp hγ
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 2).mp hγm.2.1
  have hδ10 : conjInvScale 2 γ b hb 1 0 = 2 * γ 1 0 := conjInvScale_apply_one_zero 2 γ b hb
  have hδ (t : ℕ) (ht : t ∣ 4) : conjInvScale 2 γ b hb ∈ CongruenceSubgroup.Gamma0 t := by
    exact CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd ht
      (conjInvScale_mem_Gamma0 2 2
        ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp
          (CongruenceSubgroup.Gamma_mem.mp hγ).2.2.1) b hb)
  -- `δ` sends `τ/2` to `γ τ / 2`, with the automorphy factor of `γ` at `τ`
  have hact := conjInvScale_smul_inv_scaleGL_smul γ b hb z
  have hdenom := denom_conjInvScale_inv_scaleGL_smul γ b hb z
  have hC (t : ℕ) [NeZero t] (ht : t ∣ 4) :
      TauCeti.EisensteinSeries.correctedE2 t ((scaleGL 2)⁻¹ • (γ • z)) =
        UpperHalfPlane.denom γ z ^ 2 *
          TauCeti.EisensteinSeries.correctedE2 t ((scaleGL 2)⁻¹ • z) := by
    rw [← hact, SlashInvariantForm.slash_action_eqn_SL'' _ (hδ t ht)]
    simp only [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hdenom, zpow_ofNat]
  have hE := TauCeti.EisensteinSeries.E2_smul_eq (conjInvScale 2 γ b hb) ((scaleGL 2)⁻¹ • z)
  rw [hact, hδ10] at hE
  simp only [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, hdenom] at hE
  rw [secondKindE2Combination_eq_E2_div_sub_correctedE2_add_correctedE2,
    secondKindE2Combination_eq_E2_div_sub_correctedE2_add_correctedE2, hE,
    hC 2 (by norm_num), hC 4 (by norm_num)]
  simp only [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  push_cast
  ring

/-! ### The logarithmic Euler derivative of `θ₃` -/

/-- The logarithmic derivative of `θ₃(0|·)`, from the eta quotient
`θ₃(τ) = η(τ)⁵ / (η(τ/2)² η(2τ)²)`: `(log θ₃)′(τ) = (π i / 12) P(τ)`. -/
private theorem logDeriv_jacobiThetaThree_eq_secondKindE2Combination (z : ℍ) :
    logDeriv (fun σ ↦ jacobiThetaThree 0 σ) z = π * I / 12 * secondKindE2Combination z := by
  have hz := z.im_pos
  have hz2 : 0 < (2⁻¹ * (z : ℂ)).im := by simpa using hz
  have hz2' : 0 < (2 * (z : ℂ)).im := by simpa using hz
  have heq : (fun σ ↦ jacobiThetaThree 0 σ) =ᶠ[nhds (z : ℂ)] fun σ ↦
      η σ ^ 5 / (η (2⁻¹ * σ) ^ 2 * η (2 * σ) ^ 2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with σ hσ
    have h := jacobiTheta_two_mul_eq_eta_div (τ := 2⁻¹ * σ) (by simpa using hσ)
    rw [jacobiThetaThree_zero]
    simpa [show 2 * (2⁻¹ * σ) = σ by ring, show 4 * (2⁻¹ * σ) = 2 * σ by ring] using h
  have ha := _root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have hb : DifferentiableAt ℂ (fun σ ↦ η (2⁻¹ * σ)) z :=
    (_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz2).comp _ (by fun_prop)
  have hc : DifferentiableAt ℂ (fun σ ↦ η (2 * σ)) z :=
    (_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz2').comp _ (by fun_prop)
  have ha0 := _root_.ModularForm.eta_ne_zero hz
  have hb0 := _root_.ModularForm.eta_ne_zero hz2
  have hc0 := _root_.ModularForm.eta_ne_zero hz2'
  -- the logarithmic derivative of the quotient is the sum of those of the factors
  rw [(logDeriv_congr_nhds heq).self_of_nhds,
    logDeriv_fun_div (f := fun σ ↦ η σ ^ 5) (g := fun σ ↦ η (2⁻¹ * σ) ^ 2 * η (2 * σ) ^ 2)
      (z : ℂ) (pow_ne_zero 5 ha0) (mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 hc0))
      (ha.pow 5) ((hb.pow 2).mul (hc.pow 2)),
    logDeriv_fun_mul (f := fun σ ↦ η (2⁻¹ * σ) ^ 2) (g := fun σ ↦ η (2 * σ) ^ 2) (z : ℂ)
      (pow_ne_zero 2 hb0) (pow_ne_zero 2 hc0) (hb.pow 2) (hc.pow 2),
    logDeriv_fun_pow ha 5, logDeriv_fun_pow hb 2, logDeriv_fun_pow hc 2,
    _root_.ModularForm.logDeriv_eta_eq_E2 z, logDeriv_eta_comp_mul_left _ hz2,
    logDeriv_eta_comp_mul_left _ hz2', secondKindE2Combination_apply]
  push_cast
  ring

/-- **The logarithmic Euler derivative of `θ₃` through `E₂`**: on the upper half-plane,
`q d/dq θ₃(0|τ) = (P(τ) / 12) θ₃(0|τ)` with `P(τ) = 5 E₂(τ) - E₂(τ/2) - 4 E₂(2τ)`. -/
theorem nomeDeriv_jacobiThetaThree_zero_eq_secondKindE2Combination_mul (z : ℍ) :
    nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) z =
      secondKindE2Combination z / 12 * jacobiThetaThree 0 z := by
  have hlog := logDeriv_jacobiThetaThree_eq_secondKindE2Combination z
  rw [logDeriv_apply, div_eq_iff (jacobiThetaThree_zero_ne_zero z.im_pos)] at hlog
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [nomeDeriv_def, hlog]
  field_simp

/-! ### The theta expression -/

/-- The theta expression `(θ₃ θ₄⁴ + 4 θ θ₃) / θ₃³` of Calegari–Dimitrov–Tang (§7.4.2), with
`θ = q d/dq` the Euler operator in the nome. On the upper half-plane its denominator does not
vanish, and near the cusp it is `E₀(λ/16) = ₂F₁(-1/2, 1/2; 1; λ)`
(`TauCeti.ModularForm.eventually_ellipticSecondKindE0_modularLambda_div_sixteen`). -/
noncomputable def ellipticSecondKindTheta (τ : ℂ) : ℂ :=
  (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ ^ 4 +
      4 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ) /
    jacobiThetaThree 0 τ ^ 3

/-- The defining formula of `TauCeti.ModularForm.ellipticSecondKindTheta`, valid for every
`τ : ℂ`. -/
theorem ellipticSecondKindTheta_def (τ : ℂ) :
    ellipticSecondKindTheta τ =
      (jacobiThetaThree 0 τ * jacobiThetaFour 0 τ ^ 4 +
          4 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ) /
        jacobiThetaThree 0 τ ^ 3 := (rfl)

/-- The theta expression has period `2`. -/
@[simp] theorem ellipticSecondKindTheta_add_two (τ : ℂ) :
    ellipticSecondKindTheta (τ + 2) = ellipticSecondKindTheta τ := by
  have hD : Function.Periodic (nomeDeriv fun σ ↦ jacobiThetaThree 0 σ) 2 :=
    Function.Periodic.nomeDeriv fun σ ↦ jacobiThetaThree_add_two 0 σ
  rw [ellipticSecondKindTheta_def, ellipticSecondKindTheta_def, jacobiThetaThree_add_two,
    jacobiThetaFour_add_two, hD τ]

/-- The theta expression is `(1 - λ) θ₃² + 4 θ θ₃ / θ₃³`, since `1 - λ = (θ₄/θ₃)⁴` on the upper
half-plane; off the upper half-plane `θ₃(0|τ) = 0` and both sides are `0`. -/
theorem ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_nomeDeriv_div (τ : ℂ) :
    ellipticSecondKindTheta τ =
      (1 - modularLambda τ) * jacobiThetaThree 0 τ ^ 2 +
        4 * nomeDeriv (fun σ ↦ jacobiThetaThree 0 σ) τ / jacobiThetaThree 0 τ ^ 3 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [ellipticSecondKindTheta_def, jacobiThetaThree_undef _ hτ]
  rw [ellipticSecondKindTheta_def,
    one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ]
  field_simp [jacobiThetaThree_zero_ne_zero hτ]

/-- On the upper half-plane, the theta expression is `(θ₄⁴ + P / 3) / θ₃²`. -/
theorem ellipticSecondKindTheta_eq_jacobiThetaFour_pow_add_secondKindE2Combination_div (z : ℍ) :
    ellipticSecondKindTheta z =
      (jacobiThetaFour 0 z ^ 4 + secondKindE2Combination z / 3) / jacobiThetaThree 0 z ^ 2 := by
  rw [ellipticSecondKindTheta_def, nomeDeriv_jacobiThetaThree_zero_eq_secondKindE2Combination_mul]
  field_simp [jacobiThetaThree_zero_ne_zero z.im_pos]
  ring

/-- **The theta expression split into a weight-one form and the `E₂` anomaly**: on the upper
half-plane it is `(1 - λ) θ₃² + P / (3 θ₃²)`. -/
theorem ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_secondKindE2Combination_div
    (z : ℍ) :
    ellipticSecondKindTheta z =
      (1 - modularLambda z) * jacobiThetaThree 0 z ^ 2 +
        secondKindE2Combination z / 3 / jacobiThetaThree 0 z ^ 2 := by
  rw [ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_nomeDeriv_div (z : ℂ),
    nomeDeriv_jacobiThetaThree_zero_eq_secondKindE2Combination_mul]
  field_simp [jacobiThetaThree_zero_ne_zero z.im_pos]
  ring

/-- **The quasimodular transformation law on `Γ(2)`**: for `γ = (a b; c d) ∈ Γ(2)`,
`F(γ τ) = χ₄(d) ((c τ + d) F(τ) + 2 c / (π i θ₃(0|τ)²))`, where `F` is the theta expression.
It combines the invariance of `λ`, the weight-one law `θ₃(0|γ τ)² = χ₄(d) (c τ + d) θ₃(0|τ)²`
and the transformation law of `P`. -/
theorem ellipticSecondKindTheta_smul_of_mem_Gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    ellipticSecondKindTheta ((γ • z : ℍ) : ℂ) =
      (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) * (UpperHalfPlane.denom γ z * ellipticSecondKindTheta z +
        2 * γ 1 0 / (π * I * jacobiThetaThree 0 z ^ 2)) := by
  have hχ := χ₄_apply_one_one_sq_of_mem_Gamma_two hγ
  have hχ0 : (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ≠ 0 := fun h ↦ by
    rw [h] at hχ
    norm_num at hχ
  have hinv : (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ)⁻¹ = ZMod.χ₄ (γ 1 1 : ZMod 4) :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hχ)
  rw [ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_secondKindE2Combination_div,
    ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_secondKindE2Combination_div,
    modularLambda_smul hγ, jacobiThetaThree_zero_sq_smul_of_mem_Gamma_two hγ,
    secondKindE2Combination_smul_of_mem_Gamma_two hγ]
  have hden := UpperHalfPlane.denom_ne_zero γ z
  have h3 := jacobiThetaThree_zero_ne_zero z.im_pos
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  -- `χ₄(d)⁻¹ = χ₄(d)`, so the character can be moved out of the denominator
  rw [show ∀ X : ℂ, X / 3 / ((ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) * UpperHalfPlane.denom γ z *
      jacobiThetaThree 0 z ^ 2) = (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ)⁻¹ *
        (X / 3 / (UpperHalfPlane.denom γ z * jacobiThetaThree 0 z ^ 2)) from fun X ↦ by
      field_simp, hinv]
  field_simp
  ring

/-- **The quasimodular transformation law on `Γ(4)`**: for `γ = (a b; c d) ∈ Γ(4)`,
`F(γ τ) = (c τ + d) F(τ) + 2 c / (π i θ₃(0|τ)²)`, where `F` is the theta expression. -/
theorem ellipticSecondKindTheta_smul_of_mem_Gamma_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 4) (z : ℍ) :
    ellipticSecondKindTheta ((γ • z : ℍ) : ℂ) =
      UpperHalfPlane.denom γ z * ellipticSecondKindTheta z +
        2 * γ 1 0 / (π * I * jacobiThetaThree 0 z ^ 2) := by
  rw [ellipticSecondKindTheta_smul_of_mem_Gamma_two
      (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num) hγ),
    χ₄_apply_one_one_of_mem_Gamma_four hγ, one_mul]

/-- The quasimodular transformation law on `Γ(12) ≤ Γ(4)`, the level of
Calegari–Dimitrov–Tang (§7.4.2). -/
theorem ellipticSecondKindTheta_smul_of_mem_Gamma_twelve {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 12) (z : ℍ) :
    ellipticSecondKindTheta ((γ • z : ℍ) : ℂ) =
      UpperHalfPlane.denom γ z * ellipticSecondKindTheta z +
        2 * γ 1 0 / (π * I * jacobiThetaThree 0 z ^ 2) :=
  ellipticSecondKindTheta_smul_of_mem_Gamma_four
    (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num) hγ) z

/-- The theta expression is holomorphic on the upper half-plane. -/
theorem mdifferentiable_ellipticSecondKindTheta :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ ellipticSecondKindTheta z) := by
  rw [funext ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_secondKindE2Combination_div]
  have htheta := mdifferentiable_jacobiThetaThree_zero
  exact ((mdifferentiable_const.sub mdifferentiable_modularLambda).mul (htheta.pow 2)).add
    ((mdifferentiable_secondKindE2Combination.div mdifferentiable_const fun _ ↦ by norm_num).div
      (htheta.pow 2) fun z ↦ pow_ne_zero 2 (jacobiThetaThree_zero_ne_zero z.im_pos))

/-! ### The `q`-expansion of `P` -/

/-- The period-two `q`-coefficients of `P`: `0` at `n = 0` and, for `n ≥ 1`,
`24 σ₁(n) - 120 σ₁(n/2) + 96 σ₁(n/4)`, where a term is omitted when the argument of `σ₁` is
not an integer. -/
noncomputable def secondKindE2CombinationCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    24 * (ArithmeticFunction.sigma 1 n : ℂ) -
      (if 2 ∣ n then 120 * (ArithmeticFunction.sigma 1 (n / 2) : ℂ) else 0) +
      (if 4 ∣ n then 96 * (ArithmeticFunction.sigma 1 (n / 4) : ℂ) else 0)

/-- The defining formula of `TauCeti.ModularForm.secondKindE2CombinationCoeff`. -/
theorem secondKindE2CombinationCoeff_def (n : ℕ) :
    secondKindE2CombinationCoeff n =
      if n = 0 then 0 else
        24 * (ArithmeticFunction.sigma 1 n : ℂ) -
          (if 2 ∣ n then 120 * (ArithmeticFunction.sigma 1 (n / 2) : ℂ) else 0) +
          (if 4 ∣ n then 96 * (ArithmeticFunction.sigma 1 (n / 4) : ℂ) else 0) := (rfl)

/-- **The `q`-expansion of `P`**: with `q = e^{π i τ}`,
`P(τ) = ∑ₙ secondKindE2CombinationCoeff n qⁿ`. It is the expansion of
`E₂(w)/2 - (5/2) E₂⁽²⁾(w) + E₂⁽⁴⁾(w)` in `e^{2π i w}`, `w = τ/2`. -/
theorem hasSum_secondKindE2Combination (z : ℍ) :
    HasSum (fun n : ℕ ↦ secondKindE2CombinationCoeff n • Function.Periodic.qParam 2 z ^ n)
      (secondKindE2Combination z) := by
  -- the local parameter of width `1` at `τ/2` is that of width `2` at `τ`
  have hq : Function.Periodic.qParam 1 (((scaleGL 2)⁻¹ • z : ℍ) : ℂ) =
      Function.Periodic.qParam 2 z := by
    have h := TauCeti.Periodic.qParam_nat_mul_pow (h := 1) two_ne_zero
      (((scaleGL 2)⁻¹ • z : ℍ) : ℂ)
    rw [← h, ← qParam_scaleGL_smul, smul_inv_smul]
    norm_num
  have hE := EisensteinSeries.hasSum_qExpansion_E2 (z := (scaleGL 2)⁻¹ • z)
  have h2 := TauCeti.EisensteinSeries.hasSum_correctedE2 2 ((scaleGL 2)⁻¹ • z)
  have h4 := TauCeti.EisensteinSeries.hasSum_correctedE2 4 ((scaleGL 2)⁻¹ • z)
  rw [hq] at h2 h4
  have hE' : HasSum (fun n : ℕ ↦
      (if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ)) •
      Function.Periodic.qParam 2 z ^ n) (EisensteinSeries.E2 ((scaleGL 2)⁻¹ • z)) := by
    rw [← hq]
    simpa [Function.Periodic.qParam] using hE
  rw [secondKindE2Combination_eq_E2_div_sub_correctedE2_add_correctedE2]
  convert ((hE'.div_const 2).sub (h2.mul_left (5 / 2))).add h4 using 1
  funext n
  -- compare coefficients, according to the divisibility of `n` by `2` and `4`
  simp only [secondKindE2CombinationCoeff_def, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  by_cases h4n : 4 ∣ n
  · have h2n : 2 ∣ n := (by norm_num : 2 ∣ 4).trans h4n
    simp only [hn, h2n, h4n, ite_true, ite_false]
    push_cast
    ring
  · by_cases h2n : 2 ∣ n
    · simp only [hn, h2n, h4n, ite_true, ite_false]
      push_cast
      ring
    · simp only [hn, h2n, h4n, ite_false]
      ring

/-- The first four coefficients of `P`: `0, 24, -48, 96`. -/
theorem secondKindE2CombinationCoeff_zero_one_two_three :
    secondKindE2CombinationCoeff 0 = 0 ∧ secondKindE2CombinationCoeff 1 = 24 ∧
      secondKindE2CombinationCoeff 2 = -48 ∧ secondKindE2CombinationCoeff 3 = 96 := by
  have h1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have h3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  norm_num [secondKindE2CombinationCoeff_def, h1, h2, h3]

/-- `P` is invariant under `τ ↦ τ + 2`, since its `q`-expansion is. -/
private theorem secondKindE2Combination_vadd_two (z : ℍ) :
    secondKindE2Combination ((2 : ℝ) +ᵥ z) = secondKindE2Combination z := by
  have hq : Function.Periodic.qParam 2 (((2 : ℝ) +ᵥ z : ℍ) : ℂ) =
      Function.Periodic.qParam 2 z := by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using TauCeti.Periodic.periodic_qParam 2 (z : ℂ)
  rw [← (hasSum_secondKindE2Combination ((2 : ℝ) +ᵥ z)).tsum_eq,
    ← (hasSum_secondKindE2Combination z).tsum_eq, hq]

/-- `P`, restricted to the upper half-plane, is `2`-periodic. -/
theorem periodic_comp_ofComplex_secondKindE2Combination :
    Function.Periodic (secondKindE2Combination ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex secondKindE2Combination_vadd_two

/-- `P` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_secondKindE2Combination :
    UpperHalfPlane.IsBoundedAtImInfty secondKindE2Combination :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion two_pos hasSum_secondKindE2Combination

/-- The cusp function of `P` of width `2` is analytic at `0`. -/
theorem analyticAt_cuspFunction_secondKindE2Combination :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 secondKindE2Combination) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
    periodic_comp_ofComplex_secondKindE2Combination mdifferentiable_secondKindE2Combination
    isBoundedAtImInfty_secondKindE2Combination

/-- The period-two `q`-coefficients of `P` are
`TauCeti.ModularForm.secondKindE2CombinationCoeff`. -/
theorem qExpansion_secondKindE2Combination_coeff (n : ℕ) :
    (UpperHalfPlane.qExpansion 2 secondKindE2Combination).coeff n =
      secondKindE2CombinationCoeff n :=
  (UpperHalfPlane.qExpansion_coeff_unique two_pos analyticAt_cuspFunction_secondKindE2Combination
    hasSum_secondKindE2Combination n).symm

/-! ### The `q`-expansion of the theta expression -/

/-- The theta expression tends to `1` at `i∞`, the value of `E₀(λ/16)` at the cusp. -/
theorem tendsto_ellipticSecondKindTheta :
    Tendsto ellipticSecondKindTheta (comap im atTop) (nhds 1) := by
  have h3 : Tendsto (fun τ : ℂ ↦ jacobiThetaThree 0 τ) (comap im atTop) (nhds 1) := by
    simpa only [jacobiThetaThree_zero] using tendsto_jacobiTheta_comap_im_atTop
  have hP : Tendsto (fun τ : ℂ ↦ secondKindE2Combination (UpperHalfPlane.ofComplex τ))
      (comap im atTop) (nhds 0) := by
    have h := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion two_pos
      hasSum_secondKindE2Combination
    rw [secondKindE2CombinationCoeff_zero_one_two_three.1] at h
    exact h.comp UpperHalfPlane.tendsto_comap_im_ofComplex
  have h := (((tendsto_const_nhds (x := (1 : ℂ))).sub tendsto_modularLambda).mul (h3.pow 2)).add
    ((hP.div_const 3).div (h3.pow 2) (by norm_num))
  rw [show ((1 : ℂ) - 0) * 1 ^ 2 + 0 / 3 / 1 ^ 2 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with τ hτ
  have hc : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ, UpperHalfPlane.coe_mk]
  have he := ellipticSecondKindTheta_eq_one_sub_modularLambda_mul_add_secondKindE2Combination_div
    (UpperHalfPlane.ofComplex τ)
  rw [hc] at he
  exact he.symm

/-- The theta expression, restricted to the upper half-plane, is `2`-periodic. -/
theorem periodic_comp_ofComplex_ellipticSecondKindTheta :
    Function.Periodic ((fun z : ℍ ↦ ellipticSecondKindTheta z) ∘ UpperHalfPlane.ofComplex) 2 :=
  UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
    simp [UpperHalfPlane.coe_vadd, add_comm]

/-- The theta expression is bounded at `i∞`. -/
theorem isBoundedAtImInfty_ellipticSecondKindTheta :
    UpperHalfPlane.IsBoundedAtImInfty (fun z : ℍ ↦ ellipticSecondKindTheta z) :=
  (tendsto_ellipticSecondKindTheta.comp UpperHalfPlane.tendsto_coe_atImInfty).isBigO_one ℝ

/-- The cusp function of the theta expression of width `2` is analytic at `0`. -/
theorem analyticAt_cuspFunction_ellipticSecondKindTheta :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero two_pos
    periodic_comp_ofComplex_ellipticSecondKindTheta mdifferentiable_ellipticSecondKindTheta
    isBoundedAtImInfty_ellipticSecondKindTheta

/-- **The convergent `q`-expansion of the theta expression** in `q = e^{π i τ}`. -/
theorem hasSum_qExpansion_ellipticSecondKindTheta (z : ℍ) :
    HasSum
      (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 2 (fun w : ℍ ↦ ellipticSecondKindTheta w)).coeff n •
        Function.Periodic.qParam 2 z ^ n)
      (ellipticSecondKindTheta z) :=
  UpperHalfPlane.hasSum_qExpansion two_pos periodic_comp_ofComplex_ellipticSecondKindTheta
    mdifferentiable_ellipticSecondKindTheta isBoundedAtImInfty_ellipticSecondKindTheta z

/-- The constant `q`-coefficient of the theta expression is `1`. -/
theorem qExpansion_ellipticSecondKindTheta_coeff_zero :
    (UpperHalfPlane.qExpansion 2 (fun z : ℍ ↦ ellipticSecondKindTheta z)).coeff 0 = 1 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero two_pos analyticAt_cuspFunction_ellipticSecondKindTheta
    periodic_comp_ofComplex_ellipticSecondKindTheta]
  exact (tendsto_ellipticSecondKindTheta.comp UpperHalfPlane.tendsto_coe_atImInfty).limUnder_eq

end TauCeti.ModularForm
