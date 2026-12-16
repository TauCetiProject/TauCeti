/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Wronskian

/-!
# Whittaker functions: the connection formulas and the Wronskians

With the regularized Whittaker function `𝐌_{κ,μ}` (`Complex.regularizedWhittakerM`), Whittaker's
`M_{κ,μ} = Γ(1 + 2μ) 𝐌_{κ,μ}` (`Complex.whittakerM`) and `W_{κ,μ}` (`Complex.whittakerW`), this
file links the solutions of Whittaker's equation `W'' + (−¼ + κ/z + (¼ − μ²)/z²) W = 0` at the
origin, `𝐌_{κ,±μ}`, to those recessive at infinity, `W_{κ,μ}(z)` and `W_{−κ,μ}(e^{±πi} z)`:

* the connection formula (DLMF 13.14.32)
  `𝐌_{κ,μ}(z) = e^{∓(½+μ−κ)πi} W_{κ,μ}(z) / Γ(½ + μ + κ) +
  e^{±κπi} W_{−κ,μ}(e^{±πi} z) / Γ(½ + μ − κ)`, for all `κ`, `μ` and both signs;
* the inverse connection formula (DLMF 13.14.33), for `2μ ∉ ℤ`,
  `W_{κ,μ}(z) = Γ(−2μ) M_{κ,μ}(z) / Γ(½ − μ − κ) + Γ(2μ) M_{κ,−μ}(z) / Γ(½ + μ − κ)`, which is
  `(π / sin 2πμ) (𝐌_{κ,−μ}(z) / Γ(½ + μ − κ) − 𝐌_{κ,μ}(z) / Γ(½ − μ − κ))`;
* the Wronskians, with `𝒲{f, g} = f g' − f' g`, on the slit plane:
  `𝒲{𝐌_{κ,μ}, 𝐌_{κ,−μ}} = −sin(2πμ)/π`, `𝒲{𝐌_{κ,μ}, W_{κ,μ}} = −1/Γ(½ + μ − κ)` and
  `𝒲{𝐌_{κ,−μ}, W_{κ,μ}} = −1/Γ(½ − μ − κ)` for all `κ`, `μ`, and DLMF's forms 13.14.25, 13.14.26
  and 13.14.28 for `M_{κ,±μ}`.

The value `W_{−κ,μ}(e^{±πi} z)` is `Complex.whittakerWLog (-κ) μ (log z ± πi)`, so the
connection formulas hold for every `z ≠ 0` (13.14.33 even for every `z`), and on the logarithmic
plane for every `w`; the Wronskians hold on the slit plane. The symmetry `W_{κ,−μ} = W_{κ,μ}`
(DLMF 13.14.31, `Complex.whittakerW_neg`), used for 13.14.28, is in
`TauCeti.Analysis.SpecialFunctions.Whittaker.W`.

## Main results

* `Complex.regularizedWhittakerMLog_eq_whittakerWLog_add`,
  `Complex.regularizedWhittakerM_eq_whittakerW_add`: DLMF 13.14.32, both signs;
* `Complex.whittakerWLog_eq_div_sin`, `Complex.whittakerW_eq_div_sin`: DLMF 13.14.33 in
  regularized form; `Complex.whittakerW_eq_whittakerM_add`: DLMF 13.14.33;
* `Complex.wronskian_regularizedWhittakerM_regularizedWhittakerM_neg`,
  `Complex.wronskian_whittakerM_whittakerM_neg`: DLMF 13.14.25, regularized for all `μ`, and for
  `M_{κ,±μ}` with `2μ ∉ ℤ ∖ {0}`;
* `Complex.wronskian_regularizedWhittakerM_whittakerW`, `Complex.wronskian_whittakerM_whittakerW`:
  DLMF 13.14.26;
* `Complex.wronskian_regularizedWhittakerM_neg_whittakerW`,
  `Complex.wronskian_whittakerM_neg_whittakerW`: DLMF 13.14.28.

## Implementation notes

Every statement is the Kummer form of the same fact under `W = e^{−z/2} z^{½+μ} w`, with
`a = ½ + μ − κ` and `b = 1 + 2μ`: 13.14.32 is the connection formula DLMF 13.2.41, 13.14.33 is
the bracket DLMF 13.2.42, and the Wronskians are DLMF 13.2.33 and 13.2.34 multiplied by the
square `e^{−z} z^{1+2μ}` of the prefactor (`DifferentiableAt.wronskian_mul`). For `2μ ∉ ℤ`, the
reflection formula gives `Γ(1 + 2μ) Γ(1 − 2μ) = 2πμ / sin 2πμ`, so the regularized Wronskian
`−sin(2πμ)/π` becomes DLMF's `−2μ`; at `μ = 0` both are `0` directly.

## References

* NIST *Digital Library of Mathematical Functions*, 13.14.25–13.14.33,
  <https://dlmf.nist.gov/13.14>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.41.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969, (2.18a), (2.19) and
  (2.32).
-/

public section

noncomputable section

open Filter
open scoped Real Topology

namespace Complex

/-! ### The connection formulas -/

/-- **The connection formula** DLMF 13.14.32 on the logarithmic plane `z = e^w`, both signs, for
all `κ`, `μ` and `w`:
`𝐌_{κ,μ}(e^w) = e^{∓(½+μ−κ)πi} W_{κ,μ}(e^w) / Γ(½ + μ + κ) +
e^{±κπi} W_{−κ,μ}(e^{w±πi}) / Γ(½ + μ − κ)`. -/
theorem regularizedWhittakerMLog_eq_whittakerWLog_add (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ w =
        cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerWLog (-κ) μ (w + π * I) ∧
      regularizedWhittakerMLog κ μ w =
        cexp ((1 / 2 + μ - κ) * π * I) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (-(κ * π * I)) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (w - π * I) := by
  -- DLMF 13.2.41 at `a = ½ + μ − κ`, `b = 1 + 2μ`, where `b − a = ½ + μ − (−κ)`
  obtain ⟨h₁, h₂⟩ := regularizedHGFun_exp_eq_kummerULog_add (1 / 2 + μ - κ) (1 + 2 * μ) w
  have hc : 1 + 2 * μ - (1 / 2 + μ - κ) = 1 / 2 + μ - -κ := by ring
  have hΓ : Gamma (1 / 2 + μ - -κ) = Gamma (1 / 2 + μ + κ) := by rw [sub_neg_eq_add]
  rw [hc, hΓ] at h₁ h₂
  -- the prefactors: `e^{w±πi} = −e^w`
  have hp : cexp (w + π * I) = -cexp w := by rw [Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have hm : cexp (w - π * I) = -cexp w := by
    rw [Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]
  have hE₁ : cexp (κ * π * I) * (cexp (-cexp (w + π * I) / 2) * cexp ((1 / 2 + μ) * (w + π * I))) =
      cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
        (cexp ((1 / 2 + μ - -κ) * π * I) * cexp (cexp w)) := by
    simp only [hp, ← Complex.exp_add]
    congr 1
    ring
  have hE₂ : cexp (-(κ * π * I)) *
      (cexp (-cexp (w - π * I) / 2) * cexp ((1 / 2 + μ) * (w - π * I))) =
      cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
        (cexp (-((1 / 2 + μ - -κ) * π * I)) * cexp (cexp w)) := by
    simp only [hm, ← Complex.exp_add]
    congr 1
    ring
  simp only [regularizedWhittakerMLog_def, whittakerWLog_def]
  constructor
  · rw [h₁]
    linear_combination (-((Gamma (1 / 2 + μ - κ))⁻¹ *
      kummerULog (1 / 2 + μ - -κ) (1 + 2 * μ) (w + π * I))) * hE₁
  · rw [h₂]
    linear_combination (-((Gamma (1 / 2 + μ - κ))⁻¹ *
      kummerULog (1 / 2 + μ - -κ) (1 + 2 * μ) (w - π * I))) * hE₂

/-- **The connection formula** DLMF 13.14.32, both signs, for all `κ`, `μ` and every `z ≠ 0`:
`𝐌_{κ,μ}(z) = e^{∓(½+μ−κ)πi} W_{κ,μ}(z) / Γ(½ + μ + κ) +
e^{±κπi} W_{−κ,μ}(e^{±πi} z) / Γ(½ + μ − κ)`, where `W_{−κ,μ}(e^{±πi} z)` is Whittaker's
function on the logarithmic plane at `log z ± πi`. -/
theorem regularizedWhittakerM_eq_whittakerW_add (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerM κ μ z =
        cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerW κ μ z +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (log z + π * I) ∧
      regularizedWhittakerM κ μ z =
        cexp ((1 / 2 + μ - κ) * π * I) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerW κ μ z +
          cexp (-(κ * π * I)) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (log z - π * I) := by
  simpa only [regularizedWhittakerMLog_log _ _ hz, whittakerWLog_log _ _ hz] using
    regularizedWhittakerMLog_eq_whittakerWLog_add κ μ (log z)

/-- `sin(π(1 + 2μ)) = −sin 2πμ`: the sine factor of Kummer's `b = 1 + 2μ`. -/
private theorem sin_pi_mul_one_add_two_mul (μ : ℂ) : sin (π * (1 + 2 * μ)) = -sin (2 * π * μ) := by
  have harg : (π : ℂ) * (1 + 2 * μ) = 2 * π * μ + π := by ring
  rw [harg, sin_add_pi]

/-- The reflection formula at `2μ`: `Γ(2μ) Γ(1 − 2μ) = π / sin 2πμ`. -/
private theorem Gamma_two_mul_mul_Gamma_one_sub_two_mul (μ : ℂ) :
    Gamma (2 * μ) * Gamma (1 - 2 * μ) = π / sin (2 * π * μ) := by
  have harg : (π : ℂ) * (2 * μ) = 2 * π * μ := by ring
  rw [Gamma_mul_Gamma_one_sub, harg]

/-- `𝐌_{κ,−μ}(e^w)` is the Whittaker prefactor of `𝐌_{κ,μ}(e^w)` times the second solution
`e^{(1−b)w} 𝐌(a − b + 1, 2 − b, e^w)` of Kummer's equation at `a = ½ + μ − κ`, `b = 1 + 2μ`. -/
private theorem regularizedWhittakerMLog_neg_eq (κ μ w : ℂ) :
    regularizedWhittakerMLog κ (-μ) w = cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
      (cexp ((1 - (1 + 2 * μ)) * w) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} (cexp w)) := by
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ := by ring
  have hb : 2 - (1 + 2 * μ) = 1 + 2 * -μ := by ring
  have he : cexp ((1 / 2 + μ) * w) * cexp ((1 - (1 + 2 * μ)) * w) = cexp ((1 / 2 + -μ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [regularizedWhittakerMLog_def, ha, hb, ← he]
  ring

/-- **DLMF 13.14.33** in regularized form on the logarithmic plane: for `2μ ∉ ℤ` and every `w`,
`W_{κ,μ}(e^w) = (π / sin 2πμ) (𝐌_{κ,−μ}(e^w) / Γ(½ + μ − κ) − 𝐌_{κ,μ}(e^w) / Γ(½ − μ − κ))`. -/
theorem whittakerWLog_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (w : ℂ) :
    whittakerWLog κ μ w = π / sin (2 * π * μ) *
      (regularizedWhittakerMLog κ (-μ) w / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerMLog κ μ w / Gamma (1 / 2 - μ - κ)) := by
  have hb : ∀ n : ℤ, 1 + 2 * μ ≠ n := fun n h => hμ (n - 1) (by
    push_cast
    linear_combination h)
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ := by ring
  rw [whittakerWLog_def, kummerULog_eq_div_sin _ hb, kummerUBracket_def,
    sin_pi_mul_one_add_two_mul, regularizedWhittakerMLog_neg_eq, regularizedWhittakerMLog_def, ha,
    div_neg]
  ring

/-- **DLMF 13.14.33** in regularized form: for `2μ ∉ ℤ` and every `z`,
`W_{κ,μ}(z) = (π / sin 2πμ) (𝐌_{κ,−μ}(z) / Γ(½ + μ − κ) − 𝐌_{κ,μ}(z) / Γ(½ − μ − κ))`. At
`z = 0` both sides vanish, since `½ + μ ≠ 0`. -/
theorem whittakerW_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (z : ℂ) :
    whittakerW κ μ z = π / sin (2 * π * μ) *
      (regularizedWhittakerM κ (-μ) z / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerM κ μ z / Gamma (1 / 2 - μ - κ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hp : 1 / 2 + μ ≠ 0 := fun h => hμ (-1) (by
      push_cast
      linear_combination 2 * h)
    rw [whittakerW_def, zero_cpow hp]
    simp
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_eq_div_sin κ hμ,
    regularizedWhittakerMLog_log _ _ hz, regularizedWhittakerMLog_log _ _ hz]

/-- **DLMF 13.14.33**: for `2μ ∉ ℤ` and every `z`,
`W_{κ,μ}(z) = Γ(−2μ) M_{κ,μ}(z) / Γ(½ − μ − κ) + Γ(2μ) M_{κ,−μ}(z) / Γ(½ + μ − κ)`. -/
theorem whittakerW_eq_whittakerM_add (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (z : ℂ) :
    whittakerW κ μ z = Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) * whittakerM κ μ z +
      Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * whittakerM κ (-μ) z := by
  -- the reflection formula turns the Gamma factors into `∓π / sin 2πμ`
  have h₁ : Gamma (-2 * μ) * Gamma (1 + 2 * μ) = -(π / sin (2 * π * μ)) := by
    have hb : 1 - -2 * μ = 1 + 2 * μ := by ring
    have harg : (π : ℂ) * (-2 * μ) = -(2 * π * μ) := by ring
    have h := Gamma_mul_Gamma_one_sub (-2 * μ)
    rwa [hb, harg, sin_neg, div_neg] at h
  have hb : 1 + 2 * -μ = 1 - 2 * μ := by ring
  rw [whittakerW_eq_div_sin κ hμ z, whittakerM_eq_Gamma_mul_regularizedWhittakerM,
    whittakerM_eq_Gamma_mul_regularizedWhittakerM, hb]
  linear_combination (-(regularizedWhittakerM κ μ z / Gamma (1 / 2 - μ - κ))) * h₁ -
    regularizedWhittakerM κ (-μ) z / Gamma (1 / 2 + μ - κ) *
      Gamma_two_mul_mul_Gamma_one_sub_two_mul μ

/-! ### Wronskians -/

/-- `𝐌_{κ,−μ}` is the Whittaker prefactor of `𝐌_{κ,μ}` times the second solution
`z^{1−b} 𝐌(a − b + 1, 2 − b, z)` of Kummer's equation at `a = ½ + μ − κ`, `b = 1 + 2μ`. -/
private theorem regularizedWhittakerM_neg_eq (κ μ z : ℂ) :
    regularizedWhittakerM κ (-μ) z = cexp (-(z / 2)) * z ^ (1 / 2 + μ) *
      (z ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- at `z = 0` both sides vanish: `½ + μ` and `1 − (1 + 2μ)` are not both `0`
    rw [regularizedWhittakerM_zero_right]
    rcases eq_or_ne (1 / 2 + μ) 0 with h | h
    · have h' : 1 - (1 + 2 * μ) ≠ 0 := fun h' =>
        one_ne_zero (α := ℂ) (by linear_combination 2 * h + h')
      rw [zero_cpow h', zero_mul, mul_zero]
    · rw [zero_cpow h, mul_zero, zero_mul]
  rw [← regularizedWhittakerMLog_log _ _ hz, regularizedWhittakerMLog_neg_eq, exp_log hz,
    cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz, mul_comm (log z), mul_comm (log z), neg_div]

/-- If `G = E g` near `z` for the Whittaker prefactor `E(t) = e^{−t/2} t^{½+μ}` of
`𝐌_{κ,μ} = E 𝐌(a, b, ·)`, and the Kummer Wronskian of `𝐌(a, b, ·)` and `g` is
`c z^{−b} e^z`, then `𝒲{𝐌_{κ,μ}, G}(z) = c`: by `DifferentiableAt.wronskian_mul` the Wronskian
picks up the factor `E(z)² = e^{−z} z^b`, which cancels `z^{−b} e^z`. Here `a = ½ + μ − κ` and
`b = 1 + 2μ`; this is the common step of 13.14.25 and 13.14.26. -/
private theorem wronskian_regularizedWhittakerM_of_eventuallyEq (κ μ : ℂ) {z c : ℂ}
    (hz : z ∈ slitPlane) {G g : ℂ → ℂ}
    (hG : G =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) * g t)
    (hg : DifferentiableAt ℂ g z)
    (hfg : regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z * deriv g z -
        deriv (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z * g z =
      c * (z ^ (-(1 + 2 * μ)) * cexp z)) :
    regularizedWhittakerM κ μ z * deriv G z - deriv (regularizedWhittakerM κ μ) z * G z = c := by
  have hz0 := slitPlane_ne_zero hz
  have hF : regularizedWhittakerM κ μ = fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} t :=
    funext fun t => by rw [regularizedWhittakerM_def, neg_div]
  have hdE : DifferentiableAt ℂ (fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ)) z :=
    ((differentiableAt_id.div_const 2).neg.cexp).mul (differentiableAt_id.cpow_const hz)
  have hE : (cexp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 = cexp (-z) * z ^ (1 + 2 * μ) := by
    rw [sq, mul_mul_mul_comm, ← Complex.exp_add, ← cpow_add _ _ hz0]
    congr 2 <;> ring
  have hpow : z ^ (1 + 2 * μ) * z ^ (-(1 + 2 * μ)) = 1 := by
    rw [← cpow_add _ _ hz0, add_neg_cancel, cpow_zero]
  have hexp : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, exp_zero]
  rw [hG.deriv_eq, hG.eq_of_nhds, hF,
    hdE.wronskian_mul (differentiable_regularizedHGFun_of_card_le (by simp) z) hg, hE, hfg]
  linear_combination c * (cexp (-z) * cexp z * hpow + hexp)

/-- **DLMF 13.14.25**, regularized: on the slit plane, for all `κ` and `μ`,
`𝐌_{κ,μ}(z) 𝐌_{κ,−μ}'(z) − 𝐌_{κ,μ}'(z) 𝐌_{κ,−μ}(z) = −sin(2πμ)/π`. -/
theorem wronskian_regularizedWhittakerM_regularizedWhittakerM_neg (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (regularizedWhittakerM κ (-μ)) z -
        deriv (regularizedWhittakerM κ μ) z * regularizedWhittakerM κ (-μ) z =
      -(sin (2 * π * μ) / π) := by
  have hG : regularizedWhittakerM κ (-μ) =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      (fun w => w ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} w) t :=
    Filter.Eventually.of_forall fun t => regularizedWhittakerM_neg_eq κ μ t
  refine wronskian_regularizedWhittakerM_of_eventuallyEq κ μ hz hG
    ((differentiableOn_cpow_mul_regularizedHGFun_singleton _ _).differentiableAt
      (isOpen_slitPlane.mem_nhds hz)) ?_
  rw [wronskian_regularizedHGFun_singleton_cpow_mul _ _ hz, sin_pi_mul_one_add_two_mul]
  ring

/-- **DLMF 13.14.25**: on the slit plane, for `2μ ∉ ℤ ∖ {0}`,
`M_{κ,μ}(z) M_{κ,−μ}'(z) − M_{κ,μ}'(z) M_{κ,−μ}(z) = −2μ`. -/
theorem wronskian_whittakerM_whittakerM_neg (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, n ≠ 0 → 2 * μ ≠ n)
    {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerM κ (-μ)) z -
        deriv (whittakerM κ μ) z * whittakerM κ (-μ) z = -(2 * μ) := by
  -- `Γ(1 + 2μ) Γ(1 − 2μ) sin(2πμ) / π = 2μ`, by the reflection formula off `2μ ∈ ℤ`
  have key : Gamma (1 + 2 * μ) * Gamma (1 - 2 * μ) * -(sin (2 * π * μ) / π) = -(2 * μ) := by
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs : sin (2 * π * μ) ≠ 0 := by
      rw [Ne, Complex.sin_eq_zero_iff]
      rintro ⟨k, hk⟩
      have hk' : 2 * μ = k := by
        apply mul_right_cancel₀ hπ
        linear_combination hk
      exact hμ k (by rintro rfl; exact hμ0 (by simpa using hk')) hk'
    have hq : π / sin (2 * π * μ) * (sin (2 * π * μ) / π) = 1 := by
      rw [div_mul_div_comm, mul_comm (π : ℂ), div_self (mul_ne_zero hs hπ)]
    have hb : 1 + 2 * μ = 2 * μ + 1 := by ring
    have h := Gamma_two_mul_mul_Gamma_one_sub_two_mul μ
    rw [hb, Gamma_add_one _ (by simpa using hμ0)]
    linear_combination (-(2 * μ) * (sin (2 * π * μ) / π)) * h - 2 * μ * hq
  have hM (ν : ℂ) : whittakerM κ ν = fun t => Gamma (1 + 2 * ν) * regularizedWhittakerM κ ν t :=
    funext (whittakerM_eq_Gamma_mul_regularizedWhittakerM κ ν)
  have hb : 1 + 2 * -μ = 1 - 2 * μ := by ring
  rw [hM, hM, deriv_const_mul_field', deriv_const_mul_field', hb]
  linear_combination Gamma (1 + 2 * μ) * Gamma (1 - 2 * μ) *
    wronskian_regularizedWhittakerM_regularizedWhittakerM_neg κ μ hz + key

/-- **DLMF 13.14.26**, regularized: on the slit plane, for all `κ` and `μ`,
`𝐌_{κ,μ}(z) W_{κ,μ}'(z) − 𝐌_{κ,μ}'(z) W_{κ,μ}(z) = −1/Γ(½ + μ − κ)`. At
`½ + μ − κ ∈ {0, −1, −2, …}` both sides vanish. -/
theorem wronskian_regularizedWhittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (1 / 2 + μ - κ))⁻¹ := by
  have hG : whittakerW κ μ =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t :=
    Eventually.of_forall fun t => by rw [whittakerW_def, neg_div]
  refine wronskian_regularizedWhittakerM_of_eventuallyEq κ μ hz hG
    (analyticOnNhd_kummerU _ _ z hz).differentiableAt ?_
  rw [wronskian_regularizedHGFun_singleton_kummerU _ _ hz]
  ring

/-- **DLMF 13.14.26**: on the slit plane, for all `κ` and `μ`,
`M_{κ,μ}(z) W_{κ,μ}'(z) − M_{κ,μ}'(z) W_{κ,μ}(z) = −Γ(1 + 2μ)/Γ(½ + μ − κ)`. Both sides vanish
where `Γ(1 + 2μ)` has a pole, by Mathlib's convention `Γ(−n) = 0`. -/
theorem wronskian_whittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerW κ μ) z - deriv (whittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (1 + 2 * μ) / Gamma (1 / 2 + μ - κ)) := by
  have hM : whittakerM κ μ = fun t => Gamma (1 + 2 * μ) * regularizedWhittakerM κ μ t :=
    funext (whittakerM_eq_Gamma_mul_regularizedWhittakerM κ μ)
  rw [hM, deriv_const_mul_field']
  linear_combination Gamma (1 + 2 * μ) * wronskian_regularizedWhittakerM_whittakerW κ μ hz

/-- **DLMF 13.14.28**, regularized: on the slit plane, for all `κ` and `μ`,
`𝐌_{κ,−μ}(z) W_{κ,μ}'(z) − 𝐌_{κ,−μ}'(z) W_{κ,μ}(z) = −1/Γ(½ − μ − κ)`. -/
theorem wronskian_regularizedWhittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ (-μ)) z * whittakerW κ μ z =
      -(Gamma (1 / 2 - μ - κ))⁻¹ := by
  have hz0 := slitPlane_ne_zero hz
  -- 13.14.26 at `−μ`, with `W_{κ,−μ} = W_{κ,μ}` near `z` by 13.14.31
  have hW : whittakerW κ (-μ) =ᶠ[𝓝 z] whittakerW κ μ :=
    (eventually_ne_nhds hz0).mono fun t ht => whittakerW_neg κ μ ht
  have ha : 1 / 2 + -μ - κ = 1 / 2 - μ - κ := by ring
  have h := wronskian_regularizedWhittakerM_whittakerW κ (-μ) hz
  rwa [hW.deriv_eq, hW.eq_of_nhds, ha] at h

/-- **DLMF 13.14.28**: on the slit plane, for all `κ` and `μ`,
`M_{κ,−μ}(z) W_{κ,μ}'(z) − M_{κ,−μ}'(z) W_{κ,μ}(z) = −Γ(1 − 2μ)/Γ(½ − μ − κ)`. Both sides vanish
where `Γ(1 − 2μ)` has a pole. -/
theorem wronskian_whittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (whittakerM κ (-μ)) z * whittakerW κ μ z =
      -(Gamma (1 - 2 * μ) / Gamma (1 / 2 - μ - κ)) := by
  have hb : 1 + 2 * -μ = 1 - 2 * μ := by ring
  have hM : whittakerM κ (-μ) = fun t => Gamma (1 - 2 * μ) * regularizedWhittakerM κ (-μ) t :=
    funext fun t => by rw [whittakerM_eq_Gamma_mul_regularizedWhittakerM, hb]
  rw [hM, deriv_const_mul_field']
  linear_combination Gamma (1 - 2 * μ) * wronskian_regularizedWhittakerM_neg_whittakerW κ μ hz

end Complex
