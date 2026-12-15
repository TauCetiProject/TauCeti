/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Wronskian

/-!
# Whittaker functions: the symmetry in `μ`, the connection formulas and the Wronskians

With the regularized Whittaker function `𝐌_{κ,μ}` (`Complex.regularizedWhittakerM`), Whittaker's
`M_{κ,μ} = Γ(1 + 2μ) 𝐌_{κ,μ}` (`Complex.whittakerM`) and `W_{κ,μ}` (`Complex.whittakerW`), this
file links the solutions of Whittaker's equation `W'' + (−¼ + κ/z + (¼ − μ²)/z²) W = 0` at the
origin, `𝐌_{κ,±μ}`, to those recessive at infinity, `W_{κ,μ}(z)` and `W_{−κ,μ}(e^{±πi} z)`:

* the symmetry `W_{κ,−μ}(z) = W_{κ,μ}(z)` (DLMF 13.14.31);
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

The value `W_{−κ,μ}(e^{±πi} z)` is `Complex.whittakerWLog (-κ) μ (log z ± πi)`, so every
statement holds for every `z ≠ 0`; on the logarithmic plane the identities hold for every `w`.

## Main results

* `Complex.whittakerWLog_neg`, `Complex.whittakerW_neg`: DLMF 13.14.31;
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
`a = ½ + μ − κ` and `b = 1 + 2μ`: 13.14.31 is Kummer's second transformation
`U(a, b, z) = z^{1−b} U(a − b + 1, 2 − b, z)` (DLMF 13.2.40), 13.14.32 is the connection formula
DLMF 13.2.41, 13.14.33 is the bracket DLMF 13.2.42, and the Wronskians are DLMF 13.2.33 and
13.2.34 multiplied by the square `e^{−z} z^{1+2μ}` of the prefactor. Since `Γ(1 + 2μ) Γ(1 − 2μ)`
is `2πμ / sin 2πμ`, the regularized Wronskian `−sin(2πμ)/π` becomes DLMF's `−2μ`.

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

/-! ### The symmetry in `μ` -/

/-- **DLMF 13.14.31** on the logarithmic plane: `W_{κ,−μ}(e^w) = W_{κ,μ}(e^w)`, for all `κ`, `μ`
and `w`. -/
@[simp]
theorem whittakerWLog_neg (κ μ w : ℂ) : whittakerWLog κ (-μ) w = whittakerWLog κ μ w := by
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ := by ring
  have hb : 2 - (1 + 2 * μ) = 1 + 2 * -μ := by ring
  have he : cexp ((1 / 2 + μ) * w) * cexp ((1 - (1 + 2 * μ)) * w) = cexp ((1 / 2 + -μ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [whittakerWLog_def, whittakerWLog_def κ μ,
    kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub (1 / 2 + μ - κ), ha, hb, ← he]
  ring

/-- **DLMF 13.14.31**: `W_{κ,−μ}(z) = W_{κ,μ}(z)`, for all `κ`, `μ` and every `z ≠ 0`. -/
@[simp]
theorem whittakerW_neg (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) : whittakerW κ (-μ) z = whittakerW κ μ z := by
  rw [← whittakerWLog_log _ _ hz, ← whittakerWLog_log _ _ hz, whittakerWLog_neg]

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

/-- **DLMF 13.14.33** in regularized form on the logarithmic plane: for `2μ ∉ ℤ` and every `w`,
`W_{κ,μ}(e^w) = (π / sin 2πμ) (𝐌_{κ,−μ}(e^w) / Γ(½ + μ − κ) − 𝐌_{κ,μ}(e^w) / Γ(½ − μ − κ))`. -/
theorem whittakerWLog_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (w : ℂ) :
    whittakerWLog κ μ w = π / sin (2 * π * μ) *
      (regularizedWhittakerMLog κ (-μ) w / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerMLog κ μ w / Gamma (1 / 2 - μ - κ)) := by
  have hb : ∀ n : ℤ, 1 + 2 * μ ≠ n := fun n h => hμ (n - 1) (by
    push_cast
    linear_combination h)
  have hs : sin (π * (1 + 2 * μ)) = -sin (2 * π * μ) := by
    rw [show (π : ℂ) * (1 + 2 * μ) = 2 * π * μ + π by ring, sin_add_pi]
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ := by ring
  have hb' : 2 - (1 + 2 * μ) = 1 + 2 * -μ := by ring
  have hg : 1 / 2 + -μ - κ = 1 / 2 - μ - κ := by ring
  have he : cexp ((1 / 2 + μ) * w) * cexp ((1 - (1 + 2 * μ)) * w) = cexp ((1 / 2 + -μ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [whittakerWLog_def, kummerULog_eq_div_sin _ hb, kummerUBracket_def, ha, hb', hs,
    regularizedWhittakerMLog_def, regularizedWhittakerMLog_def, ← he, hg, div_neg]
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
    have h := Gamma_mul_Gamma_one_sub (-2 * μ)
    rwa [show 1 - -2 * μ = 1 + 2 * μ by ring, show (π : ℂ) * (-2 * μ) = -(2 * π * μ) by ring,
      sin_neg, div_neg] at h
  have h₂ : Gamma (2 * μ) * Gamma (1 - 2 * μ) = π / sin (2 * π * μ) := by
    rw [Gamma_mul_Gamma_one_sub, show (π : ℂ) * (2 * μ) = 2 * π * μ by ring]
  rw [whittakerW_eq_div_sin κ hμ z, whittakerM_eq_Gamma_mul_regularizedWhittakerM,
    whittakerM_eq_Gamma_mul_regularizedWhittakerM, show 1 + 2 * -μ = 1 - 2 * μ by ring]
  linear_combination (-(regularizedWhittakerM κ μ z / Gamma (1 / 2 - μ - κ))) * h₁ -
    regularizedWhittakerM κ (-μ) z / Gamma (1 / 2 + μ - κ) * h₂

/-! ### Wronskians -/

/-- The Wronskian of two functions with the Whittaker prefactor `E(t) = e^{−t/2} t^{½+μ}` is
`E(z)² = e^{−z} z^{1+2μ}` times the Wronskian of the Kummer factors. -/
private theorem wronskian_of_eventuallyEq_exp_mul_cpow_mul {μ z : ℂ} (hz : z ∈ slitPlane)
    {F G f g : ℂ → ℂ} (hF : F =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) * f t)
    (hG : G =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) * g t)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    F z * deriv G z - deriv F z * G z =
      cexp (-z) * z ^ (1 + 2 * μ) * (f z * deriv g z - deriv f z * g z) := by
  have hE : cexp (-(z / 2)) * z ^ (1 / 2 + μ) * (cexp (-(z / 2)) * z ^ (1 / 2 + μ)) =
      cexp (-z) * z ^ (1 + 2 * μ) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← cpow_add _ _ (slitPlane_ne_zero hz)]
    congr 2 <;> ring
  rw [hF.deriv_eq, hG.deriv_eq, hF.eq_of_nhds, hG.eq_of_nhds,
    (hasDerivAt_exp_mul_cpow_mul hf.hasDerivAt hz).deriv,
    (hasDerivAt_exp_mul_cpow_mul hg.hasDerivAt hz).deriv]
  linear_combination (f z * deriv g z - deriv f z * g z) * hE

/-- `𝐌_{κ,−μ}` is the Whittaker prefactor of `𝐌_{κ,μ}` times the second solution
`z^{1−b} 𝐌(a − b + 1, 2 − b, z)` of Kummer's equation at `a = ½ + μ − κ`, `b = 1 + 2μ`. -/
private theorem regularizedWhittakerM_neg_eq (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerM κ (-μ) z = cexp (-(z / 2)) * z ^ (1 / 2 + μ) *
      (z ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} z) := by
  have hpow : z ^ (1 / 2 + μ) * z ^ (1 - (1 + 2 * μ)) = z ^ (1 / 2 + -μ) := by
    rw [← cpow_add _ _ hz]
    congr 1
    ring
  rw [regularizedWhittakerM_def, neg_div, show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ by
    ring, show 2 - (1 + 2 * μ) = 1 + 2 * -μ by ring, ← hpow]
  ring

/-- **DLMF 13.14.25**, regularized: on the slit plane, for all `κ` and `μ`,
`𝐌_{κ,μ}(z) 𝐌_{κ,−μ}'(z) − 𝐌_{κ,μ}'(z) 𝐌_{κ,−μ}(z) = −sin(2πμ)/π`. -/
theorem wronskian_regularizedWhittakerM_regularizedWhittakerM_neg (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (regularizedWhittakerM κ (-μ)) z -
        deriv (regularizedWhittakerM κ μ) z * regularizedWhittakerM κ (-μ) z =
      -(sin (2 * π * μ) / π) := by
  have hz0 := slitPlane_ne_zero hz
  have hF : regularizedWhittakerM κ μ =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} t :=
    Eventually.of_forall fun t => by rw [regularizedWhittakerM_def, neg_div]
  have hG : regularizedWhittakerM κ (-μ) =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      (fun w => w ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} w) t :=
    (eventually_ne_nhds hz0).mono fun t ht => regularizedWhittakerM_neg_eq κ μ ht
  have hs : sin (π * (1 + 2 * μ)) = -sin (2 * π * μ) := by
    rw [show (π : ℂ) * (1 + 2 * μ) = 2 * π * μ + π by ring, sin_add_pi]
  have hpow : z ^ (1 + 2 * μ) * z ^ (-(1 + 2 * μ)) = 1 := by
    rw [← cpow_add _ _ hz0, add_neg_cancel, cpow_zero]
  have hexp : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, exp_zero]
  rw [wronskian_of_eventuallyEq_exp_mul_cpow_mul hz hF hG
    (differentiable_regularizedHGFun_of_card_le (by simp) z)
    ((differentiableOn_cpow_mul_regularizedHGFun_singleton _ _).differentiableAt
      (isOpen_slitPlane.mem_nhds hz)), wronskian_regularizedHGFun_singleton_cpow_mul _ _ hz, hs]
  linear_combination (-(sin (2 * π * μ) / π)) * (cexp (-z) * cexp z * hpow + hexp)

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
    have hs : sin (2 * π * μ) ≠ 0 := by
      rw [Ne, Complex.sin_eq_zero_iff]
      rintro ⟨k, hk⟩
      have hk' : 2 * μ = k := by
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        apply mul_right_cancel₀ hπ
        linear_combination hk
      exact hμ k (by rintro rfl; exact hμ0 (by simpa using hk')) hk'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hq : π / sin (2 * π * μ) * (sin (2 * π * μ) / π) = 1 := by
      rw [div_mul_div_comm, mul_comm (π : ℂ), div_self (mul_ne_zero hs hπ)]
    have h := Gamma_mul_Gamma_one_sub (2 * μ)
    rw [show (π : ℂ) * (2 * μ) = 2 * π * μ by ring] at h
    rw [show 1 + 2 * μ = 2 * μ + 1 by ring, Gamma_add_one _ (by simpa using hμ0)]
    linear_combination (-(2 * μ) * (sin (2 * π * μ) / π)) * h - 2 * μ * hq
  have hM (ν : ℂ) : whittakerM κ ν = fun t => Gamma (1 + 2 * ν) * regularizedWhittakerM κ ν t :=
    funext (whittakerM_eq_Gamma_mul_regularizedWhittakerM κ ν)
  rw [hM, hM, deriv_const_mul_field', deriv_const_mul_field', show 1 + 2 * -μ = 1 - 2 * μ by ring]
  linear_combination Gamma (1 + 2 * μ) * Gamma (1 - 2 * μ) *
    wronskian_regularizedWhittakerM_regularizedWhittakerM_neg κ μ hz + key

/-- **DLMF 13.14.26**, regularized: on the slit plane, for all `κ` and `μ`,
`𝐌_{κ,μ}(z) W_{κ,μ}'(z) − 𝐌_{κ,μ}'(z) W_{κ,μ}(z) = −1/Γ(½ + μ − κ)`. At
`½ + μ − κ ∈ {0, −1, −2, …}` both sides vanish. -/
theorem wronskian_regularizedWhittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (1 / 2 + μ - κ))⁻¹ := by
  have hz0 := slitPlane_ne_zero hz
  have hF : regularizedWhittakerM κ μ =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} t :=
    Eventually.of_forall fun t => by rw [regularizedWhittakerM_def, neg_div]
  have hG : whittakerW κ μ =ᶠ[𝓝 z] fun t => cexp (-(t / 2)) * t ^ (1 / 2 + μ) *
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t :=
    Eventually.of_forall fun t => by rw [whittakerW_def, neg_div]
  have hpow : z ^ (1 + 2 * μ) * z ^ (-(1 + 2 * μ)) = 1 := by
    rw [← cpow_add _ _ hz0, add_neg_cancel, cpow_zero]
  have hexp : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, exp_zero]
  rw [wronskian_of_eventuallyEq_exp_mul_cpow_mul hz hF hG
    (differentiable_regularizedHGFun_of_card_le (by simp) z)
    (analyticOnNhd_kummerU _ _ z hz).differentiableAt,
    wronskian_regularizedHGFun_singleton_kummerU _ _ hz]
  linear_combination (-(Gamma (1 / 2 + μ - κ))⁻¹) * (cexp (-z) * cexp z * hpow + hexp)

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
  have h := wronskian_regularizedWhittakerM_whittakerW κ (-μ) hz
  rwa [hW.deriv_eq, hW.eq_of_nhds, show 1 / 2 + -μ - κ = 1 / 2 - μ - κ by ring] at h

/-- **DLMF 13.14.28**: on the slit plane, for all `κ` and `μ`,
`M_{κ,−μ}(z) W_{κ,μ}'(z) − M_{κ,−μ}'(z) W_{κ,μ}(z) = −Γ(1 − 2μ)/Γ(½ − μ − κ)`. Both sides vanish
where `Γ(1 − 2μ)` has a pole. -/
theorem wronskian_whittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (whittakerM κ (-μ)) z * whittakerW κ μ z =
      -(Gamma (1 - 2 * μ) / Gamma (1 / 2 - μ - κ)) := by
  have hM : whittakerM κ (-μ) = fun t => Gamma (1 - 2 * μ) * regularizedWhittakerM κ (-μ) t :=
    funext fun t => by
      rw [whittakerM_eq_Gamma_mul_regularizedWhittakerM, show 1 + 2 * -μ = 1 - 2 * μ by ring]
  rw [hM, deriv_const_mul_field']
  linear_combination Gamma (1 - 2 * μ) * wronskian_regularizedWhittakerM_neg_whittakerW κ μ hz

end Complex
