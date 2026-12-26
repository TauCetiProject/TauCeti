/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch

/-!
# Recurrences and derivatives of the Legendre functions of the first kind

The recurrences in the degree and the order of DLMF §14.10, for all complex degrees `ν` and
orders `μ`: DLMF 14.10.1-14.10.5 for the Ferrers function `P^μ_ν = Complex.ferrersP ν μ`
(upright in DLMF) on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, and DLMF 14.10.3-14.10.7 for
the associated Legendre function `P^μ_ν = Complex.associatedLegendreP ν μ` on the cut plane
`ℂ \ (-∞, 1]`, where the square root of `z² - 1` is `(z - 1)^{1/2} (z + 1)^{1/2}`. The degree
recurrence 14.10.3 holds at every `z`, because the power prefactor is common to its three terms,
and 14.10.1, 14.10.2 for `ferrersP` hold for `z ∉ [1, ∞)`, where on `(-∞, -1]` the values are
junk. The derivative formulas 14.10.4 and 14.10.5 are stated as `HasDerivAt`.

After the prefactors `((1 + z) / (1 - z))^{μ/2}`, respectively `((z + 1) / (z - 1))^{μ/2}`, are
removed, each relation is a combination of Gauss's contiguous relations
(`Complex.regularizedGaussHypergeometric_contiguous_15_5_11` and its companions) and of the
derivative formula DLMF 15.5.1 for the principal branch `𝐅` of the regularized hypergeometric
function at `(1 - z) / 2`. The contiguous relations hold for all parameters at every argument,
and the derivative formula on the cut plane of `𝐅`, so no identity theorem is needed. The order
shifts use the half-order identities of the prefactors in
`TauCeti.Analysis.SpecialFunctions.Legendre.Branch`.

## Main results

* `Complex.ferrersP_recurrence_14_10_1`, `Complex.ferrersP_recurrence_14_10_2`,
  `Complex.ferrersP_recurrence_14_10_3`: DLMF 14.10.1-14.10.3 for `ferrersP`.
* `Complex.hasDerivAt_ferrersP`, `Complex.hasDerivAt_ferrersP_degree_sub_one`: the derivative of
  `ferrersP` in the forms DLMF 14.10.4 and 14.10.5.
* `Complex.associatedLegendreP_recurrence_14_10_3`,
  `Complex.associatedLegendreP_recurrence_14_10_6`,
  `Complex.associatedLegendreP_recurrence_14_10_7`: DLMF 14.10.3, 14.10.6, 14.10.7 for
  `associatedLegendreP`.
* `Complex.hasDerivAt_associatedLegendreP`,
  `Complex.hasDerivAt_associatedLegendreP_degree_sub_one`: the derivative of
  `associatedLegendreP` in the forms DLMF 14.10.4 and 14.10.5.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, §13.3,
  (13.10)-(13.12), pp. 176-177.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §15·21, p. 307.
* N. N. Lebedev, *Special Functions and Their Applications*, (7.12.10)-(7.12.16), pp. 194-195.
* NIST *Digital Library of Mathematical Functions*, 14.10.1-14.10.7 and §14.10(ii),
  <https://dlmf.nist.gov/14.10>.
* The proofs are adapted from B. Braams, `lean-DLMF`, files
  `DLMF/Legendre/HypergeometricRecurrences.lean` and `DLMF/Legendre/AssociatedRecurrences.lean`,
  <https://github.com/bjbraams/lean-DLMF>, which prove these relations on `(-1, 1)` and on the
  cut plane.
-/

public section

namespace Complex

local notation "𝐅" => regularizedGaussHypergeometric

/-! ### Relations of the hypergeometric factor -/

/-- The balanced relation `2 𝐅(-a, a; c; w) = 𝐅(1 - a, a; c; w) + 𝐅(-a, a + 1; c; w)`. -/
private theorem regularizedGaussHypergeometric_balanced (a c w : ℂ) :
    2 * 𝐅 (-a) a c w - 𝐅 (1 - a) a c w - 𝐅 (-a) (a + 1) c w = 0 := by
  have h₁ := regularizedGaussHypergeometric_shift_b (-a) a c w
  have h₂ := regularizedGaussHypergeometric_shift_b a (-a) c w
  rw [regularizedGaussHypergeometric_comm a (-a), regularizedGaussHypergeometric_comm a (-a + 1),
    regularizedGaussHypergeometric_comm (a + 1) (-a + 1)] at h₂
  ring_nf at h₁ h₂ ⊢
  linear_combination h₁ + h₂

/-- The relation of the hypergeometric factors of three consecutive degrees. -/
private theorem regularizedGaussHypergeometric_legendre_degree (ν c w : ℂ) :
    (ν + c) * 𝐅 (-ν - 1) (ν + 2) c w - (2 * ν + 1) * (1 - 2 * w) * 𝐅 (-ν) (ν + 1) c w +
      (ν + 1 - c) * 𝐅 (-ν + 1) ν c w = 0 := by
  have E1 := regularizedGaussHypergeometric_contiguous_15_5_12 (-ν - 1) (ν + 1) c w
  have E2 := regularizedGaussHypergeometric_contiguous_15_5_12 (-ν) ν c w
  have E3 := regularizedGaussHypergeometric_contiguous_15_5_11 (-ν) (ν + 1) c w
  have E4 := regularizedGaussHypergeometric_contiguous_15_5_13 (-ν) (ν + 1) c w
  have B1 := regularizedGaussHypergeometric_balanced (ν + 1) c w
  have B2 := regularizedGaussHypergeometric_balanced ν c w
  ring_nf at E1 E2 E3 E4 B1 B2 ⊢
  linear_combination -E1 - E2 + 2 * E3 + 2 * E4 - (c - 1) * (B1 - B2)

/-- The relation behind the derivative formula, before multiplying by the prefactor. -/
private theorem regularizedGaussHypergeometric_legendre_derivative (ν c w : ℂ) :
    (1 - c) * 𝐅 (-ν) (ν + 1) c w +
      2 * w * (1 - w) * ν * (ν + 1) * 𝐅 (-ν + 1) (ν + 2) (c + 1) w -
      (ν + 1 - c) * 𝐅 (-ν + 1) ν c w + ν * (1 - 2 * w) * 𝐅 (-ν) (ν + 1) c w = 0 := by
  have S := regularizedGaussHypergeometric_shift_b (-ν) (ν + 1) c w
  have E12 := regularizedGaussHypergeometric_contiguous_15_5_12 (-ν) (ν + 1) c w
  have E2 := regularizedGaussHypergeometric_contiguous_15_5_12 (-ν) ν c w
  have E4 := regularizedGaussHypergeometric_contiguous_15_5_13 (-ν) (ν + 1) c w
  have B2 := regularizedGaussHypergeometric_balanced ν c w
  ring_nf at S E12 E2 E4 B2 ⊢
  linear_combination -2 * (1 - w) * ((ν + 1) * S - E12) + E2 - 2 * E4 - (c - 1) * B2

/-- The relation of the hypergeometric factors of consecutive degree and order. -/
private theorem regularizedGaussHypergeometric_legendre_order (ν c w : ℂ) :
    (2 - 2 * w) * 𝐅 (ν + 1) (-ν) (c - 1) w - (ν + c) * 𝐅 (ν + 2) (-ν - 1) c w +
      (ν + 2 - c) * (1 - 2 * w) * 𝐅 (ν + 1) (-ν) c w = 0 := by
  have he := regularizedGaussHypergeometric_contiguous_15_5_17 (-ν) (ν + 1) c w
  have hb := regularizedGaussHypergeometric_balanced (ν + 1) c w
  rw [regularizedGaussHypergeometric_comm (ν + 1) (-ν) (c - 1),
    regularizedGaussHypergeometric_comm (ν + 2) (-ν - 1),
    regularizedGaussHypergeometric_comm (ν + 1) (-ν) c]
  ring_nf at he hb ⊢
  linear_combination -2 * he + (ν + c) * hb

/-- The relation of the hypergeometric factors of three consecutive orders. -/
private theorem regularizedGaussHypergeometric_legendre_orders (ν c w : ℂ) :
    (2 - 2 * w) * 𝐅 (ν + 1) (-ν) (c - 2) w +
      2 * (2 - c) * (1 - 2 * w) * 𝐅 (ν + 1) (-ν) (c - 1) w +
      (ν + c - 1) * (ν + 2 - c) * (2 * w) * 𝐅 (ν + 1) (-ν) c w = 0 := by
  have he := regularizedGaussHypergeometric_contiguous_15_5_18 (ν + 1) (-ν) (c - 1) w
  ring_nf at he ⊢
  linear_combination -2 * he

/-! ### The Ferrers function -/

/-- **DLMF 14.10.1**: for all complex `ν`, `μ` and every `z` with `1 - z ∈ slitPlane`, that is
`z ∉ [1, ∞)`,
`P^{μ+2}_ν(z) + 2 (μ + 1) z (1 - z²)^{-1/2} P^{μ+1}_ν(z) + (ν - μ) (ν + μ + 1) P^μ_ν(z) = 0`,
with the principal power. On the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` this is DLMF's
recurrence; on `(-∞, -1]` all three values of `ferrersP` are the junk value `0`. -/
theorem ferrersP_recurrence_14_10_1 (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    ferrersP ν (μ + 2) z + 2 * (μ + 1) * z * (1 - z ^ 2) ^ (-2⁻¹ : ℂ) * ferrersP ν (μ + 1) z +
      (ν - μ) * (ν + μ + 1) * ferrersP ν μ z = 0 := by
  by_cases hz₂ : 1 + z ∉ slitPlane
  · have h₀ (a b c : ℂ) : 𝐅 a b c ((1 - z) / 2) = 0 :=
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane
        (mt one_sub_one_sub_div_two_mem_slitPlane_iff.1 hz₂)
    simp only [ferrersP_def, h₀, mul_zero, add_zero]
  rw [not_not] at hz₂
  have hm := slitPlane_ne_zero hz₁
  have hR : (1 + z) / (1 - z) ≠ 0 := div_ne_zero (slitPlane_ne_zero hz₂) hm
  have hg := one_sub_sq_cpow_neg_half_mul_one_add_div_one_sub_cpow hz₁ hz₂ (μ / 2)
  have he := regularizedGaussHypergeometric_legendre_orders ν (1 - μ) ((1 - z) / 2)
  simp only [ferrersP_def]
  rw [show (μ + 2) / 2 = μ / 2 + 1 by ring, cpow_add _ _ hR, cpow_one,
    show (μ + 1) / 2 = μ / 2 + 2⁻¹ by ring, show 1 - (μ + 2) = 1 - μ - 2 by ring,
    show 1 - (μ + 1) = 1 - μ - 1 by ring]
  linear_combination (norm := (field_simp; ring))
    ((1 + z) / (1 - z)) ^ (μ / 2) / (1 - z) * he +
      2 * (μ + 1) * z * 𝐅 (ν + 1) (-ν) (1 - μ - 1) ((1 - z) / 2) * hg

/-- **DLMF 14.10.2**: for all complex `ν`, `μ` and every `z` with `1 - z ∈ slitPlane`, that is
`z ∉ [1, ∞)`,
`(1 - z²)^{1/2} P^{μ+1}_ν(z) - (ν - μ + 1) P^μ_{ν+1}(z) + (ν + μ + 1) z P^μ_ν(z) = 0`, with the
principal power. On the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` this is DLMF's recurrence; on
`(-∞, -1]` the values of `ferrersP` are junk. -/
theorem ferrersP_recurrence_14_10_2 (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    (1 - z ^ 2) ^ (2⁻¹ : ℂ) * ferrersP ν (μ + 1) z - (ν - μ + 1) * ferrersP (ν + 1) μ z +
      (ν + μ + 1) * z * ferrersP ν μ z = 0 := by
  have hg := one_sub_sq_cpow_half_mul_one_add_div_one_sub_cpow hz₁ (μ / 2)
  have he := regularizedGaussHypergeometric_legendre_order ν (1 - μ) ((1 - z) / 2)
  simp only [ferrersP_def]
  rw [show (μ + 1) / 2 = μ / 2 + 2⁻¹ by ring, show 1 - (μ + 1) = 1 - μ - 1 by ring,
    show ν + 1 + 1 = ν + 2 by ring, show -(ν + 1) = -ν - 1 by ring]
  linear_combination ((1 + z) / (1 - z)) ^ (μ / 2) * he +
    𝐅 (ν + 1) (-ν) (1 - μ - 1) ((1 - z) / 2) * hg

/-- The hypergeometric factors of three consecutive degrees, in the form of the degree
recurrence. -/
private theorem regularizedGaussHypergeometric_legendre_degree' (ν μ w : ℂ) :
    (ν - μ + 2) * 𝐅 (ν + 2 + 1) (-(ν + 2)) (1 - μ) w -
      (2 * ν + 3) * (1 - 2 * w) * 𝐅 (ν + 1 + 1) (-(ν + 1)) (1 - μ) w +
      (ν + μ + 1) * 𝐅 (ν + 1) (-ν) (1 - μ) w = 0 := by
  have he := regularizedGaussHypergeometric_legendre_degree (ν + 1) (1 - μ) w
  rw [regularizedGaussHypergeometric_comm (ν + 2 + 1),
    regularizedGaussHypergeometric_comm (ν + 1 + 1), regularizedGaussHypergeometric_comm (ν + 1)]
  ring_nf at he ⊢
  linear_combination he

/-- **DLMF 14.10.3**: for all complex `ν`, `μ`, `z`,
`(ν - μ + 2) P^μ_{ν+2}(z) - (2ν + 3) z P^μ_{ν+1}(z) + (ν + μ + 1) P^μ_ν(z) = 0`. The prefactor
`((1 + z) / (1 - z))^{μ/2}` is common to the three terms, so the relation holds at every `z`;
it is DLMF's recurrence on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, where `ferrersP` is
the Ferrers function. -/
theorem ferrersP_recurrence_14_10_3 (ν μ z : ℂ) :
    (ν - μ + 2) * ferrersP (ν + 2) μ z - (2 * ν + 3) * z * ferrersP (ν + 1) μ z +
      (ν + μ + 1) * ferrersP ν μ z = 0 := by
  simp only [ferrersP_def]
  linear_combination ((1 + z) / (1 - z)) ^ (μ / 2) *
    regularizedGaussHypergeometric_legendre_degree' ν μ ((1 - z) / 2)

/-- **DLMF 14.10.5**: on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, for all complex `ν`, `μ`,
`P^μ_ν` has derivative `((ν + μ) P^μ_{ν-1}(z) - ν z P^μ_ν(z)) / (1 - z²)` at `z`. -/
theorem hasDerivAt_ferrersP_degree_sub_one (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) :
    HasDerivAt (ferrersP ν μ)
      (((ν + μ) * ferrersP (ν - 1) μ z - ν * z * ferrersP ν μ z) / (1 - z ^ 2)) z := by
  have hne : 1 - z ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane_iff.mpr ⟨hz₁, hz₂⟩)
  have hF := (hasDerivAt_regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ)
    (one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz₂)).comp z
    (((hasDerivAt_id z).const_sub 1).div_const 2)
  have hd := (hasDerivAt_one_add_div_one_sub_cpow (μ / 2) hz₁ hz₂).mul hF
  refine (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => ferrersP_def ν μ y)).congr_deriv ?_
  simp only [Function.comp_apply, id]
  have he := regularizedGaussHypergeometric_legendre_derivative ν (1 - μ) ((1 - z) / 2)
  rw [ferrersP_def, ferrersP_def, regularizedGaussHypergeometric_comm (ν + 1),
    regularizedGaussHypergeometric_comm (ν - 1 + 1),
    regularizedGaussHypergeometric_comm (ν + 1 + 1), show ν + 1 + 1 = ν + 2 by ring,
    show -(ν - 1) = -ν + 1 by ring, show ν - 1 + 1 = ν by ring]
  linear_combination (norm := (field_simp; ring)) ((1 + z) / (1 - z)) ^ (μ / 2) * he / (1 - z ^ 2)

/-- **DLMF 14.10.4**: on the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, for all complex `ν`, `μ`,
`P^μ_ν` has derivative `((μ - ν - 1) P^μ_{ν+1}(z) + (ν + 1) z P^μ_ν(z)) / (1 - z²)` at `z`. -/
theorem hasDerivAt_ferrersP (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) :
    HasDerivAt (ferrersP ν μ)
      (((μ - ν - 1) * ferrersP (ν + 1) μ z + (ν + 1) * z * ferrersP ν μ z) / (1 - z ^ 2)) z := by
  refine (hasDerivAt_ferrersP_degree_sub_one ν μ hz₁ hz₂).congr_deriv ?_
  have hr := ferrersP_recurrence_14_10_3 (ν - 1) μ z
  rw [show ν - 1 + 2 = ν + 1 by ring, show ν - 1 + 1 = ν by ring] at hr
  congr 1
  linear_combination hr

/-! ### The associated Legendre function -/

/-- **DLMF 14.10.3** for `P^μ_ν` (DLMF §14.10(ii)): for all complex `ν`, `μ`, `z`,
`(ν - μ + 2) P^μ_{ν+2}(z) - (2ν + 3) z P^μ_{ν+1}(z) + (ν + μ + 1) P^μ_ν(z) = 0`. The prefactor
`((z + 1) / (z - 1))^{μ/2}` is common to the three terms, so the relation holds at every `z`;
it is DLMF's recurrence on the cut plane `ℂ \ (-∞, 1]`, where `associatedLegendreP` is the
associated Legendre function. -/
theorem associatedLegendreP_recurrence_14_10_3 (ν μ z : ℂ) :
    (ν - μ + 2) * associatedLegendreP (ν + 2) μ z -
      (2 * ν + 3) * z * associatedLegendreP (ν + 1) μ z +
      (ν + μ + 1) * associatedLegendreP ν μ z = 0 := by
  simp only [associatedLegendreP_def]
  linear_combination ((z + 1) / (z - 1)) ^ (μ / 2) *
    regularizedGaussHypergeometric_legendre_degree' ν μ ((1 - z) / 2)

/-- **DLMF 14.10.6**: on the cut plane `ℂ \ (-∞, 1]`, for all complex `ν`, `μ`,
`P^{μ+2}_ν(z) + 2 (μ + 1) z (z² - 1)^{-1/2} P^{μ+1}_ν(z) - (ν - μ) (ν + μ + 1) P^μ_ν(z) = 0`, with
`(z² - 1)^{-1/2} = (z - 1)^{-1/2} (z + 1)^{-1/2}` (principal powers). -/
theorem associatedLegendreP_recurrence_14_10_6 (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν (μ + 2) z +
      2 * (μ + 1) * z * ((z - 1) ^ (-2⁻¹ : ℂ) * (z + 1) ^ (-2⁻¹ : ℂ)) *
        associatedLegendreP ν (μ + 1) z -
      (ν - μ) * (ν + μ + 1) * associatedLegendreP ν μ z = 0 := by
  have hm := slitPlane_ne_zero hz
  have hR : (z + 1) / (z - 1) ≠ 0 :=
    div_ne_zero (slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)) hm
  have hg := sub_one_cpow_neg_half_mul_add_one_cpow_neg_half_mul_add_one_div_sub_one_cpow hz (μ / 2)
  have he := regularizedGaussHypergeometric_legendre_orders ν (1 - μ) ((1 - z) / 2)
  simp only [associatedLegendreP_def]
  rw [show (μ + 2) / 2 = μ / 2 + 1 by ring, cpow_add _ _ hR, cpow_one,
    show (μ + 1) / 2 = μ / 2 + 2⁻¹ by ring, show 1 - (μ + 2) = 1 - μ - 2 by ring,
    show 1 - (μ + 1) = 1 - μ - 1 by ring]
  linear_combination (norm := (field_simp; ring))
    ((z + 1) / (z - 1)) ^ (μ / 2) / (z - 1) * he +
      2 * (μ + 1) * z * 𝐅 (ν + 1) (-ν) (1 - μ - 1) ((1 - z) / 2) * hg

/-- **DLMF 14.10.7**: on the cut plane `ℂ \ (-∞, 1]`, for all complex `ν`, `μ`,
`(z² - 1)^{1/2} P^{μ+1}_ν(z) - (ν - μ + 1) P^μ_{ν+1}(z) + (ν + μ + 1) z P^μ_ν(z) = 0`, with
`(z² - 1)^{1/2} = (z - 1)^{1/2} (z + 1)^{1/2}` (principal powers). -/
theorem associatedLegendreP_recurrence_14_10_7 (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    (z - 1) ^ (2⁻¹ : ℂ) * (z + 1) ^ (2⁻¹ : ℂ) * associatedLegendreP ν (μ + 1) z -
      (ν - μ + 1) * associatedLegendreP (ν + 1) μ z +
      (ν + μ + 1) * z * associatedLegendreP ν μ z = 0 := by
  have hg := sub_one_cpow_half_mul_add_one_cpow_half_mul_add_one_div_sub_one_cpow hz (μ / 2)
  have he := regularizedGaussHypergeometric_legendre_order ν (1 - μ) ((1 - z) / 2)
  simp only [associatedLegendreP_def]
  rw [show (μ + 1) / 2 = μ / 2 + 2⁻¹ by ring, show 1 - (μ + 1) = 1 - μ - 1 by ring,
    show ν + 1 + 1 = ν + 2 by ring, show -(ν + 1) = -ν - 1 by ring]
  linear_combination ((z + 1) / (z - 1)) ^ (μ / 2) * he +
    𝐅 (ν + 1) (-ν) (1 - μ - 1) ((1 - z) / 2) * hg

/-- **DLMF 14.10.5** for `P^μ_ν` (DLMF §14.10(ii)): on the cut plane `ℂ \ (-∞, 1]`, for all
complex `ν`, `μ`, `P^μ_ν` has derivative `((ν + μ) P^μ_{ν-1}(z) - ν z P^μ_ν(z)) / (1 - z²)` at
`z`. -/
theorem hasDerivAt_associatedLegendreP_degree_sub_one (ν μ : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    HasDerivAt (associatedLegendreP ν μ)
      (((ν + μ) * associatedLegendreP (ν - 1) μ z - ν * z * associatedLegendreP ν μ z) /
        (1 - z ^ 2)) z := by
  have hp := add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz
  have hne : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = -((z - 1) * (z + 1)) by ring]
    exact neg_ne_zero.2 (mul_ne_zero (slitPlane_ne_zero hz) (slitPlane_ne_zero hp))
  have hF := (hasDerivAt_regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ)
    (one_sub_one_sub_div_two_mem_slitPlane_iff.2 (add_comm z 1 ▸ hp))).comp z
    (((hasDerivAt_id z).const_sub 1).div_const 2)
  have hd := (hasDerivAt_add_one_div_sub_one_cpow (μ / 2)
    (add_one_div_sub_one_mem_slitPlane hz)).mul hF
  refine (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => associatedLegendreP_def ν μ y)).congr_deriv ?_
  simp only [Function.comp_apply, id]
  have he := regularizedGaussHypergeometric_legendre_derivative ν (1 - μ) ((1 - z) / 2)
  rw [associatedLegendreP_def, associatedLegendreP_def, regularizedGaussHypergeometric_comm (ν + 1),
    regularizedGaussHypergeometric_comm (ν - 1 + 1),
    regularizedGaussHypergeometric_comm (ν + 1 + 1), show ν + 1 + 1 = ν + 2 by ring,
    show -(ν - 1) = -ν + 1 by ring, show ν - 1 + 1 = ν by ring]
  linear_combination (norm := (field_simp; ring)) ((z + 1) / (z - 1)) ^ (μ / 2) * he / (1 - z ^ 2)

/-- **DLMF 14.10.4** for `P^μ_ν` (DLMF §14.10(ii)): on the cut plane `ℂ \ (-∞, 1]`, for all
complex `ν`, `μ`, `P^μ_ν` has derivative
`((μ - ν - 1) P^μ_{ν+1}(z) + (ν + 1) z P^μ_ν(z)) / (1 - z²)` at `z`. -/
theorem hasDerivAt_associatedLegendreP (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    HasDerivAt (associatedLegendreP ν μ)
      (((μ - ν - 1) * associatedLegendreP (ν + 1) μ z +
        (ν + 1) * z * associatedLegendreP ν μ z) / (1 - z ^ 2)) z := by
  refine (hasDerivAt_associatedLegendreP_degree_sub_one ν μ hz).congr_deriv ?_
  have hr := associatedLegendreP_recurrence_14_10_3 (ν - 1) μ z
  rw [show ν - 1 + 2 = ν + 1 by ring, show ν - 1 + 1 = ν by ring] at hr
  congr 1
  linear_combination hr

end Complex
