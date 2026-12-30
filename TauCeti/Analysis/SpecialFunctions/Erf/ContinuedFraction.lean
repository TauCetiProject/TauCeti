/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.Algebra.ContinuedFractions.EvenContraction
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction

/-!
# Continued fractions for the error functions

For `Re z > 0` the complementary error function has the continued fractions

* `√π e^{z²} erfc z = 1/(z + (1/2)/(z + 1/(z + (3/2)/(z + 2/(z + ⋯)))))`, due to Laplace;
* `√π e^{z²} erfc z = z/(z² + (1/2)/(1 + 1/(z² + (3/2)/(1 + 2/(z² + ⋯)))))` (DLMF 7.9.1);
* `√π e^{z²} erfc z = 2z/(2z² + 1 - (1·2)/(2z² + 5 - (3·4)/(2z² + 9 - ⋯)))` (DLMF 7.9.2);

and for `Im z > 0` the Faddeeva function `w(z) = e^{-z²} erfc(-iz)` has the continued fraction

* `w(z) = (i/√π) · 1/(z - (1/2)/(z - 1/(z - (3/2)/(z - 2/(z - ⋯)))))` (DLMF 7.9.3).

The source of all four is Legendre's continued fraction for `w^{-a} e^w Γ(a, w)` at `a = 1/2`
(`Complex.tendsto_convs_upperIncompleteGamma`), since `Γ(1/2, z²) = √π erfc z`. With `w = εz²`,
`ε = ±1`, the powers of `z` can be moved from the partial numerators to the partial denominators:
this multiplies the `n`-th denominator by `zⁿ` and the `n`-th numerator by `εz^{n+1}`. The sign
`ε = 1` gives Laplace's fraction, and `ε = -1`, with `erfc` at `-iz`, gives DLMF 7.9.3. Moving
the factors `z` to the odd levels gives DLMF 7.9.1. DLMF 7.9.2 is the even contraction of
DLMF 7.9.1 (`GenContFract.evenContraction`), with the factor `2` moved into the partial quotients.

Each theorem also says that the denominators of the convergents are eventually nonzero, so that the
convergents are not made to converge by the convention `x / 0 = 0`.

## Main results

* `TauCeti.tendsto_convs_erfc_laplace`: Laplace's fraction.
* `TauCeti.tendsto_convs_erfc`: DLMF 7.9.1.
* `TauCeti.tendsto_convs_erfc_evenContraction`: DLMF 7.9.2.
* `TauCeti.tendsto_convs_faddeeva`: DLMF 7.9.3.

## References

* NIST Digital Library of Mathematical Functions, [§7.9](https://dlmf.nist.gov/7.9).
* A. Cuyt, V. Brevik Petersen, B. Verdonk, H. Waadeland, W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, equations (13.2.20) and (13.2.23).

The derivation of DLMF 7.9.1 and 7.9.2 from Legendre's fraction follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`.
-/

public section

open Complex Filter
open scoped Real Topology

namespace TauCeti

/-- Legendre's partial numerators at `a = 1/2`: `a_{n+2} = ((n + 1)/2) / w`. -/
private theorem upperIncompleteGammaContFracPartNum_half_add_two (w : ℂ) (n : ℕ) :
    upperIncompleteGammaContFracPartNum (1 / 2) w (n + 2) = (n + 1) / 2 * w⁻¹ := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [upperIncompleteGammaContFracPartNum_two_mul_add_two]
    push_cast
    ring
  · rw [show 2 * k + 1 + 2 = 2 * k + 3 by ring,
      upperIncompleteGammaContFracPartNum_two_mul_add_three]
    push_cast
    ring

/-- Moving the powers of `z` from the partial numerators of Legendre's fraction at `a = 1/2`,
`w = εz²` to the partial denominators. -/
private theorem nums_and_dens_eq_legendre {ε z : ℂ} (hε : ε ^ 2 = 1) (hz : z ≠ 0) (n : ℕ) :
    (contFrac (fun n ↦ if n = 1 then 1 else ε * ((n - 1) / 2)) fun _ ↦ z).nums n =
        ε * z ^ (n + 1) *
          (contFrac (upperIncompleteGammaContFracPartNum (1 / 2) (ε * z ^ 2)) fun _ ↦ 1).nums n ∧
      (contFrac (fun n ↦ if n = 1 then 1 else ε * ((n - 1) / 2)) fun _ ↦ z).dens n =
        z ^ n *
          (contFrac (upperIncompleteGammaContFracPartNum (1 / 2) (ε * z ^ 2)) fun _ ↦ 1).dens
            n := by
  have hε₀ : ε ≠ 0 := fun h ↦ by simp [h] at hε
  simp_rw [pow_succ z n, show ∀ x : ℂ, ε * (x * z) = ε * z * x by intro x; ring]
  refine GenContFract.nums_and_dens_eq_mul_of_scale (ε * z) (z ^ ·) (pow_zero _) (by simp)
    ?_ (fun k ↦ ?_) n
  · simp [GenContFract.paddedPair_def, upperIncompleteGammaContFracPartNum_one]
    field_simp
  · simp only [GenContFract.paddedPair_def, contFrac_s_get?, Option.getD_some, add_assoc,
      Nat.reduceAdd, upperIncompleteGammaContFracPartNum_half_add_two,
      show k + 2 ≠ 1 by omega, ite_false]
    push_cast
    constructor
    · have hw : (ε * z ^ 2)⁻¹ * z ^ 2 = ε := by
        field_simp
        exact hε.symm
      linear_combination -((k + 1) / 2 * z ^ k) * hw
    · ring

/-- Laplace's fraction and DLMF 7.9.3, with the value still in terms of `Γ(1/2, ·)`. -/
private theorem tendsto_convs_of_sq_eq_one {ε z : ℂ} (hε : ε ^ 2 = 1) (hz : ε * z ^ 2 ∈ slitPlane) :
    (∀ᶠ n in atTop,
        (contFrac (fun n ↦ if n = 1 then 1 else ε * ((n - 1) / 2)) fun _ ↦ z).dens n ≠ 0) ∧
      Tendsto (contFrac (fun n ↦ if n = 1 then 1 else ε * ((n - 1) / 2)) fun _ ↦ z).convs atTop
        (𝓝 (ε * z * ((ε * z ^ 2) ^ (-(1 / 2) : ℂ) * cexp (ε * z ^ 2) *
          upperIncompleteGamma (1 / 2) (ε * z ^ 2)))) := by
  have hz₀ : z ≠ 0 := fun h ↦ slitPlane_ne_zero hz (by simp [h])
  have ha (m : ℕ) : (1 / 2 : ℂ) ≠ m + 1 := by
    simpa using intCast_add_one_half_ne_intCast (K := ℂ) 0 ((m : ℤ) + 1)
  obtain ⟨hd, hc⟩ := tendsto_convs_upperIncompleteGamma ha hz
  refine ⟨hd.mono fun n hn ↦ ?_, (hc.const_mul (ε * z)).congr fun n ↦ ?_⟩
  · rw [(nums_and_dens_eq_legendre hε hz₀ n).2]
    exact mul_ne_zero (pow_ne_zero n hz₀) hn
  · rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
      (nums_and_dens_eq_legendre hε hz₀ n).1, (nums_and_dens_eq_legendre hε hz₀ n).2,
      show ε * z ^ (n + 1) = z ^ n * (ε * z) by ring, mul_assoc (z ^ n),
      mul_div_mul_left _ _ (pow_ne_zero n hz₀), mul_div_assoc]

/-- `z (z²)^{-1/2} e^{z²} Γ(1/2, z²) = √π e^{z²} erfc z` for `Re z > 0`. -/
private theorem mul_cpow_mul_upperIncompleteGamma_half {z : ℂ} (hz : 0 < z.re) :
    z * ((z ^ 2) ^ (-(1 / 2) : ℂ) * cexp (z ^ 2) * upperIncompleteGamma (1 / 2) (z ^ 2)) =
      √π * cexp (z ^ 2) * Complex.erfc z := by
  have hz₀ : z ≠ 0 := ne_zero_of_re_pos hz
  rw [upperIncompleteGamma_half_sq_eq_erfc hz, cpow_neg, one_div, sq_cpow_two_inv hz]
  field_simp

/-- **Laplace's continued fraction for `erfc`**: for `Re z > 0`,
`√π e^{z²} erfc z = 1/(z + (1/2)/(z + 1/(z + (3/2)/(z + 2/(z + ⋯)))))`, and the denominators of
the convergents are eventually nonzero. -/
theorem tendsto_convs_erfc_laplace {z : ℂ} (hz : 0 < z.re) :
    (∀ᶠ n in atTop, (contFrac (fun n ↦ if n = 1 then 1 else ((n : ℂ) - 1) / 2) fun _ ↦ z).dens n ≠
        0) ∧
      Tendsto (contFrac (fun n ↦ if n = 1 then 1 else ((n : ℂ) - 1) / 2) fun _ ↦ z).convs atTop
        (𝓝 (√π * cexp (z ^ 2) * Complex.erfc z)) := by
  have hz₂ : (1 : ℂ) * z ^ 2 ∈ slitPlane := by
    simpa only [one_mul, pow_two] using mul_mem_slitPlane_of_re_pos hz hz
  have h := tendsto_convs_of_sq_eq_one (one_pow 2) hz₂
  simp only [one_mul] at h
  rwa [mul_cpow_mul_upperIncompleteGamma_half hz] at h

/-- Moving the factors `z` of Laplace's fraction to the odd levels. -/
private theorem nums_and_dens_eq_laplace (z : ℂ) (n : ℕ) :
    (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
        fun n ↦ if Even n then 1 else z ^ 2).nums n =
        z ^ (n % 2) * (contFrac (fun n ↦ if n = 1 then 1 else ((n : ℂ) - 1) / 2) fun _ ↦ z).nums n ∧
      (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
        fun n ↦ if Even n then 1 else z ^ 2).dens n =
        z ^ (n % 2) *
          (contFrac (fun n ↦ if n = 1 then 1 else ((n : ℂ) - 1) / 2) fun _ ↦ z).dens n := by
  conv => lhs; rhs; lhs; rw [← one_mul (z ^ (n % 2))]
  refine GenContFract.nums_and_dens_eq_mul_of_scale 1 (fun k ↦ z ^ (k % 2)) (by simp) (by simp)
    (by simp [GenContFract.paddedPair_def, pow_two]) (fun k ↦ ?_) n
  rcases Nat.even_or_odd k with hk | hk
  · simp [GenContFract.paddedPair_def, Nat.even_iff.1 hk, Nat.odd_iff.1 hk.add_one,
      hk.add_one.add_one, pow_two]
  · simp [GenContFract.paddedPair_def, Nat.odd_iff.1 hk, Nat.even_iff.1 hk.add_one,
      Nat.not_even_iff_odd.2 hk.add_one.add_one, pow_two, mul_comm]

/-- **DLMF 7.9.1**: for `Re z > 0`,
`√π e^{z²} erfc z = z/(z² + (1/2)/(1 + 1/(z² + (3/2)/(1 + 2/(z² + ⋯)))))`, and the denominators of
the convergents are eventually nonzero. -/
theorem tendsto_convs_erfc {z : ℂ} (hz : 0 < z.re) :
    (∀ᶠ n in atTop, (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
        fun n ↦ if Even n then 1 else z ^ 2).dens n ≠ 0) ∧
      Tendsto (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
        fun n ↦ if Even n then 1 else z ^ 2).convs atTop
        (𝓝 (√π * cexp (z ^ 2) * Complex.erfc z)) := by
  have hz₀ : z ≠ 0 := ne_zero_of_re_pos hz
  obtain ⟨hd, hc⟩ := tendsto_convs_erfc_laplace hz
  refine ⟨hd.mono fun n hn ↦ ?_, hc.congr fun n ↦ ?_⟩
  · rw [(nums_and_dens_eq_laplace z n).2]
    exact mul_ne_zero (pow_ne_zero _ hz₀) hn
  · rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
      (nums_and_dens_eq_laplace z n).1, (nums_and_dens_eq_laplace z n).2,
      mul_div_mul_left _ _ (pow_ne_zero _ hz₀)]

/-- The continuants of DLMF 7.9.2 are `2ⁿ` times those of the even contraction of DLMF 7.9.1. -/
private theorem nums_and_dens_eq_evenContraction (z : ℂ) (n : ℕ) :
    (contFrac (fun n ↦ if n = 1 then 2 * z else -((2 * (n : ℂ) - 3) * (2 * n - 2)))
        fun n ↦ 2 * z ^ 2 + 4 * n - 3).nums n =
        2 ^ n * (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
          fun n ↦ if Even n then 1 else z ^ 2).evenContraction.nums n ∧
      (contFrac (fun n ↦ if n = 1 then 2 * z else -((2 * (n : ℂ) - 3) * (2 * n - 2)))
        fun n ↦ 2 * z ^ 2 + 4 * n - 3).dens n =
        2 ^ n * (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
          fun n ↦ if Even n then 1 else z ^ 2).evenContraction.dens n := by
  conv => lhs; rhs; lhs; rw [← one_mul ((2 : ℂ) ^ n)]
  refine GenContFract.nums_and_dens_eq_mul_of_scale 1 (fun k ↦ 2 ^ k) (by simp) (by simp)
    ?_ (fun n ↦ ?_) n
  · norm_num [GenContFract.paddedPair_def]
    ring
  · have he₂ : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
    have he₃ : ¬Even (2 * n + 2 + 1) := Nat.not_even_iff_odd.2 ⟨n + 1, by ring⟩
    have he₄ : Even (2 * n + 3 + 1) := ⟨n + 2, by ring⟩
    simp only [GenContFract.paddedPair_def, GenContFract.evenContraction_s_get?_succ,
      contFrac_s_get?, Option.getD_some, he₂, he₃, he₄, ite_true, ite_false,
      show 2 * n + 1 + 1 ≠ 1 by omega, show 2 * n + 2 + 1 ≠ 1 by omega,
      show 2 * n + 3 + 1 ≠ 1 by omega, show n + 1 + 1 ≠ 1 by omega]
    push_cast
    constructor <;> ring

/-- **DLMF 7.9.2**: for `Re z > 0`,
`√π e^{z²} erfc z = 2z/(2z² + 1 - (1·2)/(2z² + 5 - (3·4)/(2z² + 9 - ⋯)))`, and the denominators of
the convergents are eventually nonzero. -/
theorem tendsto_convs_erfc_evenContraction {z : ℂ} (hz : 0 < z.re) :
    (∀ᶠ n in atTop,
        (contFrac (fun n ↦ if n = 1 then 2 * z else -((2 * (n : ℂ) - 3) * (2 * n - 2)))
          fun n ↦ 2 * z ^ 2 + 4 * n - 3).dens n ≠ 0) ∧
      Tendsto (contFrac (fun n ↦ if n = 1 then 2 * z else -((2 * (n : ℂ) - 3) * (2 * n - 2)))
        fun n ↦ 2 * z ^ 2 + 4 * n - 3).convs atTop (𝓝 (√π * cexp (z ^ 2) * Complex.erfc z)) := by
  obtain ⟨hd, hc⟩ := tendsto_convs_erfc hz
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have hb (n k : ℕ) (b : ℂ) (_ : k + 1 < n) (h : (contFrac
      (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
      fun n ↦ if Even n then 1 else z ^ 2).partDens.get? (2 * k + 1) = some b) : b ≠ 0 := by
    rw [contFrac_partDens_get?, ite_eq_left ⟨k + 1, by ring⟩, Option.some.injEq] at h
    exact h ▸ one_ne_zero
  refine ⟨(h2.eventually hd).mono fun n hn ↦ ?_, (hc.comp h2).congr fun n ↦ ?_⟩
  · rw [(nums_and_dens_eq_evenContraction z n).2, GenContFract.dens_evenContraction (hb n)]
    exact mul_ne_zero (pow_ne_zero n two_ne_zero) hn
  · -- Matching composition requires unfolding Stream' to a function type.
    erw [Function.comp_apply]
    rw [← GenContFract.convs_evenContraction (hb n),
      GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
      (nums_and_dens_eq_evenContraction z n).1, (nums_and_dens_eq_evenContraction z n).2,
      mul_div_mul_left _ _ (pow_ne_zero n two_ne_zero)]

/-- **DLMF 7.9.3**: for `Im z > 0` the Faddeeva function `w(z) = e^{-z²} erfc(-iz)` is
`w(z) = (i/√π) · 1/(z - (1/2)/(z - 1/(z - (3/2)/(z - 2/(z - ⋯)))))`, and the denominators of the
convergents are eventually nonzero. -/
theorem tendsto_convs_faddeeva {z : ℂ} (hz : 0 < z.im) :
    (∀ᶠ n in atTop,
        (contFrac (fun n ↦ if n = 1 then 1 else -(((n : ℂ) - 1) / 2)) fun _ ↦ z).dens n ≠ 0) ∧
      Tendsto (fun n ↦ I / √π *
        (contFrac (fun n ↦ if n = 1 then 1 else -(((n : ℂ) - 1) / 2)) fun _ ↦ z).convs n) atTop
        (𝓝 (faddeeva z)) := by
  have hu : 0 < (-I * z).re := by simpa using hz
  have hsq : -1 * z ^ 2 = (-I * z) ^ 2 := by rw [mul_pow, neg_sq, I_sq]
  have hz₂ : -1 * z ^ 2 ∈ slitPlane := by
    rw [hsq, pow_two]
    exact mul_mem_slitPlane_of_re_pos hu hu
  have h := tendsto_convs_of_sq_eq_one (by norm_num) hz₂
  have hval : -1 * z * ((-1 * z ^ 2) ^ (-(1 / 2) : ℂ) * cexp (-1 * z ^ 2) *
      upperIncompleteGamma (1 / 2) (-1 * z ^ 2)) = -I * √π * faddeeva z := by
    have hv := mul_cpow_mul_upperIncompleteGamma_half hu
    rw [← hsq] at hv
    rw [faddeeva_def, ← neg_one_mul (z ^ 2)]
    linear_combination -I * hv - z * ((-1 * z ^ 2) ^ (-(1 / 2) : ℂ) * cexp (-1 * z ^ 2) *
      upperIncompleteGamma (1 / 2) (-1 * z ^ 2)) * I_sq
  rw [hval] at h
  simp only [neg_one_mul] at h
  refine ⟨h.1, ?_⟩
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  convert h.2.const_mul (I / √π) using 2
  field_simp
  rw [I_sq]
  ring

end TauCeti
