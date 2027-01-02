/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.ContinuedFractions.Pincherle
public import TauCeti.Analysis.SpecialFunctions.Erf.Iterated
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

* `w(z) = (i/√π) · 1/(z - (1/2)/(z - 1/(z - (3/2)/(z - 2/(z - ⋯)))))` (DLMF 7.9.3);

and for `Re z > 0` and every `n : ℕ`, the ratio of consecutive repeated integrals of `erfc` has
the continued fraction (DLMF 7.18.13, at index `n + 1`)

* `iⁿ⁺¹ erfc(z) / iⁿ erfc(z) = (1/2)/(z + ((n + 2)/2)/(z + ((n + 3)/2)/(z + ⋯)))`.

The source of all five is Legendre's continued fraction for `w^{-a} e^w Γ(a, w)` at `a = 1/2`
(`Complex.tendsto_convs_upperIncompleteGamma`), since `Γ(1/2, z²) = √π erfc z`. With `w = εz²`,
`ε = ±1`, the powers of `z` can be moved from the partial numerators to the partial denominators:
this multiplies the `n`-th denominator by `zⁿ` and the `n`-th numerator by `εz^{n+1}`. The sign
`ε = 1` gives Laplace's fraction, and `ε = -1`, with `erfc` at `-iz`, gives DLMF 7.9.3. Moving
the factors `z` to the odd levels gives DLMF 7.9.1. DLMF 7.9.2 is the even contraction of
DLMF 7.9.1 (`GenContFract.evenContraction`), with the factor `2` moved into the partial quotients.
For DLMF 7.18.13, the sequence `F(0) = e^{-z²}/√π`, `F(k) = (-1)ᵏ (k - 1)! i^{k - 1} erfc(z)`
(`k ≥ 1`) solves Laplace's recurrence with initial-value ratio `-F(1)/F(0) = √π e^{z²} erfc z`
equal to the limit of Laplace's continued fraction, so it is a minimal solution by
`TauCeti.IsRecurrenceSolution.isMinimalSolution_of_tendsto_convs`. On the right half-plane
`Re z > 0`, `iⁿ erfc(z) ≠ 0`, so the reduction-of-order criterion (`TauCeti.isMinimalSolution_iff`)
transfers minimality from Laplace's sequence to the explicit solution
`f(0) = (n + 1) iⁿ erfc(z)`, `f(k) = (-1)ᵏ (n + 1)ₖ i^{n + k} erfc(z)` (`k ≥ 1`) of DLMF 7.18.13
by re-indexing the reduction-of-order sums, and Pincherle's theorem gives convergence.

Each of the five continued-fraction convergence theorems also says that the denominators of the
convergents are eventually nonzero, so that the convergents are not made to converge by the
convention `x / 0 = 0`.

## Main results

* `TauCeti.tendsto_convs_erfc_laplace`: Laplace's fraction.
* `TauCeti.tendsto_convs_erfc`: DLMF 7.9.1.
* `TauCeti.tendsto_convs_erfc_evenContraction`: DLMF 7.9.2.
* `TauCeti.tendsto_convs_faddeeva`: DLMF 7.9.3.
* `TauCeti.isMinimalSolution_erfc_laplace`: the minimal solution of Laplace's recurrence in terms
  of `iⁿ erfc`.
* `TauCeti.isMinimalSolution_iteratedErfc`: the explicit minimal solution of DLMF 7.18.13.
* `TauCeti.tendsto_convs_iteratedErfc_div`: DLMF 7.18.13.

## References

* NIST Digital Library of Mathematical Functions, [§7.9](https://dlmf.nist.gov/7.9) and
  [§7.18(v)](https://dlmf.nist.gov/7.18.v), equation 7.18.13.
* A. Cuyt, V. Brevik Petersen, B. Verdonk, H. Waadeland, W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, equations (13.2.20), (13.2.23) and (13.3.5).

The derivation of DLMF 7.9.1 and 7.9.2 from Legendre's fraction follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean`.
-/

public section

open Complex Filter
open scoped Nat Real Topology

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
        ε * z * z ^ n *
          (contFrac (upperIncompleteGammaContFracPartNum (1 / 2) (ε * z ^ 2)) fun _ ↦ 1).nums n ∧
      (contFrac (fun n ↦ if n = 1 then 1 else ε * ((n - 1) / 2)) fun _ ↦ z).dens n =
        z ^ n *
          (contFrac (upperIncompleteGammaContFracPartNum (1 / 2) (ε * z ^ 2)) fun _ ↦ 1).dens
            n := by
  have hε₀ : ε ≠ 0 := fun h ↦ by simp [h] at hε
  refine GenContFract.nums_and_dens_eq_mul_of_scale (ε * z) (z ^ ·) (pow_zero _) (by simp)
    ?_ (fun k ↦ ?_) n
  · simp [upperIncompleteGammaContFracPartNum_one]
    field_simp
  · simp only [contFrac_paddedPair, add_assoc,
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
  obtain ⟨hd, hc⟩ := tendsto_convs_upperIncompleteGamma (1 / 2) hz
  have hscale (n : ℕ) := GenContFract.convs_eq_mul_and_dens_ne_zero_iff_of_scale
    (nums_and_dens_eq_legendre hε hz₀ n) (pow_ne_zero n hz₀)
  refine ⟨hd.mono fun n hn ↦ ?_, (hc.const_mul (ε * z)).congr fun n ↦ ?_⟩
  · exact (hscale n).2.mpr hn
  · exact (hscale n).1.symm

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
        1 * z ^ (n % 2) *
          (contFrac (fun n ↦ if n = 1 then 1 else ((n : ℂ) - 1) / 2) fun _ ↦ z).nums n ∧
      (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
        fun n ↦ if Even n then 1 else z ^ 2).dens n =
        z ^ (n % 2) *
          (contFrac (fun n ↦ if n = 1 then 1 else ((n : ℂ) - 1) / 2) fun _ ↦ z).dens n := by
  refine GenContFract.nums_and_dens_eq_mul_of_scale 1 (fun k ↦ z ^ (k % 2)) (by simp) (by simp)
    (by simp [pow_two]) (fun k ↦ ?_) n
  rcases Nat.even_or_odd k with hk | hk
  · simp [Nat.even_iff.1 hk, Nat.odd_iff.1 hk.add_one,
      hk.add_one.add_one, pow_two]
  · simp [Nat.odd_iff.1 hk, Nat.even_iff.1 hk.add_one,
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
  have hscale (n : ℕ) := GenContFract.convs_eq_mul_and_dens_ne_zero_iff_of_scale
    (nums_and_dens_eq_laplace z n) (pow_ne_zero (n % 2) hz₀)
  refine ⟨hd.mono fun n hn ↦ ?_, hc.congr fun n ↦ ?_⟩
  · exact (hscale n).2.mpr hn
  · simpa only [one_mul] using (hscale n).1.symm

/-- The continuants of DLMF 7.9.2 are `2ⁿ` times those of the even contraction of DLMF 7.9.1. -/
private theorem nums_and_dens_eq_evenContraction (z : ℂ) (n : ℕ) :
    (contFrac (fun n ↦ if n = 1 then 2 * z else -((2 * (n : ℂ) - 3) * (2 * n - 2)))
        fun n ↦ 2 * z ^ 2 + 4 * n - 3).nums n =
        1 * 2 ^ n * (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
          fun n ↦ if Even n then 1 else z ^ 2).evenContraction.nums n ∧
      (contFrac (fun n ↦ if n = 1 then 2 * z else -((2 * (n : ℂ) - 3) * (2 * n - 2)))
        fun n ↦ 2 * z ^ 2 + 4 * n - 3).dens n =
        2 ^ n * (contFrac (fun n ↦ if n = 1 then z else ((n : ℂ) - 1) / 2)
          fun n ↦ if Even n then 1 else z ^ 2).evenContraction.dens n := by
  refine GenContFract.nums_and_dens_eq_mul_of_scale 1 (fun k ↦ 2 ^ k) (by simp) (by simp)
    ?_ (fun n ↦ ?_) n
  · norm_num [GenContFract.paddedPair_of_get?_eq_some (GenContFract.evenContraction_s_get?_zero _)]
    ring
  · have he₂ : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
    have he₃ : ¬Even (2 * n + 2 + 1) := Nat.not_even_iff_odd.2 ⟨n + 1, by ring⟩
    have he₄ : Even (2 * n + 3 + 1) := ⟨n + 2, by ring⟩
    simp only [GenContFract.paddedPair_of_get?_eq_some
      (GenContFract.evenContraction_s_get?_succ _ n), contFrac_paddedPair,
      he₂, he₃, he₄, ite_true, ite_false,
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
  have hscale (n : ℕ) := GenContFract.convs_eq_mul_and_dens_ne_zero_iff_of_scale
    (nums_and_dens_eq_evenContraction z n) (pow_ne_zero n two_ne_zero)
  refine ⟨(h2.eventually hd).mono fun n hn ↦ ?_, (hc.comp h2).congr fun n ↦ ?_⟩
  · rw [(hscale n).2, GenContFract.dens_evenContraction (hb n)]
    exact hn
  · -- Matching composition requires unfolding Stream' to a function type.
    erw [Function.comp_apply]
    rw [(hscale n).1, one_mul, GenContFract.convs_evenContraction (hb n)]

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

/-! ### Repeated integrals of the complementary error function -/

/-- The sequence `F(0) = e^{-z²}/√π`, `F(k) = (-1)ᵏ (k - 1)! i^{k - 1} erfc(z)` (`k ≥ 1`) solves
the three-term recurrence of Laplace's continued fraction for every `z : ℂ`. -/
private theorem isRecurrenceSolution_erfc_laplace (z : ℂ) :
    IsRecurrenceSolution (fun k ↦ if k = 1 then 1 else ((k : ℂ) - 1) / 2) (fun _ ↦ z)
      fun k ↦ if k = 0 then (√π : ℂ)⁻¹ * cexp (-z ^ 2) else
        (-1) ^ k * ((k - 1)! : ℂ) * iteratedErfc (k - 1) z := by
  refine isRecurrenceSolution_iff.2 ?_
  rintro (_ | _ | k) hk
  · omega
  · simp [iteratedErfc_one, div_eq_inv_mul]
    ring
  · have hrec := iteratedErfc_add_two k z
    have hne : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
    have hmul : ((k : ℂ) + 2) * iteratedErfc (k + 2) z =
        -z * iteratedErfc (k + 1) z + 1 / 2 * iteratedErfc k z := by
      rw [hrec]
      field_simp [hne]
    simp only [Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte,
      Nat.add_sub_cancel, show k + 2 ≠ 1 by omega]
    rw [show k + 1 + 1 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    linear_combination (-1 : ℂ) ^ (k + 3) * ((k + 1 : ℂ) * (k ! : ℂ)) * hmul

/-- **Minimal solution for Laplace's continued fraction**: for `Re z > 0`, the sequence
`F(0) = e^{-z²}/√π`, `F(k) = (-1)ᵏ (k - 1)! i^{k - 1} erfc(z)` (`k ≥ 1`) is a minimal solution of
the three-term recurrence `y(k + 1) = z y(k) + aₖ y(k - 1)` with `a₁ = 1` and `aₖ = (k - 1)/2`
(`k ≥ 2`). -/
theorem isMinimalSolution_erfc_laplace {z : ℂ} (hz : 0 < z.re) :
    IsMinimalSolution (fun k ↦ if k = 1 then 1 else ((k : ℂ) - 1) / 2) (fun _ ↦ z)
      fun k ↦ if k = 0 then (√π : ℂ)⁻¹ * cexp (-z ^ 2) else
        (-1) ^ k * ((k - 1)! : ℂ) * iteratedErfc (k - 1) z := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hf0 : (√π : ℂ)⁻¹ * cexp (-z ^ 2) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hπ) (Complex.exp_ne_zero _)
  obtain ⟨hd, hc⟩ := tendsto_convs_erfc_laplace hz
  have hval : -((-1 : ℂ) ^ 1 * ((1 - 1)! : ℂ) * iteratedErfc (1 - 1) z) /
      ((√π : ℂ)⁻¹ * cexp (-z ^ 2)) = √π * cexp (z ^ 2) * Complex.erfc z := by
    simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, neg_mul, one_mul,
      neg_neg, iteratedErfc_zero, Complex.exp_neg]
    field_simp [hπ, Complex.exp_ne_zero (z ^ 2)]
  refine (isRecurrenceSolution_erfc_laplace z).isMinimalSolution_of_tendsto_convs
    (by simpa using hf0) hd ?_
  simpa only [one_ne_zero, ↓reduceIte, hval] using hc

/-- The explicit sequence `f(0) = (n + 1) iⁿ erfc(z)`,
`f(k) = (-1)ᵏ (n + 1)ₖ i^{n + k} erfc(z)` (`k ≥ 1`) solves the three-term recurrence of
DLMF 7.18.13 for every `n : ℕ` and `z : ℂ`. -/
private theorem isRecurrenceSolution_iteratedErfc (n : ℕ) (z : ℂ) :
    IsRecurrenceSolution (fun k ↦ if k = 1 then (1 / 2 : ℂ) else ((n : ℂ) + k) / 2) (fun _ ↦ z)
      fun k ↦ if k = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
        (-1) ^ k * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) * iteratedErfc (n + k) z := by
  have hrec (m : ℕ) : ((m : ℂ) + 2) * iteratedErfc (m + 2) z =
      -z * iteratedErfc (m + 1) z + 1 / 2 * iteratedErfc m z := by
    have hne : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
    rw [iteratedErfc_add_two m z]
    field_simp [hne]
  refine isRecurrenceSolution_iff.2 ?_
  rintro (_ | _ | k) hk
  · omega
  · simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, pow_two, neg_one_mul, neg_neg, one_mul,
      ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X, pow_one, Nat.sub_self,
      one_ne_zero, Nat.cast_one]
    linear_combination ((n : ℂ) + 1) * hrec n
  · simp only [Nat.add_eq_zero_iff, Nat.reduceEqDiff, and_false, ↓reduceIte,
      show k + 2 ≠ 1 by omega, Nat.add_sub_cancel]
    rw [show k + 1 + 1 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, show n + (k + 3) = n + k + 1 + 2 by omega,
      show n + (k + 2) = n + k + 1 + 1 by omega, show n + (k + 1) = n + k + 1 by omega]
    have hkrec := hrec (n + k + 1)
    push_cast at hkrec ⊢
    linear_combination (-1 : ℂ) ^ (k + 3) * (ascPochhammer ℂ (k + 1)).eval ((n : ℂ) + 1) *
      ((n : ℂ) + k + 2) * hkrec

/-- Relating the partial-numerator products of Laplace's fraction to those of DLMF 7.18.13. -/
private theorem prod_erfc_laplace_partNum_add (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∏ j ∈ Finset.Icc 1 (n + 1 + k), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) =
      (∏ j ∈ Finset.Icc 1 (n + 1), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) *
        (((n : ℂ) + 1) *
          ∏ j ∈ Finset.Icc 1 k, (if j = 1 then (1 / 2 : ℂ) else ((n : ℂ) + j) / 2)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 (n + 1)), Finset.Icc_self,
      Finset.prod_singleton]
    simp only [show n + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    push_cast
    ring
  | succ k hk ih =>
    rw [← Nat.add_assoc, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1 + k + 1), ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [show n + 1 + k + 1 ≠ 1 by omega, show k + 1 ≠ 1 by omega, ↓reduceIte]
    push_cast
    ring

/-- Each reduction-of-order summand of Laplace's sequence at index `n + 1 + k` is a fixed nonzero
multiple of the corresponding summand of `f` for DLMF 7.18.13. -/
private theorem erfc_laplace_reduction_term_eq (n : ℕ) (z : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ (n + 1 + k) *
        (∏ j ∈ Finset.Icc 1 (n + 1 + k), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) /
        ((if n + 1 + k = 0 then (√π : ℂ)⁻¹ * cexp (-z ^ 2) else
            (-1) ^ (n + 1 + k) * ((n + 1 + k - 1)! : ℂ) * iteratedErfc (n + 1 + k - 1) z) *
          (if n + 1 + k + 1 = 0 then (√π : ℂ)⁻¹ * cexp (-z ^ 2) else
            (-1) ^ (n + 1 + k + 1) * ((n + 1 + k + 1 - 1)! : ℂ) *
              iteratedErfc (n + 1 + k + 1 - 1) z)) =
      ((-1 : ℂ) ^ (n + 1) * ((n : ℂ) + 1) *
          (∏ j ∈ Finset.Icc 1 (n + 1), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) /
          ((n ! : ℂ) ^ 2)) *
        ((-1) ^ k * (∏ j ∈ Finset.Icc 1 k, (if j = 1 then (1 / 2 : ℂ) else ((n : ℂ) + j) / 2)) /
          ((if k = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
              (-1) ^ k * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) * iteratedErfc (n + k) z) *
            (if k + 1 = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
              (-1) ^ (k + 1) * (ascPochhammer ℂ (k + 1)).eval ((n : ℂ) + 1) *
                iteratedErfc (n + (k + 1)) z))) := by
  have hsq : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rcases eq_or_ne k 0 with rfl | hk0
  · have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, zero_add, pow_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.prod_empty, mul_one, pow_one, ascPochhammer_one, Polynomial.eval_X,
      Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [pow_succ (-1 : ℂ) (n + 1)]
    calc
      _ = ((-1 : ℂ) ^ (n + 1) * ((n : ℂ) + 1) *
            (∏ j ∈ Finset.Icc 1 (n + 1), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) /
            (((-1 : ℂ) ^ (n + 1)) ^ 2 * (n ! : ℂ) ^ 2)) *
          (1 / (((n : ℂ) + 1) * iteratedErfc n z *
            (-1 * ((n : ℂ) + 1) * iteratedErfc (n + 1) z))) := by
            field_simp [hn1]
      _ = _ := by rw [hsq, one_mul]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    have hpow1 : (-1 : ℂ) ^ (n + 1 + k) = (-1) ^ (n + 1) * (-1) ^ k := pow_add _ _ _
    have hpow2 : (-1 : ℂ) ^ (n + 1 + k + 1) = (-1) ^ (n + 1) * (-1) ^ (k + 1) := by
      rw [show n + 1 + k + 1 = n + 1 + (k + 1) by omega, pow_add]
    simp only [show n + 1 + k ≠ 0 by omega, show n + 1 + k + 1 ≠ 0 by omega,
      hk0, show k + 1 ≠ 0 by omega, show n + 1 + k - 1 = n + k by omega,
      show n + 1 + k + 1 - 1 = n + (k + 1) by omega, ↓reduceIte,
      prod_erfc_laplace_partNum_add n hk, hpow1, hpow2, ← factorial_mul_ascPochhammer ℂ n k,
      ← factorial_mul_ascPochhammer ℂ n (k + 1)]
    calc
      _ = ((-1 : ℂ) ^ (n + 1) * ((n : ℂ) + 1) *
            (∏ j ∈ Finset.Icc 1 (n + 1), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) /
            (((-1 : ℂ) ^ (n + 1)) ^ 2 * (n ! : ℂ) ^ 2)) *
          ((-1) ^ k * (∏ j ∈ Finset.Icc 1 k, (if j = 1 then (1 / 2 : ℂ) else ((n : ℂ) + j) / 2)) /
            ((-1) ^ k * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) * iteratedErfc (n + k) z *
              ((-1) ^ (k + 1) * (ascPochhammer ℂ (k + 1)).eval ((n : ℂ) + 1) *
                iteratedErfc (n + (k + 1)) z))) := by
            ring
      _ = _ := by rw [hsq, one_mul]

/-- **Explicit minimal solution for DLMF 7.18.13**: for every `n : ℕ` and `Re z > 0`, the sequence
`f(0) = (n + 1) iⁿ erfc(z)`, `f(k) = (-1)ᵏ (n + 1)ₖ i^{n + k} erfc(z)` (`k ≥ 1`) is a minimal
solution of the three-term recurrence `y(k + 1) = z y(k) + aₖ y(k - 1)` with `a₁ = 1/2` and
`aₖ = (n + k)/2` (`k ≥ 2`). -/
theorem isMinimalSolution_iteratedErfc (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IsMinimalSolution (fun k ↦ if k = 1 then (1 / 2 : ℂ) else ((n : ℂ) + k) / 2) (fun _ ↦ z)
      fun k ↦ if k = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
        (-1) ^ k * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) * iteratedErfc (n + k) z := by
  have hFne (m : ℕ) (hm : n + 1 ≤ m) :
      (if m = 0 then (√π : ℂ)⁻¹ * cexp (-z ^ 2) else
        (-1) ^ m * ((m - 1)! : ℂ) * iteratedErfc (m - 1) z) ≠ 0 := by
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero (m - 1)))
      (iteratedErfc_ne_zero_of_re_nonneg (m - 1) hz.le)
  have hfne (k : ℕ) (_ : 0 ≤ k) :
      (if k = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
        (-1) ^ k * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) * iteratedErfc (n + k) z) ≠ 0 := by
    split_ifs
    · exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
        (iteratedErfc_ne_zero_of_re_nonneg n hz.le)
    · have hpoch : (ascPochhammer ℂ k).eval ((n : ℂ) + 1) ≠ 0 := fun h0 => by
        have h := factorial_mul_ascPochhammer ℂ n k
        rw [h0, mul_zero] at h
        exact (by exact_mod_cast Nat.factorial_ne_zero (n + k) : ((n + k)! : ℂ) ≠ 0) h.symm
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hpoch)
        (iteratedErfc_ne_zero_of_re_nonneg (n + k) hz.le)
  have hdivF := ((isMinimalSolution_iff (isRecurrenceSolution_erfc_laplace z) hFne).1
    (isMinimalSolution_erfc_laplace hz)).comp (tendsto_add_atTop_nat (n + 1))
  set C : ℂ := (-1 : ℂ) ^ (n + 1) * ((n : ℂ) + 1) *
    (∏ j ∈ Finset.Icc 1 (n + 1), (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) / ((n ! : ℂ) ^ 2)
  have hC : C ≠ 0 := by
    have hprod : (∏ j ∈ Finset.Icc 1 (n + 1),
        (if j = 1 then (1 : ℂ) else ((j : ℂ) - 1) / 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs with hj1
        · exact one_ne_zero
        · exact div_ne_zero (sub_ne_zero.2 (by exact_mod_cast hj1)) two_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (by exact_mod_cast Nat.succ_ne_zero n)) hprod)
      (pow_ne_zero 2 (by exact_mod_cast Nat.factorial_ne_zero n))
  refine (isMinimalSolution_iff (isRecurrenceSolution_iteratedErfc n z) hfne).2 ?_
  refine (hdivF.const_mul_atTop (inv_pos.2 (norm_pos_iff.2 hC))).congr fun N => ?_
  rw [Function.comp_apply, ← norm_inv, ← norm_mul, Finset.mul_sum]
  congr 1
  rw [show Finset.Ico (n + 1) (N + (n + 1)) = Finset.Ico (0 + (n + 1)) (N + (n + 1)) by simp,
    ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_comm k (n + 1), erfc_laplace_reduction_term_eq n z k, inv_mul_cancel_left₀ hC]

/-- **DLMF 7.18.13**: for every `n : ℕ` and every `z : ℂ` with `Re z > 0`, the continued
fraction `(1/2)/(z + ((n + 2)/2)/(z + ((n + 3)/2)/(z + ⋯)))` has eventually nonzero denominators
and its convergents tend to `iⁿ⁺¹ erfc(z) / iⁿ erfc(z)`. -/
theorem tendsto_convs_iteratedErfc_div (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∀ᶠ k in atTop,
        (contFrac (fun k ↦ if k = 1 then (1 / 2 : ℂ) else ((n : ℂ) + k) / 2) fun _ ↦ z).dens k ≠
          0) ∧
      Tendsto (contFrac (fun k ↦ if k = 1 then (1 / 2 : ℂ) else ((n : ℂ) + k) / 2)
        fun _ ↦ z).convs atTop (𝓝 (iteratedErfc (n + 1) z / iteratedErfc n z)) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf0 : ((n : ℂ) + 1) * iteratedErfc n z ≠ 0 :=
    mul_ne_zero hn1 (iteratedErfc_ne_zero_of_re_nonneg n hz.le)
  have h := tendsto_convs_of_isMinimalSolution (isMinimalSolution_iteratedErfc n hz)
    (by simpa using hf0)
  have hval : -(((if (1 : ℕ) = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
      (-1) ^ 1 * (ascPochhammer ℂ 1).eval ((n : ℂ) + 1) * iteratedErfc (n + 1) z)) /
      (if (0 : ℕ) = 0 then ((n : ℂ) + 1) * iteratedErfc n z else
        (-1) ^ 0 * (ascPochhammer ℂ 0).eval ((n : ℂ) + 1) * iteratedErfc (n + 0) z)) =
      iteratedErfc (n + 1) z / iteratedErfc n z := by
    simp only [one_ne_zero, ↓reduceIte, pow_one, ascPochhammer_one, Polynomial.eval_X, neg_mul,
      one_mul, neg_div, neg_neg]
    exact mul_div_mul_left _ _ hn1
  rw [hval] at h
  exact h

end TauCeti
