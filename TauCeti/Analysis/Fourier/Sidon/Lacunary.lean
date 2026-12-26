/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Sidon.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Order.BigOperators.Ring.Lacunary
import TauCeti.Analysis.Fourier.Sidon.RieszProduct
import TauCeti.Analysis.SpecificLimits.Lacunary

/-!
# Lacunary sequences are Sidon sets

A sequence of positive integers with successive ratio at least `A > 1` is a Sidon set of
characters of the period-one circle. If `r` residue classes of indices suffice to make the
ratio `A ^ r` at least `max 3 ((2A - 1) / (A - 1))`, then `2r` is a Sidon bound. For the powers of
two this gives the Sidon bound four.

Given a trigonometric polynomial with frequencies in the sequence, pass to a residue class of
indices carrying at least a `1 / r` share of the coefficient mass. A Riesz product on that class,
with phases aligned with the coefficients, is a probability density whose coefficients at the
negatives of the selected frequencies are half the conjugate phases. Its spectral windows contain
no other frequency of the sequence. Integrating the polynomial against it therefore recovers half
of the selected coefficient mass, which is at most the uniform norm of the polynomial.

## Main results

* `TauCeti.sidonBound_range_of_lacunary`: a lacunary sequence has Sidon bound `2r`.
* `TauCeti.sidonBound_range_two_pow`: the powers of two have Sidon bound four.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.5, pp. 43–45.
-/

public section

open MeasureTheory Finset
open scoped ComplexConjugate NNReal

namespace TauCeti

/-- Integrating a trigonometric polynomial against a Riesz product whose phases are aligned
with its coefficients recovers half of the coefficient mass on the frequencies of the product,
provided the product has no spectrum at the negatives of the other frequencies. -/
private theorem sum_norm_le_two_mul_norm_sum_smul_fourier {G F : Finset ℤ} (hGF : G ⊆ F)
    (hG : ∀ k ∈ G, 2 * ∑ i ∈ G with i < k, i < k) (c : ℤ → ℂ)
    (hF : ∀ z ∈ F, z ∉ G → AddCircle.fourierCoeff
      (fun t ↦ (rieszProduct G (fun z ↦ c z / ‖c z‖) t : ℂ)) (-z) = 0) :
    ∑ z ∈ G, ‖c z‖ ≤ 2 * ‖∑ z ∈ F, c z • AddCircle.fourier (T := 1) z‖ := by
  set u : ℤ → ℂ := fun z ↦ c z / ‖c z‖
  set P := ∑ z ∈ F, c z • AddCircle.fourier (T := 1) z
  have hu (z : ℤ) : ‖u z‖ ≤ 1 := by
    simp only [u, norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hRc : Continuous fun t ↦ (rieszProduct G u t : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_rieszProduct G u)
  -- The pairing of `P` with the Riesz product, computed coefficientwise.
  have hpair : ∫ t, P t * (rieszProduct G u t : ℂ) ∂AddCircle.haarAddCircle =
      ((∑ z ∈ G, ‖c z‖ / 2 : ℝ) : ℂ) := by
    have hterm (z : ℤ) : ∫ t, c z * AddCircle.fourier z t * (rieszProduct G u t : ℂ)
        ∂AddCircle.haarAddCircle =
        c z * AddCircle.fourierCoeff (fun t ↦ (rieszProduct G u t : ℂ)) (-z) := by
      simp only [mul_assoc, integral_const_mul, AddCircle.fourierCoeff, neg_neg, smul_eq_mul]
    simp only [P, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [integral_finsetSum F fun z _ ↦ Continuous.integrable_of_hasCompactSupport
      (f := fun t ↦ c z * AddCircle.fourier z t * (rieszProduct G u t : ℂ))
      ((continuous_const.mul (AddCircle.fourier z).continuous).mul hRc)
      (HasCompactSupport.of_compactSpace _)]
    simp only [hterm]
    rw [← sum_subset hGF fun z hz hzG ↦ by rw [hF z hz hzG, mul_zero], Complex.ofReal_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    rw [fourierCoeff_rieszProduct_neg_of_mem hG u hz]
    by_cases hc : c z = 0
    · simp [hc]
    · have hn : (‖c z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
      simp only [u, map_div₀, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [← mul_div_assoc, ← mul_div_assoc, Complex.mul_conj', div_div]
      field_simp
  -- The Riesz product is a probability density, so the pairing is at most `‖P‖`.
  have hbound : ‖∫ t, P t * (rieszProduct G u t : ℂ) ∂AddCircle.haarAddCircle‖ ≤ ‖P‖ := by
    calc
      _ ≤ ∫ t, ‖P‖ * rieszProduct G u t ∂AddCircle.haarAddCircle := by
        refine norm_integral_le_of_norm_le
          ((continuous_const.mul (continuous_rieszProduct G u)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun t ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (rieszProduct_nonneg (fun z _ ↦ hu z) t)]
        exact mul_le_mul_of_nonneg_right (P.norm_coe_le_norm t)
          (rieszProduct_nonneg (fun z _ ↦ hu z) t)
      _ = ‖P‖ := by rw [integral_const_mul, integral_rieszProduct hG u, mul_one]
  rw [hpair, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg fun z _ ↦ by positivity), ← sum_div] at hbound
  linarith

/-- On a set `T` of indices of a lacunary sequence `k` with ratio at least `A ^ r` between any two
selected frequencies, the coefficient mass of a trigonometric polynomial with frequencies in the
range of `k` is controlled on the selected frequencies by twice its uniform norm. -/
private theorem sum_norm_image_le_two_mul_norm {k : ℕ → ℤ} {A : ℝ} (hA : 1 < A)
    (hpos : ∀ j, 0 < k j) (hk : ∀ j, A * k j ≤ k (j + 1)) (hmono : StrictMono k) {r : ℕ}
    (hgap : max 3 ((2 * A - 1) / (A - 1)) ≤ A ^ r) {T : Finset ℕ}
    (hT : ∀ i ∈ T, ∀ j ∈ T, i < j → A ^ r * k i ≤ k j) {F : Finset ℤ} (hF : ↑F ⊆ Set.range k)
    (hTF : T.image k ⊆ F) (c : ℤ → ℂ) :
    ∑ z ∈ T.image k, ‖c z‖ ≤ 2 * ‖∑ z ∈ F, c z • AddCircle.fourier (T := 1) z‖ := by
  have hGpos : ∀ x ∈ T.image k, 0 < x := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    exact hpos j
  have hGlac : ∀ x ∈ T.image k, ∀ y ∈ T.image k, x < y → A ^ r * (x : ℝ) ≤ y := by
    simp only [forall_mem_image]
    exact fun i hi j hj hij ↦ hT i hi j hj (hmono.lt_iff_lt.1 hij)
  refine sum_norm_le_two_mul_norm_sum_smul_fourier hTF
    (fun y ↦ Finset.two_mul_sum_filter_lt_lt_of_three_le_intCast hGpos
      ((le_max_left _ _).trans hgap) hGlac)
    c fun z hz hzG ↦ ?_
  -- The spectral windows of the Riesz product contain no other frequency of `k`.
  by_contra hne
  obtain ⟨j, rfl⟩ := hF hz
  obtain ⟨g, hg, hlo, hhi⟩ :=
    exists_div_lt_abs_and_abs_lt_mul_of_fourierCoeff_rieszProduct_ne_zero hGpos hA
      ((le_max_right _ _).trans hgap) hGlac (neg_ne_zero.2 (hpos j).ne') hne
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hg
  rw [Int.cast_neg, abs_neg, abs_of_pos (Int.cast_pos.2 (hpos j))] at hlo hhi
  have hji : j = i := eq_of_mem_lacunary_window (k := fun j ↦ (k j : ℝ)) hA.le hk hlo hhi
  exact hzG (hji ▸ mem_image_of_mem k hi)

/-- **Lacunary sequences are Sidon sets.** If a sequence of positive integers has successive
ratio at least `A > 1`, and `A ^ r ≥ max 3 ((2A - 1) / (A - 1))` for some natural number `r`
(necessarily positive), then its range has Sidon bound `2r`. -/
theorem sidonBound_range_of_lacunary {k : ℕ → ℤ} {A : ℝ} (hA : 1 < A) (hpos : ∀ j, 0 < k j)
    (hk : ∀ j, A * k j ≤ k (j + 1)) {r : ℕ}
    (hgap : max 3 ((2 * A - 1) / (A - 1)) ≤ A ^ r) :
    SidonBound (Set.range k) (2 * r) := by
  classical
  -- For `r = 0` the gap condition would read `3 ≤ 1`.
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr ↦ by
    have h := (le_max_left _ _).trans hgap
    rw [hr, pow_zero] at h
    norm_num at h
  have hmono : StrictMono k := strictMono_nat_of_lt_succ fun j ↦ by
    have h : (k j : ℝ) < k (j + 1) :=
      (lt_mul_of_one_lt_left (Int.cast_pos.2 (hpos j)) hA).trans_le (hk j)
    exact_mod_cast h
  refine (familySidonBound_iff_forall_finset_subset _ _ _).2 fun F hF c ↦ ?_
  -- Select a residue class of indices carrying a `1 / r` share of the coefficient mass.
  set J := F.preimage k hmono.injective.injOn
  obtain ⟨T, hTJ, hweight, hTlac⟩ := exists_lacunary_subset (k := fun j ↦ (k j : ℝ)) hA.le J
    (fun j _ ↦ (Int.cast_pos.2 (hpos j)).le) hk hr fun j ↦ ‖c (k j)‖
  have hGF : T.image k ⊆ F := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
    exact mem_preimage.1 (hTJ hj)
  have hFJ : ∑ z ∈ F, ‖c z‖ = ∑ j ∈ J, ‖c (k j)‖ :=
    (sum_preimage k F _ (fun z ↦ ‖c z‖) fun z hz hzr ↦ absurd (hF hz) hzr).symm
  have hGT : ∑ z ∈ T.image k, ‖c z‖ = ∑ j ∈ T, ‖c (k j)‖ :=
    sum_image fun i _ j _ h ↦ hmono.injective h
  calc
    ∑ z ∈ F, ‖c z‖ ≤ r * ∑ j ∈ T, ‖c (k j)‖ := hFJ ▸ hweight
    _ = r * ∑ z ∈ T.image k, ‖c z‖ := by rw [hGT]
    _ ≤ r * (2 * ‖∑ z ∈ F, c z • AddCircle.fourier (T := 1) z‖) :=
      mul_le_mul_of_nonneg_left
        (sum_norm_image_le_two_mul_norm hA hpos hk hmono hgap hTlac hF hGF c) r.cast_nonneg
    _ = ((2 * r : ℝ≥0) : ℝ) * ‖∑ z ∈ F, c z • AddCircle.fourier (T := 1) z‖ := by
      push_cast
      ring

/-- **The powers of two form a Sidon set** with Sidon bound four. -/
theorem sidonBound_range_two_pow : SidonBound (Set.range fun j : ℕ ↦ (2 : ℤ) ^ j) 4 := by
  have h := sidonBound_range_of_lacunary (k := fun j : ℕ ↦ (2 : ℤ) ^ j) one_lt_two
    (fun j ↦ by positivity) (fun j ↦ by push_cast; rw [pow_succ']) (r := 2) (by norm_num)
  convert h using 1
  norm_num

end TauCeti
