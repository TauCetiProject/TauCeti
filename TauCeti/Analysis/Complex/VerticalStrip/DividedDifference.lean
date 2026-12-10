/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Seminorm
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.VerticalStrip.Division

/-!
# Divided differences of affine reflections on vertical strips

Let `ℓ` and `a` be real vectors indexed by `ι` with `∑ i, ℓ i * a i = 2`, and let `c : ℂ`. Then

  `s z = z - (∑ i, ℓ i * z i - c) • a`

is the affine reflection of `ι → ℂ` along `a` in the hyperplane `∑ i, ℓ i * z i = c`: it fixes
that hyperplane pointwise and is an involution. Its linear part is real, so it maps each vertical
strip `‖Re z‖ ≤ M` into another one. The affine reflections of the affine Weyl group acting on the
complexified dual of a Cartan subalgebra are of this form, with `ℓ` a coroot and `a` the
corresponding root.

For an entire function `μ`, the difference `μ - μ ∘ s` vanishes on the hyperplane, so the
*divided difference* `(μ - μ ∘ s) / (∑ i, ℓ i * z i - c)` extends to an entire function `ν`. It
is unique (`TauCeti.eq_of_forall_apply_sub_mul_eq`) and controlled by `μ` on wider strips, with
the same exponent:

  `p_{M,r}(ν) ≤ (1 + 2 / ‖ℓ‖) ^ |r| (p_{M + 2 / ‖ℓ‖, r}(μ) + K ^ |r| p_{M',r}(μ))`

where `p_{M,r}` is `TauCeti.eVerticalStripSeminorm`, `K = 1 + ‖a‖ (∑ i, |ℓ i| + ‖c‖)`, and `M'` is
any width such that the real reflection `x ↦ x - (∑ i, ℓ i * x i - Re c) • a` maps the ball of
radius `M + 2 / ‖ℓ‖` into the ball of radius `M'`. One can always take
`M' = M₁ + ‖a‖ ((∑ i, |ℓ i|) M₁ + |Re c|)` with `M₁ = M + 2 / ‖ℓ‖`
(`TauCeti.norm_sub_sum_mul_sub_smul_le`). When the linear part is an isometry for the sup norm,
`M' = M₁ + ‖a‖ |Re c|` already works; for `z ↦ 2 c - z` in one variable (`ℓ = 1`, `a = 2`) this is
`M₁ + 2 |Re c|`. The divided difference therefore costs a bounded widening of the strip and a
constant, but no polynomial weight. This is the rank-one case of the strip estimates for
difference operators on spectral symbols.

## Main results

* `TauCeti.norm_sub_sum_mul_sub_smul_le`: a bound on how far the map `x ↦ x - (ℓ x - t) • a` moves
  a ball centred at the origin.
* `TauCeti.eVerticalStripSeminorm_comp_sub_smul_le`: pulling back along an affine reflection with
  real linear part costs the factor `K ^ |r|` and the change of width `M ↦ M'`.
* `TauCeti.eq_of_forall_apply_sub_mul_eq`: a continuous function is determined by its product
  with a nonconstant affine form, so the divided difference is unique.
* `Differentiable.exists_sub_comp_eq_mul_eVerticalStripSeminorm_le`: the divided difference of an
  entire function along an affine reflection with real linear part is entire and satisfies the
  strip estimates above.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.4, Lemmas 2.20 and
  2.21.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The map `x ↦ x - (∑ i, ℓ i * x i - t) • a` sends a point of norm `R` to a point of norm at most
`R + ‖a‖ ((∑ i, ‖ℓ i‖) R + ‖t‖)`, for the sup norm. -/
theorem norm_sub_sum_mul_sub_smul_le {𝕜 : Type*} [NormedField 𝕜] (ℓ a x : ι → 𝕜) (t : 𝕜) :
    ‖x - (∑ i, ℓ i * x i - t) • a‖ ≤ ‖x‖ + ‖a‖ * ((∑ i, ‖ℓ i‖) * ‖x‖ + ‖t‖) := by
  have hsum : ‖∑ i, ℓ i * x i‖ ≤ (∑ i, ‖ℓ i‖) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)
  calc ‖x - (∑ i, ℓ i * x i - t) • a‖ ≤ ‖x‖ + ‖∑ i, ℓ i * x i - t‖ * ‖a‖ :=
        (norm_sub_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ ‖x‖ + ((∑ i, ‖ℓ i‖) * ‖x‖ + ‖t‖) * ‖a‖ := by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr)
    _ = _ := by ring

/-- The real part of an affine reflection with real linear part is the real reflection of the real
part, with the constant replaced by its real part. -/
private theorem re_sub_sum_mul_sub_smul (ℓ a : ι → ℝ) (c : ℂ) (z : ι → ℂ) :
    (fun i ↦ ((z - (∑ j, (ℓ j : ℂ) * z j - c) • fun j ↦ (a j : ℂ)) i).re) =
      (fun i ↦ (z i).re) - (∑ j, ℓ j * (z j).re - c.re) • a := by
  ext i
  simp [Complex.re_sum]

/-- An affine reflection with real linear part is an involution. -/
private theorem sub_sum_mul_sub_smul_involutive {ℓ a : ι → ℝ} (ha : ∑ i, ℓ i * a i = 2) (c : ℂ)
    (z : ι → ℂ) :
    let s : (ι → ℂ) → ι → ℂ := fun z ↦ z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ)
    s (s z) = z := by
  intro s
  have ha' : ∑ i, (ℓ i : ℂ) * a i = 2 := by exact_mod_cast ha
  -- The affine form changes sign under the reflection.
  have hform : ∑ i, (ℓ i : ℂ) * s z i - c = -(∑ i, (ℓ i : ℂ) * z i - c) := by
    simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm _ (∑ i, (ℓ i : ℂ) * z i - c), ← Finset.mul_sum, ha']
    ring
  simp only [s] at hform ⊢
  rw [hform, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- **Pullback along an affine reflection.** Let `ℓ` and `a` be real with `∑ i, ℓ i * a i = 2`, so
that `s z = z - (∑ i, ℓ i * z i - c) • a` is an affine reflection. If the real reflection
`x ↦ x - (∑ i, ℓ i * x i - Re c) • a` maps the ball of radius `M` into the ball of radius `M'`, then

  `p_{M,r}(μ ∘ s) ≤ (1 + ‖a‖ (∑ i, |ℓ i| + ‖c‖)) ^ |r| p_{M',r}(μ)`. -/
theorem eVerticalStripSeminorm_comp_sub_smul_le {ℓ a : ι → ℝ} (ha : ∑ i, ℓ i * a i = 2) (c : ℂ)
    {M M' : ℝ} (hM : ∀ x : ι → ℝ, ‖x‖ ≤ M → ‖x - (∑ i, ℓ i * x i - c.re) • a‖ ≤ M') (r : ℝ)
    (μ : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M r (fun z ↦ μ (z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ))) ≤
      ENNReal.ofReal ((1 + ‖a‖ * (∑ i, |ℓ i| + ‖c‖)) ^ |r|) * eVerticalStripSeminorm M' r μ := by
  set K := 1 + ‖a‖ * (∑ i, |ℓ i| + ‖c‖)
  have hna : ‖fun i ↦ (a i : ℂ)‖ = ‖a‖ := by
    simp only [Pi.norm_def, Complex.nnNorm_real]
  -- The reflection moves `1 + ‖z‖` by at most the factor `K`.
  have hK (z : ι → ℂ) :
      1 + ‖z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ)‖ ≤ K * (1 + ‖z‖) := by
    have h := norm_sub_sum_mul_sub_smul_le (fun i ↦ (ℓ i : ℂ)) (fun i ↦ (a i : ℂ)) z c
    simp only [Complex.norm_real, Real.norm_eq_abs, hna] at h
    have hN : 0 ≤ ∑ i, |ℓ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    nlinarith [mul_nonneg (norm_nonneg a) hN,
      mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg c)) (norm_nonneg z)]
  refine eVerticalStripSeminorm_comp_le (K := K) (fun z hz ↦ ?_) (fun z _ ↦ ?_) (fun z _ ↦ hK z)
    r μ
  · rw [re_sub_sum_mul_sub_smul]
    exact hM _ hz
  · simpa only [sub_sum_mul_sub_smul_involutive ha c z] using
      hK (z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ))

/-- **Uniqueness of division by an affine form.** For a nonzero continuous linear functional `L`
on a complex normed space, two continuous functions whose products with the affine form `L z - c`
agree are equal. -/
theorem eq_of_forall_apply_sub_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : StrongDual ℂ E} (hL : L ≠ 0) {c : ℂ} {ν₁ ν₂ : E → ℂ} (h₁ : Continuous ν₁)
    (h₂ : Continuous ν₂) (h : ∀ z, (L z - c) * ν₁ z = (L z - c) * ν₂ z) : ν₁ = ν₂ := by
  obtain ⟨e, he⟩ : ∃ e, L e ≠ 0 := by
    by_contra! h0
    exact hL (ContinuousLinearMap.ext h0)
  funext z
  -- On the complex line `t ↦ z + t e` the affine form is `L z - c + t L e`, nonzero off one point.
  have hline : Continuous fun t : ℂ ↦ z + t • e := by fun_prop
  have heq := Continuous.ext_on (dense_compl_singleton (-(L z - c) / L e)) (h₁.comp hline)
    (h₂.comp hline) fun t ht ↦ by
      have hform : L (z + t • e) - c = L z - c + t * L e := by
        rw [map_add, map_smul, smul_eq_mul]
        ring
      have hne : L (z + t • e) - c ≠ 0 := by
        intro h0
        apply ht
        rw [Set.mem_singleton_iff, eq_div_iff he]
        linear_combination h0 - hform
      exact mul_left_cancel₀ hne (h _)
  simpa using congrFun heq 0

end TauCeti

namespace Differentiable

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Divided differences of affine reflections with strip estimates.** Let `ℓ` and `a` be real
with `∑ i, ℓ i * a i = 2`, so that `s z = z - (∑ i, ℓ i * z i - c) • a` is the affine reflection
along `a` in the hyperplane `∑ i, ℓ i * z i = c`. For an entire function `μ` there is an entire
`ν` with `μ z - μ (s z) = (∑ i, ℓ i * z i - c) ν z`, and

  `p_{M,r}(ν) ≤ (1 + 2 / ‖ℓ‖) ^ |r| (p_{M + 2 / ‖ℓ‖, r}(μ) + K ^ |r| p_{M',r}(μ))`

with `K = 1 + ‖a‖ (∑ i, |ℓ i| + ‖c‖)`, for every width `M`, every real exponent `r`, and every
`M'` such that the real reflection `x ↦ x - (∑ i, ℓ i * x i - Re c) • a` maps the ball of radius
`M + 2 / ‖ℓ‖` into the ball of radius `M'`. By `TauCeti.eq_of_forall_apply_sub_mul_eq`, `ν` is
the only continuous function with this property. -/
theorem exists_sub_comp_eq_mul_eVerticalStripSeminorm_le {μ : (ι → ℂ) → ℂ}
    (hμ : Differentiable ℂ μ) {ℓ a : ι → ℝ} (ha : ∑ i, ℓ i * a i = 2) (c : ℂ) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧
      (∀ z, μ z - μ (z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ)) =
        (∑ i, (ℓ i : ℂ) * z i - c) * ν z) ∧
      ∀ M M' r : ℝ,
        (∀ x : ι → ℝ, ‖x‖ ≤ M + 2 / ‖ℓ‖ → ‖x - (∑ i, ℓ i * x i - c.re) • a‖ ≤ M') →
        eVerticalStripSeminorm M r ν ≤ ENNReal.ofReal ((1 + 2 / ‖ℓ‖) ^ |r|) *
          (eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r μ +
            ENNReal.ofReal ((1 + ‖a‖ * (∑ i, |ℓ i| + ‖c‖)) ^ |r|) *
              eVerticalStripSeminorm M' r μ) := by
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    simp at ha
  set s : (ι → ℂ) → ι → ℂ := fun z ↦ z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ)
  have hs : Differentiable ℂ s := by fun_prop
  -- The reflection fixes the hyperplane pointwise, so `μ - μ ∘ s` vanishes there.
  obtain ⟨ν, hν, hμν, hest⟩ :=
    (hμ.sub (hμ.comp hs)).exists_eq_sum_mul_sub_mul_eVerticalStripSeminorm_le hℓ (c := c)
      fun z hz ↦ by simp [s, hz]
  refine ⟨ν, hν, fun z ↦ hμν z, fun M M' r hM ↦ (hest M r).trans ?_⟩
  gcongr
  calc eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r (μ - μ ∘ s)
      ≤ eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r μ +
          eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r (-(μ ∘ s)) := by
        rw [sub_eq_add_neg]
        exact eVerticalStripSeminorm_add_le _ _ _ _
    _ ≤ _ := by
        rw [eVerticalStripSeminorm_neg]
        gcongr
        exact eVerticalStripSeminorm_comp_sub_smul_le ha c hM r μ

end Differentiable
