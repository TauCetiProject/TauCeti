/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Temlyakov's property

A family `e` of vectors has *Temlyakov's property* with exponent `p` if the norm of
`∑ i ∈ Λ, a i • e i` is at most a constant times `M (#Λ)^(1/p)` when `‖a i‖ ≤ M` for `i ∈ Λ`, and
at least a positive constant times `M (#Λ)^(1/p)` when `M ≤ ‖a i‖` for `i ∈ Λ`. The unit vectors of
`ℓ^p` and, with `p = 2`, the orthonormal families have it, with both constants equal to `1`. The
property was found for wavelet bases of `L^p`, `1 < p < ∞`, normalized in `L^p`.

The property controls only sums whose coefficients are of comparable size. Splitting the
coefficients into dyadic levels, it also bounds every finite sum by its supremum norm and its
`ℓ^τ` quasi-norm for any `0 < τ < p` (`TauCeti.IsTemlyakov.exists_norm_sum_le`).

## Main definitions

* `TauCeti.IsTemlyakov`: Temlyakov's property with exponent `p`.

## Main results

* `TauCeti.IsTemlyakov.ne_zero`: the exponent is nonzero.
* `TauCeti.IsTemlyakov.exists_pos`: both constants can be taken positive.
* `TauCeti.IsTemlyakov.exists_norm_sum_le`: for `0 ≤ τ < p`, the norm of a finite sum whose
  coefficients are at most `t` is at most `K t^(1 - τ/p) (∑ ‖a i‖^τ)^(1/p)`.
* `TauCeti.isTemlyakov_of_le_of_le`: a family whose finite sums have norm equivalent to the `ℓ^p`
  norm of the coefficients has the property.
* `lp.isTemlyakov_single`, `Orthonormal.isTemlyakov`: the unit vectors of `ℓ^p` and orthonormal
  families.

## References

* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7, Lemma 1,
  (7.33)–(7.34), p. 115.
* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, (4.3.14), p. 257.
-/

public section

open Finset
open scoped NNReal

namespace TauCeti

variable {ι 𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  {e : ι → E} {p τ : ℝ}

variable (𝕜) in
/-- **Temlyakov's property** with exponent `p`: a sum over `#Λ` indices with coefficients of norm
at most (at least) `M` has norm at most (at least) a constant times `M (#Λ)^(1/p)`, where the
constant of the lower bound is positive. -/
def IsTemlyakov (e : ι → E) (p : ℝ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
    ((∀ i ∈ Λ, ‖a i‖ ≤ M) → ‖∑ i ∈ Λ, a i • e i‖ ≤ C₂ * M * (#Λ : ℝ) ^ (1 / p)) ∧
    ((∀ i ∈ Λ, M ≤ ‖a i‖) → C₁ * M * (#Λ : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖)

/-- The defining two-sided bound of Temlyakov's property. -/
theorem isTemlyakov_iff :
    IsTemlyakov 𝕜 e p ↔ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
      ((∀ i ∈ Λ, ‖a i‖ ≤ M) → ‖∑ i ∈ Λ, a i • e i‖ ≤ C₂ * M * (#Λ : ℝ) ^ (1 / p)) ∧
      ((∀ i ∈ Λ, M ≤ ‖a i‖) → C₁ * M * (#Λ : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖) :=
  Iff.rfl

/-- The exponent of Temlyakov's property is nonzero: for exponent `0` the bounds on the empty sum
would fail. -/
theorem IsTemlyakov.ne_zero (hT : IsTemlyakov 𝕜 e p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨C₁, _, hC₁, h⟩ := isTemlyakov_iff.1 hT
  have := (h ∅ 0 1).2 (by simp)
  simp only [one_div, inv_zero, Real.rpow_zero, sum_empty, norm_zero] at this
  linarith

/-- Both constants of Temlyakov's property can be taken positive. -/
theorem IsTemlyakov.exists_pos (hT : IsTemlyakov 𝕜 e p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
      ((∀ i ∈ Λ, ‖a i‖ ≤ M) → ‖∑ i ∈ Λ, a i • e i‖ ≤ C₂ * M * (#Λ : ℝ) ^ (1 / p)) ∧
      ((∀ i ∈ Λ, M ≤ ‖a i‖) → C₁ * M * (#Λ : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖) := by
  have hp := hT.ne_zero
  obtain ⟨C₁, C₂, hC₁, h⟩ := isTemlyakov_iff.1 hT
  refine ⟨C₁, max C₂ 1, hC₁, by positivity, fun Λ a M ↦ ⟨fun hM ↦ ?_, (h Λ a M).2⟩⟩
  obtain rfl | ⟨i, hi⟩ := Λ.eq_empty_or_nonempty
  · simp [Real.zero_rpow, hp]
  · have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM i hi)
    refine ((h Λ a M).1 hM).trans ?_
    gcongr
    exact le_max_left _ _

/-- The bound of one dyadic level: if `m / 2 ≤ ‖a i‖ ≤ m` on `Λ`, the upper Temlyakov bound
becomes a bound by the `τ`-th powers of the coefficients. -/
private theorem mul_card_rpow_le_of_half_le {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m) (hτ : 0 ≤ τ)
    (hp : 0 ≤ p) {Λ : Finset ι} {a : ι → 𝕜} (ha : ∀ i ∈ Λ, m / 2 ≤ ‖a i‖) :
    C * m * (#Λ : ℝ) ^ (1 / p) ≤
      C * 2 ^ (τ / p) * m ^ (1 - τ / p) * (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / p) := by
  have hS : 0 ≤ ∑ i ∈ Λ, ‖a i‖ ^ τ := sum_nonneg fun _ _ ↦ by positivity
  obtain rfl | hm := hm.eq_or_lt
  · rw [mul_zero, zero_mul]
    positivity
  have hcard : (m / 2) ^ (τ / p) * (#Λ : ℝ) ^ (1 / p) ≤ (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / p) := by
    rw [div_eq_mul_one_div τ p, Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun i hi ↦ by gcongr; exact ha i hi
  calc C * m * (#Λ : ℝ) ^ (1 / p)
      = C * 2 ^ (τ / p) * m ^ (1 - τ / p) * ((m / 2) ^ (τ / p) * (#Λ : ℝ) ^ (1 / p)) := by
        have h2 : (2 : ℝ) ^ (τ / p) ≠ 0 := by positivity
        have hm' : m ^ (τ / p) ≠ 0 := by positivity
        rw [Real.rpow_sub hm, Real.rpow_one, Real.div_rpow hm.le zero_le_two]
        field_simp
    _ ≤ _ := by gcongr

/-- Every `x ∈ (0, t]` lies in a dyadic level `[2^(-j-1) t, 2^(-j) t]`. -/
private theorem exists_half_le_and_le {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) :
    ∃ j : ℕ, t * (1 / 2) ^ j / 2 ≤ x ∧ x ≤ t * (1 / 2) ^ j := by
  have ht : 0 < t := hx.trans_le hxt
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos hx ht) ((div_le_one ht).2 hxt)
    one_half_pos one_half_lt_one
  rw [lt_div_iff₀' ht, pow_succ] at hj
  exact ⟨j, by linarith, (div_le_iff₀' ht).1 hj'⟩

/-- For a family with Temlyakov's property, the coefficients of norm zero can be discarded. -/
private theorem IsTemlyakov.norm_sum_le_norm_sum_filter (hT : IsTemlyakov 𝕜 e p) (Λ : Finset ι)
    (a : ι → 𝕜) : ‖∑ i ∈ Λ, a i • e i‖ ≤ ‖∑ i ∈ Λ with ‖a i‖ ≠ 0, a i • e i‖ := by
  obtain ⟨_, C, _, h⟩ := isTemlyakov_iff.1 hT
  have h₀ : ‖∑ i ∈ Λ with ¬‖a i‖ ≠ 0, a i • e i‖ ≤ 0 := by
    simpa using (h (Λ.filter (¬‖a ·‖ ≠ 0)) a 0).1 fun i hi ↦ (not_not.1 (mem_filter.1 hi).2).le
  rw [← sum_filter_add_sum_filter_not Λ (‖a ·‖ ≠ 0)]
  exact (norm_add_le _ _).trans (add_le_of_nonpos_right h₀)

/-- A finite sum over a family with Temlyakov's property of exponent `p` whose coefficients are
bounded by `t` is bounded, for each `0 ≤ τ < p`, by a constant times
`t^(1 - τ/p) (∑ ‖a i‖^τ)^(1/p)`. -/
theorem IsTemlyakov.exists_norm_sum_le (hT : IsTemlyakov 𝕜 e p) (hτ : 0 ≤ τ) (hτp : τ < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (t : ℝ), (∀ i ∈ Λ, ‖a i‖ ≤ t) →
      ‖∑ i ∈ Λ, a i • e i‖ ≤ K * t ^ (1 - τ / p) * (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / p) := by
  classical
  obtain ⟨_, C, _, hC, h⟩ := hT.exists_pos
  have hp : 0 < p := hτ.trans_lt hτp
  have hθ : 0 < 1 - τ / p := by rw [sub_pos, div_lt_one hp]; exact hτp
  set r : ℝ := (1 / 2) ^ (1 - τ / p)
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθ
  have : 0 < (1 - r)⁻¹ := inv_pos.2 (sub_pos.2 hr₁)
  refine ⟨C * 2 ^ (τ / p) * (1 - r)⁻¹, by positivity, fun Λ a t ht ↦ ?_⟩
  obtain rfl | ⟨i₀, hi₀⟩ := Λ.eq_empty_or_nonempty
  · simp [Real.zero_rpow, hp.ne']
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans (ht i₀ hi₀)
  -- Discard the vanishing coefficients; the others lie in the levels `[2^(-j-1) t, 2^(-j) t]`.
  set S := ∑ i ∈ Λ, ‖a i‖ ^ τ
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  set A := Λ.filter (‖a ·‖ ≠ 0)
  choose! J hJ using fun i (hi : i ∈ A) ↦
    exists_half_le_and_le ((norm_nonneg _).lt_of_ne' (mem_filter.1 hi).2) (ht i (mem_filter.1 hi).1)
  have hblock : ∀ j ∈ A.image J, ‖∑ i ∈ A with J i = j, a i • e i‖ ≤
      C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * r ^ j := by
    intro j _
    have hJ' : ∀ k ∈ A.filter (J · = j), t * (1 / 2) ^ j / 2 ≤ ‖a k‖ ∧ ‖a k‖ ≤ t * (1 / 2) ^ j :=
      fun k hk ↦ (mem_filter.1 hk).2 ▸ hJ k (mem_filter.1 hk).1
    calc ‖∑ i ∈ A with J i = j, a i • e i‖
        ≤ C * (t * (1 / 2) ^ j) * (#(A.filter (J · = j)) : ℝ) ^ (1 / p) :=
          (h _ a _).1 fun k hk ↦ (hJ' k hk).2
      _ ≤ C * 2 ^ (τ / p) * (t * (1 / 2) ^ j) ^ (1 - τ / p) *
            (∑ k ∈ A with J k = j, ‖a k‖ ^ τ) ^ (1 / p) :=
          mul_card_rpow_le_of_half_le hC.le (by positivity) hτ hp.le fun k hk ↦ (hJ' k hk).1
      _ ≤ C * 2 ^ (τ / p) * (t * (1 / 2) ^ j) ^ (1 - τ / p) * S ^ (1 / p) := by
          gcongr
          · exact sum_nonneg fun _ _ ↦ by positivity
          · exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
              fun _ _ _ ↦ by positivity
      _ = C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * r ^ j := by
          rw [Real.mul_rpow ht₀ (by positivity), Real.rpow_pow_comm one_half_pos.le]
          ring
  calc ‖∑ i ∈ Λ, a i • e i‖
      ≤ ‖∑ j ∈ A.image J, ∑ i ∈ A with J i = j, a i • e i‖ := by
        rw [sum_fiberwise_of_maps_to fun i hi ↦ mem_image_of_mem J hi]
        exact hT.norm_sum_le_norm_sum_filter Λ a
    _ ≤ ∑ j ∈ A.image J, C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * r ^ j :=
        norm_sum_le_of_le _ hblock
    _ ≤ C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * (1 - r)⁻¹ := by
        rw [← mul_sum, ← tsum_geometric_of_lt_one hr₀.le hr₁]
        gcongr
        exact (summable_geometric_of_lt_one hr₀.le hr₁).sum_le_tsum _ fun _ _ ↦ by positivity
    _ = C * 2 ^ (τ / p) * (1 - r)⁻¹ * t ^ (1 - τ / p) * S ^ (1 / p) := by ring

/-- A family whose finite sums have norm equivalent to the `ℓ^p` norm of the coefficients has
Temlyakov's property with exponent `p`. -/
theorem isTemlyakov_of_le_of_le {p : ℝ≥0} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hlower : ∀ (Λ : Finset ι) (a : ι → 𝕜),
      C₁ * (∑ i ∈ Λ, ‖a i‖ ^ (p : ℝ)) ^ (1 / p : ℝ) ≤ ‖∑ i ∈ Λ, a i • e i‖)
    (hupper : ∀ (Λ : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ Λ, a i • e i‖ ≤ C₂ * (∑ i ∈ Λ, ‖a i‖ ^ (p : ℝ)) ^ (1 / p : ℝ)) :
    IsTemlyakov 𝕜 e p := by
  have hp : 0 < (p : ℝ) := by
    refine p.coe_nonneg.lt_of_ne' fun hp ↦ ?_
    -- For exponent `0`, the lower bound fails for the empty sum.
    have := hlower ∅ 0
    simp only [hp, div_zero, Real.rpow_zero, mul_one, sum_empty, norm_zero] at this
    linarith
  have key (Λ : Finset ι) {M : ℝ} (hM : 0 ≤ M) :
      M * (#Λ : ℝ) ^ (1 / p : ℝ) = (∑ _i ∈ Λ, M ^ (p : ℝ)) ^ (1 / p : ℝ) := by
    rw [sum_const, nsmul_eq_mul, Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv hM hp.ne', mul_comm]
  refine isTemlyakov_iff.2 ⟨C₁, |C₂|, hC₁, fun Λ a M ↦ ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩⟩
  · obtain rfl | ⟨i, hi⟩ := Λ.eq_empty_or_nonempty
    · simp [Real.zero_rpow, hp.ne']
    · refine (hupper Λ a).trans ?_
      rw [mul_assoc, key Λ ((norm_nonneg _).trans (hM i hi))]
      gcongr with i hi
      · exact Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _
      · exact le_abs_self _
      · exact sum_nonneg fun _ _ ↦ by positivity
      · exact hM i hi
  · obtain hM₀ | hM₀ := le_total M 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₁.le hM₀)
        (by positivity)).trans (norm_nonneg _)
    · refine le_trans ?_ (hlower Λ a)
      rw [mul_assoc, key Λ hM₀]
      gcongr with i hi
      · exact sum_nonneg fun _ _ ↦ by positivity
      · exact hM i hi

end TauCeti

/-- The unit vectors of `ℓ^p` have Temlyakov's property with exponent `p`, for `1 ≤ p < ∞`. -/
theorem lp.isTemlyakov_single {ι 𝕜 : Type*} [DecidableEq ι] [NormedRing 𝕜] {p : ENNReal}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TauCeti.IsTemlyakov 𝕜 (fun i : ι ↦ lp.single (E := fun _ ↦ 𝕜) p i 1) p.toReal := by
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  lift p to ℝ≥0 using hp
  rw [ENNReal.coe_toReal] at hp₀ ⊢
  have h (Λ : Finset ι) (a : ι → 𝕜) :
      ‖∑ i ∈ Λ, a i • lp.single (E := fun _ ↦ 𝕜) p i 1‖ =
        (∑ i ∈ Λ, ‖a i‖ ^ (p : ℝ)) ^ (1 / p : ℝ) := by
    simp only [← lp.single_smul, smul_eq_mul, mul_one]
    have hnorm := lp.norm_sum_single (E := fun _ ↦ 𝕜) (p := p) (by simpa using hp₀) a Λ
    rw [ENNReal.coe_toReal] at hnorm
    rw [← hnorm, one_div, Real.rpow_rpow_inv (norm_nonneg _) hp₀.ne']
  exact TauCeti.isTemlyakov_of_le_of_le (C₁ := 1) (C₂ := 1) one_pos
    (fun Λ a ↦ by rw [one_mul, h]) (fun Λ a ↦ by rw [one_mul, h])

/-- Every orthonormal family has Temlyakov's property with exponent `2`. -/
theorem Orthonormal.isTemlyakov {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v : ι → E} (hv : Orthonormal 𝕜 v) : TauCeti.IsTemlyakov 𝕜 v 2 := by
  have h (Λ : Finset ι) (a : ι → 𝕜) :
      ‖∑ i ∈ Λ, a i • v i‖ = (∑ i ∈ Λ, ‖a i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have := hv.orthogonalFamily.norm_sum a Λ
    simp only [LinearIsometry.toSpanSingleton_apply] at this
    simp only [Real.rpow_two, ← this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  simpa using TauCeti.isTemlyakov_of_le_of_le (p := 2) (C₁ := 1) (C₂ := 1) one_pos
    (fun Λ a ↦ by rw [one_mul, NNReal.coe_ofNat, h])
    (fun Λ a ↦ by rw [one_mul, NNReal.coe_ofNat, h])
