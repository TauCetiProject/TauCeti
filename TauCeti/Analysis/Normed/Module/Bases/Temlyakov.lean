/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.MeanInequalities

/-!
# Temlyakov's property

A family `e` of vectors has *Temlyakov's property* with exponent `p` if the norm of
`∑ i ∈ Λ, a i • e i` is at most a constant times `M (#Λ)^(1/p)` when `‖a i‖ ≤ M` for `i ∈ Λ`, and
at least a positive constant times `M (#Λ)^(1/p)` when `M ≤ ‖a i‖` for `i ∈ Λ`. The unit vectors of
`ℓ^p` and, with `p = 2`, the orthonormal families have it, with both constants equal to `1`. The
property was found for wavelet bases of `L^p`, `1 < p < ∞`, normalized in `L^p`.

The two bounds give matching estimates when the coefficient norms are comparable.
Splitting the coefficients into dyadic levels, the upper bound alone controls every finite sum
in terms of the supremum norm of the coefficients and their
`ℓ^τ` quasi-norm for any `0 < τ < p` (`TauCeti.HasUpperTemlyakovBound.exists_norm_sum_le`).

## Main definitions

* `TauCeti.IsTemlyakov`: Temlyakov's property with exponent `p`.

## Main results

* `TauCeti.IsTemlyakov.ne_zero`: the exponent is nonzero.
* `TauCeti.IsTemlyakov.exists_pos`: both constants can be taken positive.
* `TauCeti.HasUpperTemlyakovBound.exists_norm_sum_le`: for `0 ≤ τ < p`, a finite sum with
  coefficient norms at most `t` is at most `K t^(1 - τ/p) (∑ ‖a i‖^τ)^(1/p)`.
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

variable (𝕜) in
/-- The upper estimate in Temlyakov's property, with a positive constant. -/
def HasUpperTemlyakovBound (e : ι → E) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
    (∀ i ∈ Λ, ‖a i‖ ≤ M) → ‖∑ i ∈ Λ, a i • e i‖ ≤ C * M * (#Λ : ℝ) ^ (1 / p)

/-- The defining upper Temlyakov estimate. -/
theorem hasUpperTemlyakovBound_iff :
    HasUpperTemlyakovBound 𝕜 e p ↔ ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
      (∀ i ∈ Λ, ‖a i‖ ≤ M) → ‖∑ i ∈ Λ, a i • e i‖ ≤ C * M * (#Λ : ℝ) ^ (1 / p) :=
  Iff.rfl

variable (𝕜) in
/-- The lower estimate in Temlyakov's property, with a positive constant. -/
def HasLowerTemlyakovBound (e : ι → E) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
    (∀ i ∈ Λ, M ≤ ‖a i‖) → C * M * (#Λ : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖

/-- The defining lower Temlyakov estimate. -/
theorem hasLowerTemlyakovBound_iff :
    HasLowerTemlyakovBound 𝕜 e p ↔ ∃ C : ℝ, 0 < C ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (M : ℝ),
      (∀ i ∈ Λ, M ≤ ‖a i‖) → C * M * (#Λ : ℝ) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖ :=
  Iff.rfl

/-- Temlyakov's property supplies the upper estimate used in Jackson's inequality. -/
theorem IsTemlyakov.upper (hT : IsTemlyakov 𝕜 e p) : HasUpperTemlyakovBound 𝕜 e p := by
  obtain ⟨_, C, _, hC, h⟩ := hT.exists_pos
  exact ⟨C, hC, fun Λ a M ↦ (h Λ a M).1⟩

/-- Temlyakov's property supplies the lower estimate used in Bernstein's inequality. -/
theorem IsTemlyakov.lower (hT : IsTemlyakov 𝕜 e p) : HasLowerTemlyakovBound 𝕜 e p := by
  obtain ⟨C, _, hC, h⟩ := isTemlyakov_iff.1 hT
  exact ⟨C, hC, fun Λ a M ↦ (h Λ a M).2⟩

/-- The upper and lower bounds may be established independently. -/
theorem isTemlyakov_iff_upper_and_lower :
    IsTemlyakov 𝕜 e p ↔ HasUpperTemlyakovBound 𝕜 e p ∧ HasLowerTemlyakovBound 𝕜 e p := by
  refine ⟨fun h ↦ ⟨h.upper, h.lower⟩, ?_⟩
  rintro ⟨⟨C₂, _, hu⟩, ⟨C₁, hC₁, hl⟩⟩
  exact ⟨C₁, C₂, hC₁, fun Λ a M ↦ ⟨hu Λ a M, hl Λ a M⟩⟩

/-- For a family with the upper Temlyakov bound, the coefficients of norm zero can be discarded. -/
private theorem HasUpperTemlyakovBound.norm_sum_le_norm_sum_filter
    (hT : HasUpperTemlyakovBound 𝕜 e p) (Λ : Finset ι)
    (a : ι → 𝕜) : ‖∑ i ∈ Λ, a i • e i‖ ≤ ‖∑ i ∈ Λ with ‖a i‖ ≠ 0, a i • e i‖ := by
  obtain ⟨C, _, h⟩ := hT
  have h₀ : ‖∑ i ∈ Λ with ¬‖a i‖ ≠ 0, a i • e i‖ ≤ 0 := by
    simpa using (h (Λ.filter (¬‖a ·‖ ≠ 0)) a 0) fun i hi ↦ (not_not.1 (mem_filter.1 hi).2).le
  rw [← sum_filter_add_sum_filter_not Λ (‖a ·‖ ≠ 0)]
  exact (norm_add_le _ _).trans (add_le_of_nonpos_right h₀)

/-- If every entry is at least `m / b` for a positive scale `b`, the power sum controls
`m` times the cardinality raised to `1 / p`. -/
private theorem mul_card_rpow_le_of_div_le {ι : Type*} {b m τ p : ℝ} (hb : 0 < b) (hm : 0 ≤ m)
    (hτ : 0 ≤ τ) (hp : 0 ≤ p) {Λ : Finset ι} {u : ι → ℝ} (ha : ∀ i ∈ Λ, m / b ≤ u i) :
    m * (Λ.card : ℝ) ^ (1 / p) ≤
      b ^ (τ / p) * m ^ (1 - τ / p) * (∑ i ∈ Λ, u i ^ τ) ^ (1 / p) := by
  have hS : 0 ≤ ∑ i ∈ Λ, u i ^ τ := Finset.sum_nonneg fun i hi ↦
    Real.rpow_nonneg ((by positivity : 0 ≤ m / b).trans (ha i hi)) _
  obtain rfl | hm := hm.eq_or_lt
  · rw [zero_mul]
    positivity
  have hcard := mul_card_rpow_le_sum_rpow (by positivity : 0 ≤ m / b) hτ
    (by positivity : 0 ≤ 1 / p) ha
  rw [← div_eq_mul_one_div] at hcard
  calc m * (Λ.card : ℝ) ^ (1 / p)
      = b ^ (τ / p) * m ^ (1 - τ / p) * ((m / b) ^ (τ / p) * (Λ.card : ℝ) ^ (1 / p)) := by
        have hb' : b ^ (τ / p) ≠ 0 := by positivity
        have hm' : m ^ (τ / p) ≠ 0 := by positivity
        rw [Real.rpow_sub hm, Real.rpow_one, Real.div_rpow hm.le hb.le]
        field_simp
    _ ≤ _ := by gcongr

private theorem norm_sum_le_of_dyadic_level {C t : ℝ} {Λ D : Finset ι} {a : ι → 𝕜}
    (hC : 0 < C) (h : ∀ (S : Finset ι) (c : ι → 𝕜) (M : ℝ),
      (∀ i ∈ S, ‖c i‖ ≤ M) → ‖∑ i ∈ S, c i • e i‖ ≤ C * M * (#S : ℝ) ^ (1 / p))
    (hτ : 0 ≤ τ) (hp : 0 < p) (ht : 0 ≤ t) (j : ℕ) (hD : D ⊆ Λ)
    (hj : ∀ i ∈ D, ‖a i‖ ∈ Set.Ioc (t * (1 / 2) ^ j / 2) (t * (1 / 2) ^ j)) :
    ‖∑ i ∈ D, a i • e i‖ ≤ C * 2 ^ (τ / p) * t ^ (1 - τ / p) *
      (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / p) * ((1 / 2 : ℝ) ^ (1 - τ / p)) ^ j := by
  calc ‖∑ i ∈ D, a i • e i‖
      ≤ C * (t * (1 / 2) ^ j) * (#D : ℝ) ^ (1 / p) :=
        h _ a _ fun k hk ↦ (hj k hk).2
    _ ≤ C * 2 ^ (τ / p) * (t * (1 / 2) ^ j) ^ (1 - τ / p) *
          (∑ k ∈ D, ‖a k‖ ^ τ) ^ (1 / p) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_card_rpow_le_of_div_le zero_lt_two (by positivity) hτ hp.le
            (u := fun k ↦ ‖a k‖) (Λ := D) fun k hk ↦ (hj k hk).1.le) hC.le
    _ ≤ C * 2 ^ (τ / p) * (t * (1 / 2) ^ j) ^ (1 - τ / p) *
          (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / p) := by
        gcongr
        exact sum_nonneg fun _ _ ↦ by positivity
    _ = _ := by
        rw [Real.mul_rpow ht (by positivity), Real.rpow_pow_comm one_half_pos.le]
        ring

/-- A finite sum over a family with the upper Temlyakov bound of exponent `p` whose coefficients are
bounded by `t` is bounded, for each `0 ≤ τ < p`, by a constant times
`t^(1 - τ/p) (∑ ‖a i‖^τ)^(1/p)`. -/
theorem HasUpperTemlyakovBound.exists_norm_sum_le
    (hT : HasUpperTemlyakovBound 𝕜 e p) (hτ : 0 ≤ τ) (hτp : τ < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Λ : Finset ι) (a : ι → 𝕜) (t : ℝ), (∀ i ∈ Λ, ‖a i‖ ≤ t) →
      ‖∑ i ∈ Λ, a i • e i‖ ≤ K * t ^ (1 - τ / p) * (∑ i ∈ Λ, ‖a i‖ ^ τ) ^ (1 / p) := by
  have ⟨C, hC, h⟩ := hT
  have hp : 0 < p := hτ.trans_lt hτp
  have hθ : 0 < 1 - τ / p := sub_pos.2 ((div_lt_one hp).2 hτp)
  set r : ℝ := (1 / 2) ^ (1 - τ / p)
  have hr₁ : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθ
  have : 0 < (1 - r)⁻¹ := inv_pos.2 (sub_pos.2 hr₁)
  refine ⟨C * 2 ^ (τ / p) * (1 - r)⁻¹, by positivity, fun Λ a t ht ↦ ?_⟩
  obtain rfl | ⟨i₀, hi₀⟩ := Λ.eq_empty_or_nonempty
  · simp [Real.zero_rpow, hp.ne']
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans (ht i₀ hi₀)
  set S := ∑ i ∈ Λ, ‖a i‖ ^ τ
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  set A := Λ.filter (‖a ·‖ ≠ 0)
  -- Assign each nonzero coefficient to a dyadic interval in (0, t].
  have cover : Set.Ioc 0 t = ⋃ j : ℕ, Set.Ioc (t * (1 / 2) ^ j / 2) (t * (1 / 2) ^ j) := by
    simpa only [one_div_pow, mul_one_div, div_div, pow_succ] using
      (iUnion_Ioc_div_pow_succ_div_pow one_lt_two t).symm
  choose! J hJ using fun i (hi : i ∈ A) ↦ Set.mem_iUnion.mp (cover ▸
    (show ‖a i‖ ∈ Set.Ioc 0 t from
      ⟨(norm_nonneg _).lt_of_ne' (mem_filter.1 hi).2, ht i (mem_filter.1 hi).1⟩))
  have hblock : ∀ j ∈ A.image J, ‖∑ i ∈ A with J i = j, a i • e i‖ ≤
      C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * r ^ j := fun j _ ↦
    norm_sum_le_of_dyadic_level hC h hτ hp ht₀ j ((filter_subset _ _).trans (filter_subset _ _))
      fun k hk ↦ (mem_filter.1 hk).2 ▸ hJ k (mem_filter.1 hk).1
  -- Sum the occupied levels and bound their geometric weights by the full series.
  calc ‖∑ i ∈ Λ, a i • e i‖
      ≤ ‖∑ j ∈ A.image J, ∑ i ∈ A with J i = j, a i • e i‖ := by
        rw [sum_fiberwise_of_maps_to fun i hi ↦ mem_image_of_mem J hi]
        exact hT.norm_sum_le_norm_sum_filter Λ a
    _ ≤ ∑ j ∈ A.image J, C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * r ^ j :=
        norm_sum_le_of_le _ hblock
    _ ≤ C * 2 ^ (τ / p) * t ^ (1 - τ / p) * S ^ (1 / p) * (1 - r)⁻¹ := by
        rw [← mul_sum, ← tsum_geometric_of_lt_one (by positivity) hr₁]
        gcongr
        exact (summable_geometric_of_lt_one (by positivity) hr₁).sum_le_tsum _ (by bound)
    _ = C * 2 ^ (τ / p) * (1 - r)⁻¹ * t ^ (1 - τ / p) * S ^ (1 / p) := by ring

/-- An upper ℓ^p estimate on finite sums gives the upper Temlyakov bound. -/
theorem hasUpperTemlyakovBound_of_le (hp : 0 < p) {C₂ : ℝ}
    (hupper : ∀ (Λ : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ Λ, a i • e i‖ ≤ C₂ * (∑ i ∈ Λ, ‖a i‖ ^ p) ^ (1 / p)) :
    HasUpperTemlyakovBound 𝕜 e p := by
  refine ⟨max C₂ 1, by positivity, fun Λ a M hM ↦ ?_⟩
  obtain rfl | ⟨i, hi⟩ := Λ.eq_empty_or_nonempty
  · simp [Real.zero_rpow, hp.ne']
  refine (hupper Λ a).trans ?_
  have hM₀ := (norm_nonneg _).trans (hM i hi)
  rw [mul_assoc, mul_comm M, ← Real.Lp_const_of_nonneg Λ hM₀ hp.ne']
  gcongr with i hi
  · exact Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _
  · exact le_max_left _ _
  · exact sum_nonneg fun _ _ ↦ by positivity
  · exact hM i hi

/-- A lower ℓ^p estimate on finite sums gives the lower Temlyakov bound. -/
theorem hasLowerTemlyakovBound_of_le (hp : 0 < p) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hlower : ∀ (Λ : Finset ι) (a : ι → 𝕜),
      C₁ * (∑ i ∈ Λ, ‖a i‖ ^ p) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖) :
    HasLowerTemlyakovBound 𝕜 e p := by
  refine ⟨C₁, hC₁, fun Λ a M hM ↦ ?_⟩
  obtain hM₀ | hM₀ := le_total M 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₁.le hM₀)
      (by positivity)).trans (norm_nonneg _)
  refine le_trans ?_ (hlower Λ a)
  rw [mul_assoc, mul_comm M, ← Real.Lp_const_of_nonneg Λ hM₀ hp.ne']
  gcongr with i hi
  · exact sum_nonneg fun _ _ ↦ by positivity
  · exact hM i hi

/-- A family whose finite sums have norm equivalent to the `ℓ^p` norm of the coefficients has
Temlyakov's property with exponent `p`. -/
theorem isTemlyakov_of_le_of_le (hp : 0 < p) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hlower : ∀ (Λ : Finset ι) (a : ι → 𝕜),
      C₁ * (∑ i ∈ Λ, ‖a i‖ ^ p) ^ (1 / p) ≤ ‖∑ i ∈ Λ, a i • e i‖)
    (hupper : ∀ (Λ : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ Λ, a i • e i‖ ≤ C₂ * (∑ i ∈ Λ, ‖a i‖ ^ p) ^ (1 / p)) :
    IsTemlyakov 𝕜 e p :=
  isTemlyakov_iff_upper_and_lower.2
    ⟨hasUpperTemlyakovBound_of_le hp hupper, hasLowerTemlyakovBound_of_le hp hC₁ hlower⟩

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
  exact TauCeti.isTemlyakov_of_le_of_le (C₁ := 1) (C₂ := 1) hp₀ one_pos
    (fun Λ a ↦ by rw [one_mul, h]) (fun Λ a ↦ by rw [one_mul, h])

/-- Every orthonormal family has Temlyakov's property with exponent `2`. -/
theorem Orthonormal.isTemlyakov {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v : ι → E} (hv : Orthonormal 𝕜 v) : TauCeti.IsTemlyakov 𝕜 v 2 := by
  have h (Λ : Finset ι) (a : ι → 𝕜) :
      ‖∑ i ∈ Λ, a i • v i‖ = (∑ i ∈ Λ, ‖a i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have := hv.orthogonalFamily.norm_sum a Λ
    simp only [LinearIsometry.toSpanSingleton_apply] at this
    simp only [Real.rpow_two, ← this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  exact TauCeti.isTemlyakov_of_le_of_le (C₁ := 1) (C₂ := 1) zero_lt_two one_pos
    (fun Λ a ↦ by rw [one_mul, h])
    (fun Λ a ↦ by rw [one_mul, h])
