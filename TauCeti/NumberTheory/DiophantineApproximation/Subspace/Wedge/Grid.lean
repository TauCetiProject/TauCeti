/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Recovery
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Wedge.Minima

import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.LinearIndependent.Unitriangular
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Properness
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Finitely many wedge domains for all large levels

Let `approxDomain S₀ L c Q` be the approximation domains of forms `L` independent at the
infinite places and at `S₀`, with exponents of weight at most `-ε < 0`, and let `N = card ι`. At a
level `Q` where the domain spans a subspace of rank `R` with `0 < R < N`, a large jump of the
successive minima `μ` at some `k ∈ [R, N)` and Evertse's lemma put the Plücker vectors of the
`(N - k)`-subfamilies of the corrected minimal vectors meeting the first `k` into the wedge domain
`S(Q)`, the approximation domain of the wedge forms with the exponents
`wedgeExponent c (N - k) k σ μ C Q`, whose weight is at most `-ε / (2 N²)` for large `Q`
(`TauCeti.NumberField.exists_plucker_mem_approxDomain_wedgeForms` and
`TauCeti.NumberField.eventually_approxWeight_wedgeExponent_le`).

These exponents move with `Q`, through the minima and through `logb Q C`. This file replaces them
by finitely many systems independent of `Q`, so that results about the approximation domains of
one fixed system, at all levels, apply to the wedge domains. The base-`Q` logarithms of the
minima lie in a fixed interval `[-B, B]`
(`TauCeti.NumberField.exists_pos_forall_rpow_le_successiveMinimum_le`), so rounding them up to a
mesh `γ` leaves finitely many values (`TauCeti.exists_finset_forall_exists_le_lt_add`), and
`logb Q C` is replaced by `2 γ` once it is at most `γ` in absolute value. At an infinite place
the rounded exponent of a `p`-subset exceeds the wedge exponent by at least `0` and at most
`(p + 4) γ`, so for small `γ` the rounded system has weight at most `-ε / (4 N²)`, and since a
domain grows with its exponents (`TauCeti.NumberField.approxDomain_mono`) the Plücker vectors lie
in its domain at level `Q` (`TauCeti.NumberField.exists_finset_forall_plucker_mem_approxDomain`).
The span of the first `k` corrected vectors contains the domain, and it is recovered from the
wedge span (`TauCeti.recoverSpan_wedgeSpan`). Each rounded system has negative weight, so above a
level its domain spans a proper subspace (`TauCeti.NumberField.eventually_approxSpan_ne_top`);
since it contains the Plücker vectors of the `p`-subfamilies of a basis meeting the first `k`,
that subspace is their wedge span, a hyperplane. Hence above a level every domain of positive rank
lies in the subspace recovered from a hyperplane spanned by the domain of one of finitely many
fixed wedge systems, at the same level
(`TauCeti.NumberField.exists_finset_forall_approxSpan_eq_bot_or_le_recoverSpan`). Finiteness of
the hyperplanes such a fixed system spans at all levels therefore gives finitely many subspaces
containing all the domains.

The rounded systems are indexed by the rounded logarithms and by a bijection at each infinite
place, so their number depends on the number of infinite places; the statement asserts only that
they are finitely many.

## Main results

* `TauCeti.NumberField.exists_finset_forall_plucker_mem_approxDomain`: above a level, the Plücker
  vectors of the corrected minimal vectors lie in the domain of one of finitely many systems of
  wedge exponents of negative weight, fixed for each exterior degree.
* `TauCeti.NumberField.exists_finset_forall_approxSpan_eq_bot_or_le_recoverSpan`: above a level,
  every domain is `0` or lies in the subspace recovered from the hyperplane spanned by the domain
  of one of finitely many wedge systems of negative weight.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  7.5.30–7.5.33.
* J.-H. Evertse, *An improvement of the quantitative Subspace theorem*, Compositio Math. 101
  (1996), 225–311, Lemma 18.
-/

public section

open Filter Finset Module NumberField NumberField.mixedEmbedding Set.powersetCard
open scoped Pointwise

namespace TauCeti.NumberField

/-- Rounding the base-`Q` logarithms of the minima up by less than `γ`, and replacing `logb Q C`
by `2 γ` where `|logb Q C| ≤ γ`, raises the archimedean wedge exponent of a `p`-subset, `0 < p`,
by at least `0` and at most `(p + 4) γ`. The minima attached to `T` are the `μ (f t)`. -/
private theorem logb_wedgeGain_le_and_le {ι : Type*} {Q C γ : ℝ} {μ a : ℕ → ℝ} {N k p : ℕ}
    {f : ι → ℕ} {T : Finset ι} [Decidable (∀ t ∈ T, k ≤ f t)] (hC : 0 < C)
    (hCγ : |Real.logb Q C| ≤ γ) (hμ : ∀ l < N, 0 < μ l)
    (ha : ∀ l < N, Real.logb Q (μ l) ≤ a l ∧ a l < Real.logb Q (μ l) + γ)
    (hp : 0 < p) (hkp : k + p = N) (hT : T.card = p) (hf : ∀ t ∈ T, f t < N) :
    Real.logb Q (C * ((if ∀ t ∈ T, k ≤ f t then μ (k - 1) / μ k else 1) *
        ∏ t ∈ T, μ (f t))) ≤
      2 * γ + ∑ t ∈ T, a (f t) + (if ∀ t ∈ T, k ≤ f t then a (k - 1) - a k else 0) ∧
    2 * γ + ∑ t ∈ T, a (f t) + (if ∀ t ∈ T, k ≤ f t then a (k - 1) - a k else 0) ≤
      Real.logb Q (C * ((if ∀ t ∈ T, k ≤ f t then μ (k - 1) / μ k else 1) *
        ∏ t ∈ T, μ (f t))) + (p + 4) * γ := by
  have hprod : ∏ t ∈ T, μ (f t) ≠ 0 := prod_ne_zero_iff.2 fun t ht ↦ (hμ _ (hf t ht)).ne'
  have hlow : ∑ t ∈ T, Real.logb Q (μ (f t)) ≤ ∑ t ∈ T, a (f t) :=
    sum_le_sum fun t ht ↦ (ha _ (hf t ht)).1
  have hhigh : ∑ t ∈ T, a (f t) ≤ ∑ t ∈ T, Real.logb Q (μ (f t)) + p * γ := by
    have h := sum_le_sum fun t ht ↦ (ha _ (hf t ht)).2.le
    rwa [sum_add_distrib, sum_const, hT, nsmul_eq_mul] at h
  obtain ⟨hC₁, hC₂⟩ := abs_le.1 hCγ
  by_cases htop : ∀ t ∈ T, k ≤ f t
  · have hk₁ := ha (k - 1) (by omega)
    have hk := ha k (by omega)
    simp only [eq_true htop, ↓reduceIte]
    rw [Real.logb_mul hC.ne' (mul_ne_zero
      (div_ne_zero (hμ _ (by omega)).ne' (hμ _ (by omega)).ne') hprod),
      Real.logb_mul (div_ne_zero (hμ _ (by omega)).ne' (hμ _ (by omega)).ne') hprod,
      Real.logb_div (hμ _ (by omega)).ne' (hμ _ (by omega)).ne',
      Real.logb_prod _ _ fun t ht ↦ (hμ _ (hf t ht)).ne']
    constructor <;> nlinarith
  · simp only [eq_false htop, ↓reduceIte]
    rw [one_mul, Real.logb_mul hC.ne' hprod,
      Real.logb_prod _ _ fun t ht ↦ (hμ _ (hf t ht)).ne']
    constructor <;> nlinarith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
/-- The wedge exponents with the base-`Q` logarithms of the minima replaced by fixed values `a`
and `logb Q C` by `γ`. At an infinite place `w`, the exponent of `T` is
`∑ t ∈ T, c w t + γ + ∑ t ∈ T, a ((τ w).symm t)`, plus `a (k - 1) - a k` when every
`(τ w).symm t` is at least `k`; at every other absolute value it is `∑ t ∈ T, c v t`. -/
private noncomputable def gridExponent (c : AbsoluteValue K ℝ → ι → ℝ) (p k : ℕ)
    (τ : InfinitePlace K → Fin (Fintype.card ι) ≃ ι) (a : ℕ → ℝ) (γ : ℝ) :
    AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ :=
  fun v T ↦ ∑ t ∈ (T : Finset ι), c v t +
    if h : ∃ w : InfinitePlace K, w.val = v then
      γ + ∑ t ∈ (T : Finset ι), a ((τ h.choose).symm t) +
        if ∀ t ∈ (T : Finset ι), k ≤ ((τ h.choose).symm t : ℕ) then a (k - 1) - a k else 0
    else 0

variable {c : AbsoluteValue K ℝ → ι → ℝ} {p k : ℕ} {τ : InfinitePlace K → Fin (Fintype.card ι) ≃ ι}
  {a : ℕ → ℝ} {γ : ℝ}

open scoped Classical in
private theorem gridExponent_infinitePlace (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    gridExponent c p k τ a γ w.val T = ∑ t ∈ (T : Finset ι), c w.val t +
      (γ + ∑ t ∈ (T : Finset ι), a ((τ w).symm t) +
        if ∀ t ∈ (T : Finset ι), k ≤ ((τ w).symm t : ℕ) then a (k - 1) - a k else 0) := by
  have hw (h : ∃ w' : InfinitePlace K, w'.val = w.val) : h.choose = w :=
    Subtype.ext h.choose_spec
  rw [gridExponent, dite_eq_left_of_eq_true (eq_true ⟨w, rfl⟩)]
  simp only [hw]

private theorem gridExponent_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (T : Set.powersetCard ι p) :
    gridExponent c p k τ a γ v T = ∑ t ∈ (T : Finset ι), c v t := by
  have h : ¬∃ w : InfinitePlace K, w.val = v := fun ⟨w, hw⟩ ↦ w.not_isNonarchimedean (hw ▸ hv)
  rw [gridExponent, dite_eq_right_of_eq_false (eq_false h), add_zero]

/-- The rounded exponents dominate the wedge exponents, and exceed them at the infinite places by
at most `(p + 4) γ`, when the rounded logarithms `a` and the bijections `τ` match the minima `μ`
and the bijections `σ` at the infinite places. -/
private theorem wedgeExponent_le_gridExponent_and_le
    {σ : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q : ℝ} (hC : 0 < C)
    (hCγ : |Real.logb Q C| ≤ γ)
    (hμ : ∀ l < Fintype.card ι, 0 < μ l)
    (ha : ∀ l < Fintype.card ι, Real.logb Q (μ l) ≤ a l ∧ a l < Real.logb Q (μ l) + γ)
    (hp : 0 < p) (hkp : k + p = Fintype.card ι) (hτ : ∀ w : InfinitePlace K, τ w = σ w.val)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponent c p k σ μ C Q w.val T ≤ gridExponent c p k τ a (2 * γ) w.val T ∧
      gridExponent c p k τ a (2 * γ) w.val T ≤
        wedgeExponent c p k σ μ C Q w.val T + (p + 4) * γ := by
  classical
  rw [gridExponent_infinitePlace, wedgeExponent_of_not_isNonarchimedean w.not_isNonarchimedean,
    hτ, wedgeGain_def]
  have h := logb_wedgeGain_le_and_le (f := fun t ↦ ((σ w.val).symm t : ℕ)) hC hCγ hμ ha hp hkp
    (card_eq T) fun t _ ↦ ((σ w.val).symm t).isLt
  -- The two sides decide the same top-block condition, through possibly different instances.
  constructor <;> split_ifs at h ⊢ <;> linarith [h.1, h.2]

/-- The weight of the rounded exponents exceeds that of the wedge exponents by at most `δ`, for any
`δ ≥ [K : ℚ] · 2 ^ card ι · (card ι + 4) · γ`. -/
private theorem approxWeight_gridExponent_le {S₀ : Finset (FinitePlace K)}
    {σ : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q δ : ℝ}
    (hC : 0 < C) (hCγ : |Real.logb Q C| ≤ γ) (hμ : ∀ l < Fintype.card ι, 0 < μ l)
    (ha : ∀ l < Fintype.card ι, Real.logb Q (μ l) ≤ a l ∧ a l < Real.logb Q (μ l) + γ)
    (hp : 0 < p) (hkp : k + p = Fintype.card ι) (hτ : ∀ w : InfinitePlace K, τ w = σ w.val)
    (hδ : finrank ℚ K * 2 ^ Fintype.card ι * (Fintype.card ι + 4) * γ ≤ δ) :
    approxWeight S₀ (gridExponent c p k τ a (2 * γ)) ≤
      approxWeight S₀ (wedgeExponent c p k σ μ C Q) + δ := by
  classical
  have hγ : 0 ≤ γ := (abs_nonneg _).trans hCγ
  -- Compare with the wedge exponents raised by `(p + 4) γ` at the archimedean absolute values.
  let b : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ :=
    fun v _ ↦ if IsNonarchimedean v then 0 else (p + 4) * γ
  have hle : approxWeight S₀ (gridExponent c p k τ a (2 * γ)) ≤
      approxWeight S₀ (wedgeExponent c p k σ μ C Q + b) := by
    refine approxWeight_mono (fun w T ↦ ?_) fun v _ T ↦ ?_
    · simpa [b, w.not_isNonarchimedean] using
        (wedgeExponent_le_gridExponent_and_le hC hCγ hμ ha hp hkp hτ w T).2
    · have hv : IsNonarchimedean v.val := v.add_le
      simp [b, hv, gridExponent_of_isNonarchimedean hv]
  have hb : approxWeight S₀ b =
      finrank ℚ K * (Fintype.card ι).choose p * ((p + 4) * γ) := by
    have hfin : ∑ v ∈ S₀, ∑ T, b v.val T = 0 := sum_eq_zero fun v _ ↦ sum_eq_zero fun T _ ↦ by
      have hv : IsNonarchimedean v.val := v.add_le
      simp [b, hv]
    have hinf (w : InfinitePlace K) :
        ∑ T, b w.val T = (Fintype.card ι).choose p * ((p + 4) * γ) := by
      simp only [b, w.not_isNonarchimedean, ↓reduceIte, sum_const, card_univ,
        Set.powersetCard.fintypeCard, nsmul_eq_mul]
    rw [approxWeight_def, hfin, add_zero]
    simp_rw [hinf]
    rw [← sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_assoc]
  have hM : ((Fintype.card ι).choose p : ℝ) ≤ 2 ^ Fintype.card ι := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have hpN : (p : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show p ≤ Fintype.card ι by omega)
  rw [approxWeight_add, hb] at hle
  refine hle.trans (add_le_add le_rfl (le_trans ?_ hδ))
  rw [mul_assoc, mul_assoc, mul_assoc]
  gcongr

/-- Above a level, `1 < Q`, `|logb Q C| ≤ γ`, and the base-`Q` logarithms of the first `card ι`
successive minima of the domain lie in `[-B, B]`, `B = card ι · (A + 1) / [K : ℚ]` with `A` the
absolute weight of `c`. -/
private theorem eventually_abs_logb_le {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (c : AbsoluteValue K ℝ → ι → ℝ) (C : ℝ)
    (hγ : 0 < γ) :
    ∀ᶠ Q in atTop, 1 < Q ∧ |Real.logb Q C| ≤ γ ∧ ∀ l < Fintype.card ι,
      |Real.logb Q ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l)| ≤
        Fintype.card ι * (approxAbsWeight S₀ c + 1) / finrank ℚ K := by
  obtain ⟨Q₁, -, hconf⟩ :=
    exists_pos_forall_rpow_le_successiveMinimum_le hLinf hLfin (approxAbsWeight S₀ c)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop Q₁,
    Real.tendsto_log_atTop.eventually_ge_atTop (|Real.log C| / γ)] with Q hQ hQ₁ hlog
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  refine ⟨hQ, ?_, fun l hl ↦ ?_⟩
  · rw [← Real.log_div_log, abs_div, abs_of_pos (Real.log_pos hQ), div_le_iff₀ (Real.log_pos hQ)]
    rwa [div_le_iff₀ hγ, mul_comm] at hlog
  obtain ⟨h₁, h₂⟩ := hconf c le_rfl hQ₁ hl
  refine abs_le.2 ⟨?_, ?_⟩
  · simpa [Real.logb_rpow hQ₀ hQ.ne'] using
      Real.logb_le_logb_of_le hQ (Real.rpow_pos_of_pos hQ₀ _) h₁
  · simpa [Real.logb_rpow hQ₀ hQ.ne'] using
      Real.logb_le_logb_of_le hQ (successiveMinimum_approx_pos hLinf hLfin c hQ₀ hl) h₂

/-- The domain is spanned by its first `R` minimal vectors, so for `R ≤ k < card ι` the first `k`
vectors of a triangular correction of them span a subspace containing it. -/
private theorem approxSpan_le_span_image_of_sub_mem_span {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {x y : Fin (Fintype.card ι) → ι → K} (hx : LinearIndependent K x)
    (hxΛ : ∀ l, x l ∈ approxModule S₀ L c Q)
    (hxB : ∀ l : Fin (Fintype.card ι), (fun j ↦ mixedEmbedding K (x l j)) ∈
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q)
    (hspan : ∀ j, y j - x j ∈ Submodule.span K (x '' Set.Iio j))
    (hRk : finrank K (approxSpan S₀ L c Q) ≤ k) (hkN : k < Fintype.card ι) :
    approxSpan S₀ L c Q ≤ Submodule.span K (y '' {j | (j : ℕ) < k}) := by
  have hIio : {j : Fin (Fintype.card ι) | (j : ℕ) < k} = Set.Iio ⟨k, hkN⟩ := by
    ext j
    simp [Fin.lt_def]
  rw [approxSpan_eq_span_image hLinf hLfin c hQ hx hxΛ hxB, hIio,
    Submodule.span_image_Iio_eq_span_image_Iio _ fun j _ ↦ hspan j]
  exact Submodule.span_mono (Set.image_mono fun j hj ↦
    Fin.lt_def.2 (lt_of_lt_of_le (Set.mem_ofPred.1 hj) hRk))

/-- **The wedge construction at a large jump.** There is `C > 0`, depending only on `K` and `ι`,
such that at a level `Q > 1` where the domain has rank `R` with `0 < R < card ι`, for minimal
vectors `x`, some `k ∈ [R, card ι)` carries the jump `(μ (k - 1) / μ k) ^ card ι ≤ μ (card ι - 1)⁻¹`
of the minima `μ`, and triangular corrections `y` of `x` whose first `k` vectors span a subspace
containing the domain have the Plücker vectors of their `(card ι - k)`-subfamilies meeting the
first `k` in the wedge domain `S(Q)`. -/
private theorem exists_jump_plucker_mem_approxDomain [LinearOrder ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)},
      (∀ v : InfinitePlace K, LinearIndependent K (L v.val)) →
      (∀ v ∈ S₀, LinearIndependent K (L v.val)) →
      ∀ (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ} {x : Fin (Fintype.card ι) → ι → K}, 1 < Q →
        0 < finrank K (approxSpan S₀ L c Q) →
        finrank K (approxSpan S₀ L c Q) < Fintype.card ι → LinearIndependent K x →
        (∀ l, x l ∈ approxModule S₀ L c Q) →
        (∀ l : Fin (Fintype.card ι), (fun j ↦ mixedEmbedding K (x l j)) ∈
          (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) →
        ∃ k, finrank K (approxSpan S₀ L c Q) ≤ k ∧ k < Fintype.card ι ∧
          ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (k - 1) /
            (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k) ^ Fintype.card ι ≤
            ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q)
              (Fintype.card ι - 1))⁻¹ ∧
          ∃ (y : Fin (Fintype.card ι) → ι → K) (σ : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι),
            (∀ j, y j - x j ∈ Submodule.span K (x '' Set.Iio j)) ∧
            approxSpan S₀ L c Q ≤ Submodule.span K (y '' {j | (j : ℕ) < k}) ∧
            ∀ J : Set.powersetCard (Fin (Fintype.card ι)) (Fintype.card ι - k),
              (∃ j ∈ J, (j : ℕ) < k) →
              plucker (y ∘ ofFinEmbEquiv.symm J) ∈
                approxDomain S₀ (fun v ↦ wedgeForms (L v) (Fintype.card ι - k))
                  (wedgeExponent c (Fintype.card ι - k) k σ
                    ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q)) C Q) Q := by
  obtain ⟨C, hC, hE⟩ := exists_plucker_mem_approxDomain_wedgeForms (K := K) (ι := ι)
  refine ⟨C, hC, ?_⟩
  intro S₀ L hLinf hLfin c Q x hQ hR hRN hx hxΛ hxB
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  set μ := (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q)
  have hμ (l : ℕ) (hl : l < Fintype.card ι) : 0 < μ l :=
    successiveMinimum_approx_pos hLinf hLfin c hQ0 hl
  obtain ⟨k, hk, hjump⟩ := exists_div_pow_le_inv hLinf hLfin c hQ0
    (fun h ↦ hR.ne' (by rw [h, finrank_bot])) fun h ↦ hRN.ne (by
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card])
  obtain ⟨hRk, hkN⟩ := mem_Ico.1 hk
  have hmono := monotoneOn_successiveMinimum_approx hLinf hLfin c hQ0
  obtain ⟨y, σ, hspan, hmem⟩ := hE S₀ L c Q x μ hLinf hLfin hQ0 hQ.ne' hx hmono hμ hxΛ
    fun v i l ↦ (mixedEmbedding_mem_smul_approxBody_iff (hμ l l.isLt)).1 (hxB l) v i
  -- Raising the jump to the exponent `card ι ≥ card ι - R` keeps it: the ratio is at most `1`.
  refine ⟨k, hRk, hkN, (pow_le_pow_of_le_one (div_pos (hμ _ (by omega)) (hμ k hkN)).le
      (div_le_one_of_le₀ (hmono (by simp; omega) (by simpa using hkN) (by omega)) (hμ k hkN).le)
      (Nat.sub_le _ (finrank K (approxSpan S₀ L c Q)))).trans hjump, y, σ, hspan,
    approxSpan_le_span_image_of_sub_mem_span hLinf hLfin c hQ0 hx hxΛ hxB hspan hRk hkN,
    hmem k (Fintype.card ι - k)⟩

/-- **Finitely many wedge domains of negative weight above a level** (Bombieri–Gubler
7.5.30–7.5.32; Evertse 1996, Lemma 18). Let the forms `L` be linearly independent at the infinite
places and at `S₀`, let `N = card ι`, and let `approxWeight S₀ c ≤ -ε < 0`. There are a level `Q₀`
and, for each exterior degree `p`, a finite set `𝒞 p` of exponent systems of the `p`-th wedge
forms, each of weight at most `-ε / (4 N²)`, with the following property. Let `Q ≥ Q₀` be a level
at which the domain spans a subspace of rank `R` with `0 < R < N`, and let `x l` be linearly
independent vectors of `approxModule S₀ L c Q` realizing its successive minima over `K`. Then for
some `k` with `R ≤ k < N` there are a system `c' ∈ 𝒞 (N - k)` and triangular corrections `y` of
`x` whose first `k` vectors span a subspace containing the domain, such that the Plücker vector of
every `(N - k)`-subfamily of `y` meeting the first `k` vectors lies in
`approxDomain S₀ (fun v ↦ wedgeForms (L v) (N - k)) c' Q`. -/
theorem exists_finset_forall_plucker_mem_approxDomain [LinearOrder ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {ε : ℝ} (hε : 0 < ε)
    (hc : approxWeight S₀ c ≤ -ε) :
    ∃ (Q₀ : ℝ) (𝒞 : (p : ℕ) → Finset (AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ)),
      (∀ p, ∀ c' ∈ 𝒞 p, approxWeight S₀ c' ≤ -ε / (4 * (Fintype.card ι : ℝ) ^ 2)) ∧
      ∀ {Q : ℝ} {x : Fin (Fintype.card ι) → ι → K}, Q₀ ≤ Q →
        0 < finrank K (approxSpan S₀ L c Q) →
        finrank K (approxSpan S₀ L c Q) < Fintype.card ι → LinearIndependent K x →
        (∀ l, x l ∈ approxModule S₀ L c Q) →
        (∀ l : Fin (Fintype.card ι), (fun j ↦ mixedEmbedding K (x l j)) ∈
          (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) →
        ∃ k, finrank K (approxSpan S₀ L c Q) ≤ k ∧ k < Fintype.card ι ∧
          ∃ c' ∈ 𝒞 (Fintype.card ι - k), ∃ y : Fin (Fintype.card ι) → ι → K,
            (∀ j, y j - x j ∈ Submodule.span K (x '' Set.Iio j)) ∧
            approxSpan S₀ L c Q ≤ Submodule.span K (y '' {j | (j : ℕ) < k}) ∧
            ∀ J : Set.powersetCard (Fin (Fintype.card ι)) (Fintype.card ι - k),
              (∃ j ∈ J, (j : ℕ) < k) →
              plucker (y ∘ ofFinEmbEquiv.symm J) ∈
                approxDomain S₀ (fun v ↦ wedgeForms (L v) (Fintype.card ι - k)) c' Q := by
  classical
  set N := Fintype.card ι
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ⟨0, fun _ ↦ ∅, by simp, fun _ _ hRN ↦ absurd hRN (by omega)⟩
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC, hW⟩ := exists_jump_plucker_mem_approxDomain (K := K) (ι := ι)
  -- The mesh, chosen so that rounding costs at most `ε / (4 N²)` of weight, and the finite grid
  -- of rounded logarithms in `[-B, B]`.
  set γ : ℝ := ε / (4 * N ^ 2 * (finrank ℚ K * 2 ^ N * (N + 4))) with hγ_def
  have hγ : 0 < γ := by positivity
  have hγε : finrank ℚ K * 2 ^ N * (N + 4) * γ = ε / (4 * N ^ 2) := by
    rw [hγ_def]
    field_simp
  obtain ⟨G, -, hG⟩ := exists_finset_forall_exists_le_lt_add (κ := Fin N) hγ
    (N * (approxAbsWeight S₀ c + 1) / finrank ℚ K)
  let lift (z : Fin N → ℝ) (l : ℕ) : ℝ := if h : l < N then z ⟨l, h⟩ else 0
  let 𝒞 (p : ℕ) := ((G ×ˢ (univ : Finset (InfinitePlace K → Fin N ≃ ι))).image fun z ↦
    gridExponent c p (N - p) z.2 (lift z.1) (2 * γ)).filter
      (approxWeight S₀ · ≤ -ε / (4 * N ^ 2))
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 <| (eventually_abs_logb_le hLinf hLfin c C hγ).and
    (eventually_approxWeight_wedgeExponent_le hLinf hLfin C hε)
  refine ⟨Q₀, 𝒞, fun p c' hc' ↦ (mem_filter.1 hc').2,
    fun {Q x} hQ hR hRN hx hxΛ hxB ↦ ?_⟩
  obtain ⟨⟨hQ1, hCγ, hB⟩, hmargin⟩ := hQ₀ Q hQ
  have hμ (l : ℕ) (hl : l < N) := successiveMinimum_approx_pos hLinf hLfin c
    (zero_lt_one.trans hQ1) hl
  obtain ⟨k, hRk, hkN, hjump, y, σ, hspan, hV, hmem⟩ := hW hLinf hLfin c hQ1 hR hRN hx hxΛ hxB
  -- Round the base-`Q` logarithms of the minima.
  obtain ⟨z, hzG, hz⟩ := hG _ fun l ↦ hB l l.isLt
  have ha (l : ℕ) (hl : l < N) : Real.logb Q ((approxModule S₀ L c Q).successiveMinimum
      (approxBody L c Q) l) ≤ lift z l ∧ lift z l < Real.logb Q
        ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l) + γ := by
    simpa [lift, hl] using hz ⟨l, hl⟩
  have hkp : k + (N - k) = N := by omega
  have hτ (w : InfinitePlace K) : (fun w' : InfinitePlace K ↦ σ w'.val) w = σ w.val := rfl
  refine ⟨k, hRk, hkN, gridExponent c (N - k) k (fun w ↦ σ w.val) (lift z) (2 * γ),
    mem_filter.2 ⟨mem_image.2 ⟨(z, fun w ↦ σ w.val), mem_product.2 ⟨hzG, mem_univ _⟩, ?_⟩, ?_⟩,
    y, hspan, hV, fun J hJ ↦ approxDomain_mono hQ1.le (fun w T ↦
      (wedgeExponent_le_gridExponent_and_le hC hCγ hμ ha (by omega) hkp hτ w T).1)
      (fun v _ T ↦ by rw [wedgeExponent_of_isNonarchimedean v.add_le,
        gridExponent_of_isNonarchimedean v.add_le]) (hmem J hJ)⟩
  · rw [show N - (N - k) = k by omega]
  · -- The wedge weight is at most `-ε / (2 N²)`, and rounding costs at most `ε / (4 N²)`.
    refine (approxWeight_gridExponent_le hC hCγ hμ ha (by omega) hkp hτ hγε.le).trans
      (le_of_le_of_eq (add_le_add (hmargin c hc (by omega) hkp σ hjump) le_rfl) ?_)
    simp only [N]
    field_simp
    ring

/-- **Domains above a level are recovered from hyperplanes of finitely many wedge systems**
(Bombieri–Gubler 7.5.30–7.5.33; Evertse 1996, Lemma 18). Let the forms `L` be linearly
independent at the infinite places and at `S₀`, and let `approxWeight S₀ c < 0`. There are a level
`Q₀` and, for each exterior degree `p`, a finite set `𝒞 p` of exponent systems of negative weight
for the `p`-th wedge forms, with the following property. At every level `Q ≥ Q₀` either the domain
of `c` spans `⊥`, or for some `0 < p < card ι` and `c' ∈ 𝒞 p` the domain of `c'` at `Q` spans a
hyperplane `U` of the space of Plücker coordinates and the domain of `c` at `Q` lies in
`recoverSpan p U`. That subspace is proper, by `TauCeti.recoverSpan_eq_top_iff`. -/
theorem exists_finset_forall_approxSpan_eq_bot_or_le_recoverSpan [LinearOrder ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (hc : approxWeight S₀ c < 0) :
    ∃ (Q₀ : ℝ) (𝒞 : (p : ℕ) → Finset (AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ)),
      (∀ p, ∀ c' ∈ 𝒞 p, approxWeight S₀ c' < 0) ∧
      ∀ Q, Q₀ ≤ Q → approxSpan S₀ L c Q = ⊥ ∨
        ∃ p, 0 < p ∧ p < Fintype.card ι ∧ ∃ c' ∈ 𝒞 p,
          finrank K (approxSpan S₀ (fun v ↦ wedgeForms (L v) p) c' Q) + 1 =
            (Fintype.card ι).choose p ∧
          approxSpan S₀ L c Q ≤
            recoverSpan p (approxSpan S₀ (fun v ↦ wedgeForms (L v) p) c' Q) := by
  classical
  set N := Fintype.card ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun _ ↦ ∅, by simp, fun _ _ ↦ Or.inl (Subsingleton.elim _ _)⟩
  have hε : 0 < -approxWeight S₀ c := neg_pos.2 hc
  obtain ⟨Q₁, 𝒞, h𝒞, hgrid⟩ :=
    exists_finset_forall_plucker_mem_approxDomain hLinf hLfin hε (neg_neg _).ge
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have h𝒞neg (p : ℕ) (c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ) (hc' : c' ∈ 𝒞 p) :
      approxWeight S₀ c' < 0 :=
    (h𝒞 p c' hc').trans_lt
      (div_neg_of_neg_of_pos (neg_lt_zero.2 hε) (mul_pos four_pos (pow_pos hN 2)))
  -- Above a level, the domain of `c` and the domains of the finitely many wedge systems in
  -- degrees below `N` all span proper subspaces.
  have hwedge : ∀ᶠ Q in atTop, ∀ p ∈ Finset.range N, ∀ c' ∈ 𝒞 p,
      approxSpan S₀ (fun v ↦ wedgeForms (L v) p) c' Q ≠ ⊤ :=
    (eventually_all_finset _).2 fun p _ ↦ (eventually_all_finset _).2 fun c' hc' ↦
      eventually_approxSpan_ne_top (L := fun v ↦ wedgeForms (L v) p)
        (fun v ↦ linearIndependent_wedgeForms (hLinf v) p)
        (fun v hv ↦ linearIndependent_wedgeForms (hLfin v hv) p) (h𝒞neg p c' hc')
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop Q₁).and
    ((eventually_gt_atTop 0).and ((eventually_approxSpan_ne_top hLinf hLfin hc).and hwedge)))
  refine ⟨Q₀, 𝒞, h𝒞neg, fun Q hQ ↦ ?_⟩
  obtain ⟨hQ₁, hQ0, hne, hne'⟩ := hQ₀ Q hQ
  rcases Nat.eq_zero_or_pos (finrank K (approxSpan S₀ L c Q)) with hR | hR
  · exact Or.inl (Submodule.finrank_eq_zero.1 hR)
  have hRN : finrank K (approxSpan S₀ L c Q) < N := by
    simpa [N] using Submodule.finrank_lt hne
  obtain ⟨x, hx, hxm⟩ :=
    exists_linearIndependent_mem_smul_successiveMinimum_approx hLinf hLfin c hQ0
  obtain ⟨k, hRk, hkN, c', hc', y, hspan, hV, hmem⟩ :=
    hgrid hQ₁ hR hRN hx (fun l ↦ (hxm l).1) fun l ↦ (hxm l).2
  have hkp : k + (N - k) = N := by omega
  have hy : LinearIndependent K y :=
    hx.of_eq_add_mem_span_image_Iio fun j ↦ ⟨y j - x j, hspan j, by abel⟩
  -- The domain of `c'` spans a proper subspace containing the wedges, so it is their span.
  have hU := approxSpan_eq_wedgeSpan_of_forall_plucker_mem hkp hy hmem
    (hne' _ (Finset.mem_range.2 (by omega)) c' hc')
  refine Or.inr ⟨N - k, by omega, by omega, c', hc', ?_, ?_⟩
  · rw [hU]
    exact finrank_wedgeSpan_add_one hy hkp
  · rwa [hU, recoverSpan_wedgeSpan hy hkp]

end TauCeti.NumberField
