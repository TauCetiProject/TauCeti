/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Basic
import Mathlib.Analysis.Normed.Module.Completion

/-!
# The Saks–Henstock lemma

Let `f : ℝ → E` have Henstock–Kurzweil integrals `F x = ∫_a^x f` for every `x ∈ [a, b]`, with
`a < b`. The Saks–Henstock lemma controls the Riemann sums of `f` over tagged prepartitions of
`(a, b]`, not only over tagged partitions: for every `ε > 0` there is a gauge `r` such that for
every Henstock tagged prepartition `π` subordinate to `r`, with intervals `Jⱼ = (cⱼ, dⱼ]` and tags
`tⱼ`,

* `‖∑ⱼ ((dⱼ - cⱼ) • f(tⱼ) - (F(dⱼ) - F(cⱼ)))‖ ≤ ε` (the weak form,
  `TauCeti.BoxIntegral.norm_sum_sub_le_of_hasHenstockIntervalIntegral`);
* for real `f`, `∑ⱼ |f(tⱼ) (dⱼ - cⱼ) - (F(dⱼ) - F(cⱼ))| ≤ ε` (the strong form,
  `TauCeti.BoxIntegral.sum_abs_sub_le_of_hasHenstockIntervalIntegral`).

The normed space `E` need not be complete. The estimates say that the Riemann sums of a
Henstock–Kurzweil integrable function are close to the increments of its primitive uniformly over
all fine tagged families of intervals, not only over partitions of `[a, b]`. They are used to show
that the primitive is differentiable almost everywhere with derivative `f`, and that a
Henstock–Kurzweil integrable function whose primitive has bounded variation is Lebesgue
integrable.

## References

* V. I. Bogachev, *Measure Theory*, vol. I, Springer, 2007, Lemma 5.7.9, p. 357.
* R. M. Dudley and R. Norvaiša, *Concrete Functional Calculus*, Springer, 2011, Lemma 2.59,
  p. 60.
-/

public section

open Set BoxIntegral

namespace TauCeti.BoxIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f F : ℝ → E} {a b : ℝ}

/-- The weak form of the Saks–Henstock lemma in a complete space: Mathlib's estimate
`BoxIntegral.Integrable.dist_integralSum_sum_integral_le_of_memBaseSet`, with the box integral
over each subbox `(c, d]` identified with `F(d) - F(c)`. -/
private theorem norm_sum_sub_le_of_completeSpace [CompleteSpace E] (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (F (J.upper 0) - F (J.lower 0)))‖ ≤ ε := by
  have h := ((hasHenstockIntervalIntegral_iff_of_lt hab).1 (hF b ⟨hab.le, le_rfl⟩)).integrable
  refine ⟨h.convergenceR ε 0, fun π hH hr => ?_⟩
  have hle := h.dist_integralSum_sum_integral_le_of_memBaseSet hε
    ⟨hr, fun _ => hH, fun h => (Bool.false_ne_true h).elim,
      fun h => (Bool.false_ne_true h).elim⟩
  rw [dist_eq_norm, integralSum, ← Finset.sum_sub_distrib] at hle
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)) hle
  rw [BoxAdditiveMap.volume_apply, Fin.prod_univ_one,
    (hasIntegral_of_le_intervalBox hab hF (π.le_of_mem hJ)).integral_eq]

/-- **The Saks–Henstock lemma, weak form.** If `F x` is the integral of `f` on `[a, x]` for every
`x ∈ [a, b]`, `a < b`, then for every `ε > 0` there is a gauge such that every Henstock tagged
prepartition subordinate to it satisfies `‖∑ⱼ ((dⱼ - cⱼ) • f(tⱼ) - (F(dⱼ) - F(cⱼ)))‖ ≤ ε`, the
sum over its intervals `Jⱼ = (cⱼ, dⱼ]` with tags `tⱼ`. -/
theorem norm_sum_sub_le_of_hasHenstockIntervalIntegral (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ‖∑ J ∈ π.boxes, ((J.upper 0 - J.lower 0) • f (π.tag J 0) -
          (F (J.upper 0) - F (J.lower 0)))‖ ≤ ε := by
  -- apply the complete case in the completion of `E`, an isometric copy of `E`
  let e := UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := E)
  obtain ⟨r, hr⟩ := norm_sum_sub_le_of_completeSpace (f := fun t ↦ e (f t))
    (F := fun x ↦ e (F x)) hab (fun x hx ↦ e.hasHenstockIntervalIntegral_comp_iff.2 (hF x hx)) hε
  refine ⟨r, fun π hH hs => ?_⟩
  rw [← e.norm_map]
  simpa only [map_sum, map_sub, map_smul] using hr π hH hs

/-- **The Saks–Henstock lemma.** If `F x` is the integral of `f : ℝ → ℝ` on `[a, x]` for every
`x ∈ [a, b]`, `a < b`, then for every `ε > 0` there is a gauge such that every Henstock tagged
prepartition subordinate to it satisfies `∑ⱼ |f(tⱼ) (dⱼ - cⱼ) - (F(dⱼ) - F(cⱼ))| ≤ ε`, the sum
over its intervals `Jⱼ = (cⱼ, dⱼ]` with tags `tⱼ`. -/
theorem sum_abs_sub_le_of_hasHenstockIntervalIntegral {f F : ℝ → ℝ} (hab : a < b)
    (hF : ∀ x ∈ Icc a b, HasHenstockIntervalIntegral f a x (F x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition (intervalBox a b hab),
      π.IsHenstock → π.IsSubordinate r →
        ∑ J ∈ π.boxes, |f (π.tag J 0) * (J.upper 0 - J.lower 0) -
          (F (J.upper 0) - F (J.lower 0))| ≤ ε := by
  obtain ⟨r, hr⟩ := norm_sum_sub_le_of_hasHenstockIntervalIntegral hab hF (half_pos hε)
  refine ⟨r, fun π hH hs => ?_⟩
  set t : Box (Fin 1) → ℝ := fun J =>
    f (π.tag J 0) * (J.upper 0 - J.lower 0) - (F (J.upper 0) - F (J.lower 0))
  -- The weak form on the intervals where the term is nonnegative, and on the others.
  have hsum (p : Box (Fin 1) → Prop) [DecidablePred p] :
      |∑ J ∈ π.boxes with p J, t J| ≤ ε / 2 := by
    have := hr (π.filter p) (fun J hJ => hH J (π.mem_filter.1 hJ).1)
      (fun J hJ => hs J (π.mem_filter.1 hJ).1)
    rw [Real.norm_eq_abs] at this
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr ?_ fun J _ => ?_)) this
    · ext J
      simp [TaggedPrepartition.mem_filter]
    · simp only [t, smul_eq_mul, TaggedPrepartition.filter_tag, mul_comm]
  rw [← Finset.sum_filter_add_sum_filter_not π.boxes fun J => 0 ≤ t J]
  have h₁ : ∑ J ∈ π.boxes with 0 ≤ t J, |t J| = ∑ J ∈ π.boxes with 0 ≤ t J, t J :=
    Finset.sum_congr rfl fun J hJ => abs_of_nonneg (Finset.mem_filter.1 hJ).2
  have h₂ : ∑ J ∈ π.boxes with ¬0 ≤ t J, |t J| = -∑ J ∈ π.boxes with ¬0 ≤ t J, t J := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J hJ => abs_of_neg (not_le.1 (Finset.mem_filter.1 hJ).2)
  rw [h₁, h₂]
  linarith [le_abs_self (∑ J ∈ π.boxes with 0 ≤ t J, t J), hsum fun J => 0 ≤ t J,
    neg_le_abs (∑ J ∈ π.boxes with ¬0 ≤ t J, t J), hsum fun J => ¬0 ≤ t J]

end TauCeti.BoxIntegral
