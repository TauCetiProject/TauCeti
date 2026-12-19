/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Polynomial.Height

/-!
# Short integer vectors along polynomial paths

For each nonzero rational subspace, its height must reach a fixed lower
bound somewhere on the interval. This excludes uniformly short vectors
except on a prescribed small fraction of the interval.

The assertion also applies to paths through the identity, where the
integer minors give the required lower bound in every dimension.

The threshold `α` is existential. The explicit power law remains open here.
The argument follows Kleinbock and Margulis, *Flows on homogeneous spaces and Diophantine
approximation on manifolds* (1998), Theorems 4.1 and 5.2.
-/

public section

open Set MeasureTheory Polynomial
open scoped ENNReal

namespace TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {ε δ ρ : ℝ}

/-- Suppose `F` agrees with the height under `T` on the nonzero rational subspaces
at a marked time `t` with thresholds `δ ≤ ρ ≤ 1`. Then every nonzero integer vector
`x` satisfies `δ / (Fintype.card ι + 1) ≤ ‖T x‖`. -/
theorem le_norm_of_isMarked (hδρ : δ ≤ ρ) (hρ : ρ ≤ 1)
    {F : Submodule ℝ (ι → ℝ) → ℝ → ℝ} {t : ℝ}
    (h : TauCeti.IsMarked (rationalSubspaces ι) F δ ρ t)
    (he : ∀ W ∈ rationalSubspaces ι, F W t = rationalSubspaceHeight T W)
    {x : ι → ℝ} (hx : IsIntegralVector x) (hne : x ≠ 0) :
    δ / (Fintype.card ι + 1 : ℝ) ≤ ‖T x‖ := by
  by_contra! hsmall
  have hm := (lt_div_iff₀ (by positivity)).mp hsmall
  have hh : ‖T x‖ < δ :=
    lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) (by simp)) hm
  have hxW := (IsIntegralFrame.singleton hx hne).mem_rationalSubspaces
  have hs : F (ℝ ∙ x) t < δ := by
    rw [he _ hxW]
    exact (rationalSubspaceHeight_span_singleton_le T hx).trans_lt hh
  refine hs.not_ge (h.le_of_sup hδρ hxW ?_)
  intro W hW hF hn
  have hu := sup_span_singleton_mem_rationalSubspaces hW hx hn
  refine ⟨hu, ?_⟩
  rw [he _ hu]
  apply (rationalSubspaceHeight_sup_span_singleton_le T hW hx hn).trans_lt
  apply lt_of_le_of_lt _ hm
  rw [mul_comm ‖T x‖ (Fintype.card ι + 1 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [← he _ hW]; exact hF.2.trans hρ)

/-- For fixed dimension, degree bound `d`, `ε > 0` and `ρ > 0`, there is a threshold `α > 0`.
Suppose each nonzero rational subspace reaches height at least `ρ` along the polynomial
path `Q` at some time in `[a, b]`. This time can depend on the subspace. The times in
`[a, b]` when some nonzero integer vector `x` satisfies `‖Q t x‖ < α` have measure at
most `ε * (b - a)` on each nonempty interval. -/
theorem exists_volume_norm_lt_le_of_rationalSubspaceHeight (ι : Type*) [Fintype ι] [LinearOrder ι]
    (d : ℕ)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ ∀ (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) → ∀ {a b : ℝ},
      (∀ W ∈ rationalSubspaces ι, ∃ t ∈ Icc a b, ρ ≤ rationalSubspaceHeight (Q t) W) →
      volume {t ∈ Icc a b | ∃ x : ι → ℝ, IsIntegralVector x ∧ x ≠ 0 ∧ ‖Q t x‖ < α} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, hh⟩ :=
    (uniformSublevelBounds_isPolynomialNorm (Fintype.card ι * d)).exists_unmarked_bound
      (Fintype.card ι) hε (lt_min hρ zero_lt_one)
  have hd := hδ.1
  refine ⟨δ / (Fintype.card ι + 1 : ℝ), by positivity, ?_⟩
  intro Q hQ a b hreach
  by_cases hab : a < b
  · let F := fun W t ↦ rationalSubspaceHeight (Q t) W
    have hreach' : ∀ W ∈ rationalSubspaces ι, ∃ t ∈ Icc a b, min ρ 1 ≤ F W t := by
      intro W hW
      obtain ⟨t, ht, hbig⟩ := hreach W hW
      exact ⟨t, ht, (min_le_left _ _).trans hbig⟩
    apply (measure_mono _).trans (hh (rationalSubspaces ι) F chainHeight_rationalSubspaces_le
      (fun _ hW ↦ isPolynomialNorm_rationalSubspaceHeight hQ hW) hab hreach')
    rintro t ⟨ht, x, hx, hne, hs⟩
    exact ⟨ht, fun hm ↦ hs.not_ge (le_norm_of_isMarked (T := Q t) hδ.2.le (min_le_right _ _)
      hm (fun _ _ ↦ rfl) hx hne)⟩
  refine (measure_mono (t := Icc a b) ?_).trans ?_
  · exact fun _ ht ↦ ht.1
  rw [Real.volume_Icc, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt hab))]
  exact bot_le

/-- For every `ε > 0` there is an `α > 0` for all polynomial paths `Q` of degree at most `d`
that pass through the identity in `[a, b]`. The times in this interval when some nonzero
integer vector `x` satisfies `‖Q t x‖ < α` have measure at most `ε * (b - a)`. -/
theorem exists_volume_norm_lt_le_of_eq_id (ι : Type*) [Fintype ι] (d : ℕ) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) → ∀ {a b : ℝ},
      (∃ t ∈ Icc a b, Q t = LinearMap.id) →
      volume {t ∈ Icc a b | ∃ x : ι → ℝ, IsIntegralVector x ∧ x ≠ 0 ∧ ‖Q t x‖ < α} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨α, hα, hh⟩ :=
    exists_volume_norm_lt_le_of_rationalSubspaceHeight ι d hε zero_lt_one
  refine ⟨α, hα, ?_⟩
  rintro Q hQ a b ⟨t, ht, he⟩
  apply hh Q hQ
  intro W hW
  exact ⟨t, ht, by rw [he]; exact one_le_rationalSubspaceHeight_id hW⟩

end TauCeti.Polynomial
