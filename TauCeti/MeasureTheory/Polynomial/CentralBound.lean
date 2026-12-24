/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.CommutingFamily.Marked
public import TauCeti.NumberTheory.Height.IsHeight.PolynomialPath
public import TauCeti.MeasureTheory.Polynomial.Norm

/-!
# Nondivergence for vectors that commute with every short vector

`exists_volume_central_bound` bounds the measure of times when a short vector commutes
with every vector of bounded length. This estimate controls time in the thin part.

## Implementation notes

At a marked time, a short vector cannot commute with the entire flag.
Inside a flag element every vector does commute with the whole flag.
This gives a lower length bound there. By the determinant estimate,
a bounded set of short vectors then spans each flag element. A vector
that commutes with all those short vectors commutes with the flag.

## References

The choice of heights controls the lengths of vectors that commute with all short vectors.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Submodule MeasureTheory
open scoped ENNReal

namespace TauCeti.Polynomial

open TauCeti.CommutingFamily

variable {ε : ℝ}

/-- The measure of times with an exceptionally short vector commuting
with all the short vectors is small. The first length bound is normalized
to depend on the dimension alone. -/
private theorem exists_normalized_bound (ι : Type*) [Fintype ι] (d : ℕ) (hε : 0 < ε) :
    ∃ α M : ℝ, 0 < α ∧ 0 < M ∧ ∀ (A : CommutingFamily ι) (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ t, Function.Injective (Q t)) → (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) →
      ∀ {a b : ℝ}, a < b →
      (∃ s ∈ Icc a b, ∀ x ∈ A.vectors, x ≠ 0 → (Fintype.card ι + 1 : ℝ) ≤ ‖Q s x‖) →
      volume {t ∈ Icc a b | ∃ x ∈ A.vectors, x ≠ 0 ∧ ‖Q t x‖ < α ∧
        ∀ y ∈ A.vectors, ‖Q t y‖ ≤ M → y ∈ A.centralizer x} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, hu⟩ := (uniformSublevelBounds_isPolynomialNorm
    (Fintype.card ι * d)).exists_unmarked_bound (Fintype.card ι) hε zero_lt_one
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨M, hm, hh⟩ := exists_bound_of_isMarked ι ⟨hδ.1, hδ.2.le⟩
  have hd := hδ.1
  refine ⟨δ / (2 * (Fintype.card ι + 1 : ℝ)), M, by positivity, hm, ?_⟩
  rintro A Q hi hQ a b hab ⟨s, hs, h⟩
  obtain ⟨F, hF⟩ := A.exists_heights (hi s) h
  apply (measure_mono _).trans (hu A.subspaces (fun W t ↦ F W (Q t)) A.chainHeight_subspaces_le
    (fun W hW ↦ (hF W hW).1.isPolynomialNorm hQ) hab (fun W hW ↦ ⟨s, hs, (hF W hW).2⟩))
  rintro t ⟨ht, x, hx, hne, hsmall, hc⟩
  exact ⟨ht, fun hmark ↦ hsmall.not_ge
    (hh A F Q t (hi t) (fun W hW ↦ (hF W hW).1) hmark x hx hne hc)⟩

/-- Let `A` be a commuting family. Let `Q` be a polynomial path of injective linear maps
of degree at most `d`. At some `s ∈ [a, b]`, suppose `r ≤ ‖Q s x‖` for each nonzero
`x ∈ A.vectors`. Consider the times `t` when some nonzero `x ∈ A.vectors` satisfies
`‖Q t x‖ < α` and commutes with all `y ∈ A.vectors` with `‖Q t y‖ ≤ R`. These times
in `[a, b]` have measure at most `ε * (b - a)`. The choice of `α` depends only on
`ι`, `d`, `ε`, `r` and `R`. -/
theorem exists_volume_central_bound (ι : Type*) [Fintype ι] (d : ℕ) {r R : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ (A : CommutingFamily ι) (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      (∀ t, Function.Injective (Q t)) → (∀ x, IsPolynomialPath d (fun t ↦ Q t x)) →
      ∀ {a b : ℝ},
      (∃ s ∈ Icc a b, ∀ x ∈ A.vectors, x ≠ 0 → r ≤ ‖Q s x‖) →
      volume {t ∈ Icc a b | ∃ x ∈ A.vectors, x ≠ 0 ∧ ‖Q t x‖ < α ∧
        ∀ y ∈ A.vectors, ‖Q t y‖ ≤ R → y ∈ A.centralizer x} ≤
        ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨α, M, ha, -, hh⟩ := exists_normalized_bound ι d hε
  let c := max ((Fintype.card ι + 1 : ℝ) / r) (M / R)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨α / c, by positivity, ?_⟩
  rintro A Q hi hQ a b ⟨s, hs, hs'⟩
  by_cases hba : b ≤ a
  · exact (measure_mono (sep_subset (Icc a b) _)).trans (by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hba)]
      exact bot_le)
  have hab := lt_of_not_ge hba
  let P (t : ℝ) := c • Q t
  have hP (t) : Function.Injective (P t) := by
    rw [show P t = c • Q t from rfl, LinearMap.coe_smul]
    exact (smul_right_injective _ hc.ne').comp (hi t)
  have hp (x) : IsPolynomialPath d (fun t ↦ P t x) := by
    simpa only [P, LinearMap.smul_apply, map_smul] using hQ (c • x)
  have he (t x) : ‖P t x‖ = c * ‖Q t x‖ := by
    simp only [P, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
  have hb (x) (hx : x ∈ A.vectors) (hne : x ≠ 0) :
      (Fintype.card ι + 1 : ℝ) ≤ ‖P s x‖ := by
    rw [he]
    exact ((div_le_iff₀ hr).mp (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (hs' x hx hne) hc.le)
  apply (measure_mono _).trans (hh A P hP hp hab ⟨s, hs, hb⟩)
  rintro t ⟨ht, x, hx, hne, hsmall, hcomm⟩
  refine ⟨ht, x, hx, hne, ?_, ?_⟩
  · rw [he, mul_comm]
    exact (lt_div_iff₀ hc).mp hsmall
  intro y hy hsmall'
  rw [he] at hsmall'
  exact hcomm y hy (le_of_mul_le_mul_left
    (hsmall'.trans ((div_le_iff₀ hR).mp (le_max_right _ _))) hc)

end TauCeti.Polynomial
