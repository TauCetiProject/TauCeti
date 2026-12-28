/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Geronimus
import TauCeti.Analysis.Complex.Pick.Blaschke
import TauCeti.Analysis.Complex.Pick.Existence
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Uniqueness

/-!
# Verblunsky's theorem

The Verblunsky coefficients parametrize the probability measures on the unit circle. Every sequence
in the open unit disc is the sequence of Verblunsky coefficients of a nontrivial probability
measure, and that measure is unique. The probability measures carried by exactly `N + 1` points
correspond in the same way to the finite sequences `α₀, ..., α_N` with `|αₙ| < 1` for `n < N` and
`|α_N| = 1`.

Existence comes from Schur's theorem that every such sequence is the sequence of Schur parameters
of a Schur function `f`. By the Herglotz representation `f` is the Schur function of a probability
measure, whose Verblunsky coefficients are the given ones by Geronimus' theorem. Uniqueness is in
`TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Uniqueness`.

The measures carried by finitely many points are also those whose Schur function is a finite
Blaschke product, of degree one less than the number of points.

## Main statements

* `TauCeti.exists_verblunsky_eq`: **Verblunsky's theorem, existence**, every sequence in the open
  unit disc is the sequence of Verblunsky coefficients of a nontrivial probability measure.
* `TauCeti.existsUnique_verblunsky_eq`: that measure is unique among all probability measures.
* `TauCeti.existsUnique_verblunsky_finite`: **the finite Verblunsky theorem**, for `|αₙ| < 1` for
  `n < N` and `|α_N| = 1` there is exactly one probability measure carried by `N + 1` points with
  these first coefficients.
* `TauCeti.isFiniteBlaschkeProduct_measureSchur_iff`: the Schur function of a probability measure is
  a finite Blaschke product of degree `N` if and only if the measure is carried by `N + 1` points
  and by no fewer.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), (2.9) and Theorem 2.3 in §2, and
  §3, of the preprint arXiv:math/0502485v1.
* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions: From Euler's Point of View*,
  Encyclopedia of Mathematics and its Applications 122, Cambridge University Press, 2008,
  Theorem 8.34, p. 344.
-/

public section

open MeasureTheory MeasureTheory.Measure Metric

namespace TauCeti

/-- Every Schur sequence `γ` gives the Verblunsky coefficients of a probability measure, up to the
first term of modulus one. -/
private theorem exists_verblunsky_eq_of_isSchurSequence {γ : ℕ → ℂ} (hγ : IsSchurSequence γ) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ∀ n, (∀ j < n, ‖γ j‖ < 1) → verblunsky μ n = γ n := by
  obtain ⟨f, hf, rfl⟩ := hγ.exists_isSchurFunction_schurParam_eq
  obtain ⟨μ, hμ, hμf⟩ := hf.exists_isProbabilityMeasure_eqOn_measureSchur
  have hparam : schurParam (measureSchur μ) = schurParam f :=
    schurParam_congr (hμf.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos))
  refine ⟨μ, hμ, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [← hparam, schurParam_measureSchur_of_forall_norm_lt_one fun j hj ↦ ?_]
    rw [ih j hj fun i hi ↦ hn i (hi.trans hj)]
    exact hn j hj

/-- **Verblunsky's theorem, existence.** Every sequence in the open unit disc is the sequence of
Verblunsky coefficients of a nontrivial probability measure on the unit circle. -/
theorem exists_verblunsky_eq {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ < 1) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ IsNontrivial μ ∧ verblunsky μ = α := by
  obtain ⟨μ, hμ, h⟩ := exists_verblunsky_eq_of_isSchurSequence (isSchurSequence_iff.2 (.inl hα))
  have heq : verblunsky μ = α := funext fun n ↦ h n fun j _ ↦ hα j
  exact ⟨μ, hμ, isNontrivial_iff_forall_norm_verblunsky_lt_one.2 (heq ▸ hα), heq⟩

/-- **Verblunsky's theorem.** Every sequence in the open unit disc is the sequence of Verblunsky
coefficients of exactly one probability measure on the unit circle. By
`TauCeti.isNontrivial_iff_forall_norm_verblunsky_lt_one` the measure is nontrivial. -/
theorem existsUnique_verblunsky_eq {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ < 1) :
    ∃! μ : Measure Circle, IsProbabilityMeasure μ ∧ verblunsky μ = α := by
  obtain ⟨μ, hμ, -, h⟩ := exists_verblunsky_eq hα
  exact ⟨μ, ⟨hμ, h⟩, fun ν ⟨hν, h'⟩ ↦ eq_of_verblunsky_eq (by simp) (h'.trans h.symm)⟩

/-- **Verblunsky's theorem for finitely many points.** For `α₀, ..., α_{N-1}` in the open unit disc
and `|α_N| = 1` there is exactly one probability measure carried by `N + 1` points whose first
Verblunsky coefficients are `α₀, ..., α_N`. -/
theorem existsUnique_verblunsky_finite {N : ℕ} {α : ℕ → ℂ} (hα : ∀ n < N, ‖α n‖ < 1)
    (hN : ‖α N‖ = 1) :
    ∃! μ : Measure Circle, IsProbabilityMeasure μ ∧
      (∃ s : Finset Circle, s.card = N + 1 ∧ μ (↑s)ᶜ = 0) ∧ ∀ n ≤ N, verblunsky μ n = α n := by
  -- Continue `α₀, ..., α_N` by `0` to a Schur sequence.
  obtain ⟨μ, hμ, h⟩ := exists_verblunsky_eq_of_isSchurSequence
    (γ := fun n ↦ if n ≤ N then α n else 0) <| isSchurSequence_iff.2 <| .inr
      ⟨N, fun n hn ↦ by simpa [hn.le] using hα n hn, by simpa using hN,
        fun n hn ↦ by simp [hn.not_ge]⟩
  replace h : ∀ n ≤ N, verblunsky μ n = α n := fun n hn ↦ by
    simpa [hn] using h n fun j hj ↦ by simpa [(hj.trans_le hn).le] using hα j (hj.trans_le hn)
  have hs := (forall_norm_verblunsky_lt_one_and_norm_eq_one_iff (μ := μ) (N := N)).1
    ⟨fun n hn ↦ by rw [h n hn.le]; exact hα n hn, by rw [h N le_rfl, hN]⟩
  refine ⟨μ, ⟨hμ, hs.1, h⟩, fun ν ⟨hν, _, h'⟩ ↦ ?_⟩
  refine eq_of_forall_verblunsky_eq (by simp) fun n hn ↦ ?_
  have hnN : n ≤ N := by
    by_contra! hlt
    exact (hn N hlt).ne (by rw [h' N le_rfl, hN])
  rw [h' n hnN, h n hnN]

/-- The Schur function of a probability measure is a finite Blaschke product of degree `N` if and
only if the measure is carried by `N + 1` points and by no fewer. -/
theorem isFiniteBlaschkeProduct_measureSchur_iff {μ : Measure Circle} [IsProbabilityMeasure μ]
    {N : ℕ} : IsFiniteBlaschkeProduct (measureSchur μ) N ↔
      (∃ s : Finset Circle, s.card = N + 1 ∧ μ (↑s)ᶜ = 0) ∧
        ∀ t : Finset Circle, μ (↑t)ᶜ = 0 → N + 1 ≤ t.card := by
  rw [(isSchurFunction_measureSchur μ).isFiniteBlaschkeProduct_iff_schurParam,
    ← forall_norm_verblunsky_lt_one_and_norm_eq_one_iff, and_comm]
  have key : (∀ n < N, ‖schurParam (measureSchur μ) n‖ < 1) ↔ ∀ n < N, ‖verblunsky μ n‖ < 1 := by
    refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
    · induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rw [← schurParam_measureSchur_of_forall_norm_lt_one fun j hj ↦ ih j hj (hj.trans hn)]
        exact h n hn
    · rw [schurParam_measureSchur_of_forall_norm_lt_one fun j hj ↦ h j (hj.trans hn)]
      exact h n hn
  rw [key]
  exact and_congr_right fun h ↦ by rw [schurParam_measureSchur_of_forall_norm_lt_one h]

end TauCeti
