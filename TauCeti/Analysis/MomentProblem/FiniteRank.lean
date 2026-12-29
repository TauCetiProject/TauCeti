/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.RingTheory.MvPolynomial.HankelRank
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.MvPolynomial.Lift
import TauCeti.Analysis.MomentProblem.SupportFromMoments
import TauCeti.RingTheory.TraceFunctional.FiniteRank
import TauCeti.RingTheory.TraceFunctional.SquareNonneg

/-!
# Positive functionals of finite rank on polynomials

Let `L` be a linear functional on the real polynomials in finitely many variables `ι` with
`L (p ^ 2) ≥ 0` for every `p`, and suppose that its Hankel ranks `TauCeti.hankelRank L n` are equal
to `r` for all large `n`. Then `L` has exactly one representing measure, and this measure is a
combination with positive weights of `r` point masses. Its atoms are the common zeros of the
polynomials `p` with `L (p ^ 2) = 0`.

## Main results

* `TauCeti.exists_finset_eq_sum_eval_of_eventually_hankelRank_eq`: `L` is a positive combination of
  the evaluations at `r` points.
* `TauCeti.exists_finset_forall_measure_iff_eq_sum_dirac_of_eventually_hankelRank_eq`: `L` is
  represented by exactly one measure, a positive combination of `r` point masses.

## References

The statement follows Schmüdgen. The proof, through the real ideal of the polynomials `p` with
`L (p ^ 2) = 0`, follows Laurent.

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Theorem 17.29 (p. 433).
* M. Laurent, *Revisiting two theorems of Curto and Fialkow on moment matrices*, Proc. Amer. Math.
  Soc. 133 (2005), 2965–2976, Theorem 1.2, Section 2.2 and Note added in proof (p. 2974).
-/

public section

open Filter MeasureTheory MvPolynomial

namespace TauCeti

variable {ι : Type*} [Finite ι]

/-- A functional `L` nonnegative on squares whose Hankel ranks are eventually `r` is a combination
with positive weights of the evaluations at `r` points of `ℝ^ι`. These points are the common zeros
of the polynomials `p` with `L (p ^ 2) = 0`. -/
theorem exists_finset_eq_sum_eval_of_eventually_hankelRank_eq (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ p, 0 ≤ L (p ^ 2)) {r : ℕ} (hr : ∀ᶠ n in atTop, hankelRank L n = r) :
    ∃ s : Finset (ι → ℝ), ∃ w : (ι → ℝ) → ℝ, s.card = r ∧ (∀ x ∈ s, 0 < w x) ∧
      (s : Set (ι → ℝ)) = {x | ∀ p, L (p ^ 2) = 0 → eval x p = 0} ∧
      ∀ p, L p = ∑ x ∈ s, w x * eval x p := by
  obtain ⟨_, rfl⟩ := (eventually_hankelRank_eq_iff hL).1 hr
  obtain ⟨s, w, hcard, hw, hs, hLs⟩ := L.exists_finset_algHom_eq_sum hL
  -- the characters of the polynomial ring are the evaluations at points
  let e := aevalEquiv ι ℝ ℝ
  refine ⟨s.map e.symm.toEmbedding, w ∘ e, by rw [Finset.card_map, hcard], ?_, ?_, fun p ↦ ?_⟩
  · simpa using fun x ↦ hw (e x)
  · ext x
    rw [Finset.mem_coe, Finset.mem_map_equiv]
    simpa [LinearMap.mem_traceRadical_iff_map_sq_eq_zero hL, e, aeval_eq_eval] using
      Set.ext_iff.1 hs (e x)
  · rw [hLs, Finset.sum_map]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have h : eval (e.symm χ) p = χ p := by
      rw [← aeval_eq_eval, ← aevalEquiv_apply, Equiv.apply_symm_apply]
    simp [h]

/-- **Positive functionals of finite rank** (Schmüdgen, Theorem 17.29). If `L (p ^ 2) ≥ 0` for every
`p` and the Hankel ranks of `L` are eventually `r`, then exactly one measure on `ℝ^ι` represents
`L`. It is a combination with positive weights of `r` point masses, at the common zeros of the
polynomials `p` with `L (p ^ 2) = 0`. -/
theorem exists_finset_forall_measure_iff_eq_sum_dirac_of_eventually_hankelRank_eq
    (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (hL : ∀ p, 0 ≤ L (p ^ 2)) {r : ℕ}
    (hr : ∀ᶠ n in atTop, hankelRank L n = r) :
    ∃ s : Finset (ι → ℝ), ∃ w : (ι → ℝ) → ℝ, s.card = r ∧ (∀ x ∈ s, 0 < w x) ∧
      (s : Set (ι → ℝ)) = {x | ∀ p, L (p ^ 2) = 0 → eval x p = 0} ∧
      ∀ μ : Measure (ι → ℝ),
        (∀ p : MvPolynomial ι ℝ, Integrable (fun x ↦ eval x p) μ ∧ ∫ x, eval x p ∂μ = L p) ↔
          μ = ∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x := by
  obtain ⟨s, w, hcard, hw, hs, hLs⟩ :=
    exists_finset_eq_sum_eval_of_eventually_hankelRank_eq L hL hr
  refine ⟨s, w, hcard, hw, hs, fun μ ↦ ?_⟩
  set ν : Measure (ι → ℝ) := ∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x
  have hint (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
      Integrable (fun y ↦ eval y p) (ENNReal.ofReal (w x) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hν (p : MvPolynomial ι ℝ) :
      Integrable (fun x ↦ eval x p) ν ∧ ∫ x, eval x p ∂ν = L p := by
    refine ⟨integrable_finsetSum_measure.2 fun x _ ↦ hint p x, ?_⟩
    rw [integral_finsetSum_measure fun x _ ↦ hint p x, hLs]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw x hx).le, smul_eq_mul]
  refine ⟨fun hμ ↦ ?_, fun h ↦ h ▸ hν⟩
  have : IsFiniteMeasure ν :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1 (by simpa using (hν 1).1)
  refine (Measure.ext_of_forall_integral_eval_eq_of_support s.finite_toSet.isCompact ?_
    (fun p ↦ (hμ p).1) fun p ↦ (hν p).2.trans (hμ p).2.symm).symm
  simp +contextual [ν]

end TauCeti
