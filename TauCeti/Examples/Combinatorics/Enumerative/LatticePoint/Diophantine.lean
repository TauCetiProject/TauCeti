/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.CompletelyFundamental
import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Cone
import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Denominator

/-!
# Regression examples: solution monoids and solution cones

The equation `a = b` has the solutions `(a, a)`, among them positive ones, and its solution cone is
the ray through `(1, 1)`, of dimension `2 - 1`. The equation `a + b = 0` has only the zero solution
in natural numbers, so both coordinates vanish on all of its solutions; its solution cone has
dimension `0` rather than `2 - 1`, so the dimension formula needs a positive solution. The
inequality `t ≥ 2 a` becomes the equation `t - 2 a - s = 0` with the slack variable `s`, whose value
at a solution is `t - 2 a`.

The solution `(1, 1)` of `a = b` is completely fundamental, while `(2, 2)` is not, being a proper
multiple of it. The solution `(1, 1, 1)` of `a + b = 2 c` is not a proper multiple of a solution,
yet it is not completely fundamental either: `2 • (1, 1, 1) = (2, 0, 1) + (0, 2, 1)`.

The least denominator of the generating function of the solutions of `a = b` is `1 - x y`. The
equation `b = 0` has the denominator `1 - x`, but no positive solution, so the generating function
of its positive solutions is `0` and has the smaller denominator `1`: the leastness for positive
solutions needs the existence of one.
-/

open Matrix TauCeti

-- The solutions of `a - b = 0` are the vectors `(a, a)`.
example (α : Fin 2 → ℕ) :
    α ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid ↔ α 0 = α 1 := by
  simp [funext_iff, dotProduct, add_neg_eq_zero]

-- The solution cone of `a - b = 0` is the ray through `(1, 1)`.
example (x : Fin 2 → ℝ) :
    x ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone ↔ ∃ c : ℝ, 0 ≤ c ∧ x = c • ![1, 1] := by
  have key : x ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone ↔
      (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ x 0 = x 1 := by
    simp [Pi.le_def, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, add_neg_eq_zero]
  rw [key]
  refine ⟨fun ⟨⟨h0, _⟩, h⟩ => ⟨x 0, h0, funext (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  simp [hc]

-- The solution cone of `a - b = 0` has dimension one.
example : Module.finrank ℝ (Submodule.span ℝ
    ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone : Set (Fin 2 → ℝ))) = 1 := by
  rw [finrank_span_solutionCone ⟨fun _ => 1, by simp [funext_iff, dotProduct]⟩]
  have h : LinearIndependent ℚ
      ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)).row :=
    .of_subsingleton 0 fun h => by simpa using congrFun h 0
  simp [h.rank_matrix]

-- The only solution of `a + b = 0` in natural numbers is zero.
example : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid = ⊥ := by
  ext α
  simp only [mem_solutionMonoid, AddSubmonoid.mem_bot, funext_iff, Fin.forall_fin_one,
    Fin.forall_fin_two]
  simp [mulVec, dotProduct]
  omega

-- The solution cone of `a + b = 0` has dimension zero, although `2 - 1 = 1`.
example : Module.finrank ℝ (Submodule.span ℝ
    ((!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone : Set (Fin 2 → ℝ))) = 0 := by
  have h (x : Fin 2 → ℝ) (hx : x ∈ (!![1, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionCone) :
      x = 0 := by
    obtain ⟨hx0, hx⟩ := mem_solutionCone.1 hx
    have h0 : 0 ≤ x 0 := hx0 0
    have h1 : 0 ≤ x 1 := hx0 1
    have hsum : x 0 + x 1 = 0 := by simpa [mulVec, dotProduct] using congrFun hx 0
    exact funext (Fin.forall_fin_two.2 ((add_eq_zero_iff_of_nonneg_left h0 h1).1 hsum))
  rw [Submodule.span_eq_bot.2 h, finrank_bot]

-- The vector `(a, t)` satisfies the inequality `t ≥ 2 a`.
example (a t : ℕ) : ![a, t] ∈ (0 : Matrix (Fin 0) (Fin 2) ℤ).inequalitySolutionMonoid
    (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ) ↔ 2 * a ≤ t := by
  simp [Pi.le_def, dotProduct]
  omega

-- The system with a slack variable `s` is the equation `t = 2 a + s`.
example (a t s : ℕ) : Sum.elim ![a, t] ![s] ∈
    (fromBlocks (0 : Matrix (Fin 0) (Fin 2) ℤ) 0 (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ)
      (-1 : Matrix (Fin 1) (Fin 1) ℤ)).solutionMonoid ↔ t = 2 * a + s := by
  rw [mem_solutionMonoid_fromBlocks_neg_one]
  simp [funext_iff, dotProduct]
  omega

-- The slack variable of a solution `(a, t)` of `t ≥ 2 a` is `t - 2 a`.
example (α : (0 : Matrix (Fin 0) (Fin 2) ℤ).inequalitySolutionMonoid
    (!![-2, 1] : Matrix (Fin 1) (Fin 2) ℤ)) :
    ((((0 : Matrix (Fin 0) (Fin 2) ℤ).slackEquiv !![-2, 1]).symm α : Fin 2 ⊕ Fin 1 → ℕ)
      (.inr 0) : ℤ) = (α : Fin 2 → ℕ) 1 - 2 * (α : Fin 2 → ℕ) 0 := by
  rw [coe_slackEquiv_symm_apply_inr]
  simp [mulVec, dotProduct]
  ring

-- The solution `(1, 1)` of `a - b = 0` is completely fundamental: every nonzero solution has both
-- coordinates positive, and `(1, 1)` is not a proper multiple of a vector of natural numbers.
example : IsCompletelyFundamental
    ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid : Set (Fin 2 → ℕ)) ![1, 1] := by
  have hE (α : Fin 2 → ℕ) :
      α ∈ (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid ↔ α 0 = α 1 := by
    simp [funext_iff, dotProduct, add_neg_eq_zero]
  refine isCompletelyFundamental_solutionMonoid_iff.2 ⟨(hE _).2 rfl, fun h => by
    simpa using congrFun h 0, fun a ha ha0 _ => ?_, fun m β' _ h => ?_⟩
  · have h01 := (hE a).1 ha
    have h0 : a 0 ≠ 0 := fun h => ha0 (funext (Fin.forall_fin_two.2 ⟨h, h01 ▸ h⟩))
    ext i
    fin_cases i <;> simp [h0, ← h01]
  · exact Nat.eq_one_of_mul_eq_one_right (by simpa using (congrFun h 0).symm)

-- The solution `(2, 2)` of `a - b = 0` is not completely fundamental: it is twice `(1, 1)`.
example : ¬IsCompletelyFundamental
    ((!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid : Set (Fin 2 → ℕ)) ![2, 2] := fun h =>
  absurd (h.eq_one_of_eq_nsmul (β' := ![1, 1]) (m := 2) (by simp [funext_iff, dotProduct])
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))) (by decide)

-- The solution `(1, 1, 1)` of `a + b = 2 c` is not completely fundamental, although it is not a
-- proper multiple: `2 • (1, 1, 1) = (2, 0, 1) + (0, 2, 1)`, and `(2, 0, 1)` has smaller support.
example : ¬IsCompletelyFundamental
    ((!![1, 1, -2] : Matrix (Fin 1) (Fin 3) ℤ).solutionMonoid : Set (Fin 3 → ℕ)) ![1, 1, 1] := by
  intro h
  obtain ⟨i, -, hi, -⟩ := h.exists_eq_nsmul two_pos (a := ![2, 0, 1]) (a' := ![0, 2, 1])
    (by simp [funext_iff, dotProduct, Fin.sum_univ_three])
    (by simp [funext_iff, dotProduct, Fin.sum_univ_three])
    (funext fun k => by fin_cases k <;> rfl)
  have h0 := congrFun hi 0
  have h1 := congrFun hi 1
  simp at h0 h1
  omega

-- The denominator of the solutions of `a - b = 0` is `1 - x y`.
example : (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionDenominator ℤ =
    1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hE : (!![1, -1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid =
      AddSubmonoid.multiples ![1, 1] := by
    ext α
    simp [AddSubmonoid.mem_multiples_iff, funext_iff, dotProduct, add_neg_eq_zero]
  have hexp : Finsupp.equivFunOnFinite.symm ![1, 1] =
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [solutionDenominator_eq_prod ℤ (s := {![1, 1]}) fun β => by
      rw [hE, isCompletelyFundamental_multiples_iff (by simp), Finset.mem_singleton],
    Finset.prod_singleton, hexp, MvPolynomial.X, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul]

-- The equation `b = 0` has no positive solution, so the generating function of its positive
-- solutions is `0`. This is a polynomial, although `1` is not a multiple of the denominator, which
-- is `1 - x`.
example : (∃ P : MvPolynomial (Fin 2) ℚ, ((1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
      MvPowerSeries.genFun ℚ (!![0, 1] : Matrix (Fin 1) (Fin 2) ℤ).positiveSolutions = P) ∧
    ¬(!![0, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionDenominator ℚ ∣ 1 := by
  have hempty : (!![0, 1] : Matrix (Fin 1) (Fin 2) ℤ).positiveSolutions = ∅ :=
    Set.eq_empty_of_forall_notMem fun α hα => ((mem_positiveSolutions.1 hα).2 1).ne' <| by
      simpa [funext_iff, mulVec, dotProduct] using (mem_positiveSolutions.1 hα).1
  have hE : (!![0, 1] : Matrix (Fin 1) (Fin 2) ℤ).solutionMonoid =
      AddSubmonoid.multiples ![1, 0] := by
    ext α
    simp [AddSubmonoid.mem_multiples_iff, funext_iff, dotProduct, eq_comm]
  refine ⟨⟨0, by simp [hempty]⟩, fun h => ?_⟩
  rw [solutionDenominator_eq_prod ℚ (s := {![1, 0]}) fun β => by
      rw [hE, isCompletelyFundamental_multiples_iff (by simp), Finset.mem_singleton],
    Finset.prod_singleton] at h
  -- The denominator vanishes at `(1, 0)`, where `1` does not.
  simpa [MvPolynomial.eval_monomial, Finsupp.prod_fintype] using
    map_dvd (MvPolynomial.eval ![(1 : ℚ), 0]) h
