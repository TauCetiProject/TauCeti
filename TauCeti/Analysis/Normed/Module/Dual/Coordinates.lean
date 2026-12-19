/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Coordinates from two continuous linear functionals

Two independent real functionals on a real normed plane give product coordinates.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): `exists_equiv_of_transverse_functionals`.
-/

public section

namespace TauCeti

/-- A nonzero functional and a functional nonzero on its kernel provide
coordinates on the plane. -/
theorem exists_equiv_of_transverse_functionals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {a b : E →L[ℝ] ℝ}
    (ha : a ≠ 0) {v : E}
    (hav : a v = 0) (hbv : b v ≠ 0) :
    ∃ L : E ≃L[ℝ] (ℝ × ℝ),
      ∀ z, L z = (a z, b z) := by
  have hex : ∃ w, a w ≠ 0 := by
    by_contra! h
    exact ha (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  let A := a.prod b
  have hsurj : Function.Surjective A := by
    rintro ⟨x, y⟩
    refine ⟨(x / a w) • w + ((y - (x / a w) * b w) / b v) • v, ?_⟩
    apply Prod.ext
    · simp only [A, ContinuousLinearMap.prod_apply]
      simp only [map_add, map_smul, smul_eq_mul, hav, mul_zero, add_zero]
      exact div_mul_cancel₀ x hw
    · simp only [A, ContinuousLinearMap.prod_apply]
      simp only [map_add, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hbv]
      ring
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (ℝ × ℝ) := by simp [hE, Module.finrank_prod]
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    fun z => by simp [A]⟩

end TauCeti
