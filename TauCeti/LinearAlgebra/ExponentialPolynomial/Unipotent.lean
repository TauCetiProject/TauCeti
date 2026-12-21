/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.PolynomialPowers

public import TauCeti.LinearAlgebra.ExponentialPolynomial.RealPath

/-!
# The unipotent factor

A matrix is unipotent when each entry of its natural powers is a
polynomial in the exponent. Apply this criterion to the additive
coordinate of the character family.
-/

public section

open Matrix Module Polynomial

namespace TauCeti.ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem Regular.translation_pow {f : Point → ℂ} (hf : Regular f) (t : ℝ) :
    ∃ p : ℂ[X], ∀ n : ℕ, f (translation t ^ n) = p.eval (n : ℂ) := by
  induction hf with
  | atom a p =>
    refine ⟨p.comp (X * C (t : ℂ)), fun n ↦ ?_⟩
    simp [eval_comp, mul_comm (t : ℂ)]
  | add _ _ ih jh =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := jh
    exact ⟨p + q, fun n ↦ by simp only [hp, hq, eval_add]⟩

/-- Every element of the additive path is unipotent. -/
theorem isNilpotent_sub_one_of_mapMatrix_eq_translation {F : Point →* Matrix ι ι ℂ}
    (hf : IsRegularMatrixFamily F)
    {t : ℝ} {x : GeneralLinearGroup ι ℝ}
    (hx : Complex.ofRealHom.mapMatrix x.val = F (translation t)) :
    IsNilpotent (x.val - 1) := by
  have h : IsNilpotent (F (translation t) - 1) := by
    apply Matrix.isNilpotent_sub_one_of_forall_pow_apply_eq_eval
    intro i j
    obtain ⟨p, hp⟩ := ((isRegularMatrixFamily_iff.mp hf) i j).translation_pow t
    exact ⟨p, fun n ↦ by rw [← map_pow F, hp]⟩
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Matrix.map_injective (show Function.Injective Complex.ofRealHom from
      Complex.ofReal_injective) ?_⟩
  simp only [← RingHom.mapMatrix_apply]
  rw [map_pow, map_sub, hx, map_one, map_zero]
  exact hk

end TauCeti.ExponentialPolynomial
