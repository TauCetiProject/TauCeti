/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CharEval.AddChar
public import TauCeti.Analysis.Fourier.FiniteAbelian.UniformDistance

/-!
# Fourier separation for the integral group ring

Fourier inversion shows that complex characters separate elements of the integral group ring
of a finite abelian group.
-/

public section

namespace AddMonoidAlgebra

/-- Fourier inversion separates the integral coefficients of two group ring elements. -/
theorem eq_iff_forall_liftAddMonoidAlgebra_eq {A : Type*} [AddCommGroup A] [Finite A]
    {u v : AddMonoidAlgebra ℤ A} :
    u = v ↔ ∀ ψ : AddChar A ℂ, ψ.liftAddMonoidAlgebra u = ψ.liftAddMonoidAlgebra v := by
  constructor
  · rintro rfl _
    rfl
  · intro h
    classical
    let := Fintype.ofFinite A
    ext x
    apply Int.cast_injective (α := ℂ)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card A : ℂ) ≠ 0)
    rw [TauCeti.card_mul_eq_sum_addChar (fun t ↦ (u.coeff t : ℂ)),
      TauCeti.card_mul_eq_sum_addChar (fun t ↦ (v.coeff t : ℂ))]
    simp_rw [← AddChar.liftAddMonoidAlgebra_eq_sum, h]

end AddMonoidAlgebra
