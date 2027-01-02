/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM

/-!
# Jacobi inversion for a real modulus

For `0 < |k| < 1`, the purely imaginary parameter `τ = iK(k′)/K(k)` has theta modulus `|k|`
and quarter period `K(k)`. We identify it using the period ratio in Jacobi's inversion theorem.
-/

public section

open Complex

namespace TauCeti

open TauCeti.Real (legendreK)

/-- The parameter `τ = iK(k′)/K(k)` lies in the upper half-plane for `0 < |k| < 1`. -/
theorem im_I_mul_legendreK_div_pos {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) :
    0 < (I * (legendreK √(1 - k ^ 2) / legendreK k : ℝ)).im := by
  have hk' := Real.sq_sqrt_one_sub_sq_lt_one hk₀
  simpa using div_pos (Real.legendreK_pos hk') (Real.legendreK_pos hk)

/-- **Jacobi's inversion with the value of the parameter**: for `0 < |k| < 1` and
`τ = iK(k′)/K(k)`, the modulus `thetaModulus τ` is `|k|` and the quarter period `jacobiK τ` is
`K(k)`. -/
theorem thetaModulus_jacobiK_I_mul_legendreK_div {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) :
    thetaModulus (I * (legendreK √(1 - k ^ 2) / legendreK k : ℝ)) = (|k| : ℝ) ∧
      jacobiK (I * (legendreK √(1 - k ^ 2) / legendreK k : ℝ)) = legendreK k := by
  obtain ⟨t, ⟨ht, hkt⟩, -⟩ := existsUnique_thetaModulus_eq (abs_pos.2 hk₀)
    ((sq_lt_one_iff_abs_lt_one k).1 hk)
  have h := legendreK_thetaComplModulus_div_legendreK_thetaModulus ht
  rw [thetaComplModulus_I_mul_re_eq_sqrt ht, hkt, ofReal_re, sq_abs, Real.legendreK_abs] at h
  have hK := (legendreK_thetaModulus ht).1
  rw [hkt, ofReal_re, Real.legendreK_abs, ← jacobiK_def] at hK
  rw [h]
  exact ⟨hkt, hK.symm⟩

end TauCeti
