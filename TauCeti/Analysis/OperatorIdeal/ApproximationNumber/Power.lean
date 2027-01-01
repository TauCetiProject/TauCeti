/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.InnerProductSpace.OrbitNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Horn
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Approximation numbers of powers and of Gram operators

For a normal bounded operator `A` on a Hilbert space, the approximation numbers of a positive power
are the powers of the approximation numbers, `aₙ(Aᵐ) = aₙ(A)ᵐ`. For every bounded operator `T`
between Hilbert spaces, applying this to the square of the modulus `|T|` gives `aₙ(T† T) = aₙ(T)²`.
Neither statement needs compactness. Together they turn the Schatten norms at an even exponent into
traces of powers of `T† T`.

The lower bound `aₙ(A)ᵐ ≤ aₙ(Aᵐ)` follows from the orthogonal-tail min–max formula and the pointwise
inequality `‖A x‖ᵐ ≤ ‖Aᵐ x‖ ‖x‖ᵐ⁻¹` for normal operators. Horn's inequality bounds the partial sums
of `aₙ(Aᵐ)` by those of `aₙ(A)ᵐ`, so all these lower bounds are equalities.

## Main results

* `IsStarNormal.singularValue_pow`: `aₙ(Aᵐ) = aₙ(A)ᵐ` for a normal operator `A` and `m ≠ 0`.
* `ContinuousLinearMap.singularValue_modulus_pow`: `aₙ(|T|ᵐ) = aₙ(T)ᵐ` for `m ≠ 0`.
* `ContinuousLinearMap.singularValue_adjoint_comp_self`: `aₙ(T† T) = aₙ(T)²`.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter II.
-/

public section

open ContinuousLinearMap Finset
open scoped InnerProduct NNReal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

namespace IsStarNormal

variable {A : E →L[𝕜] E}

/-- The lower bound for the approximation numbers of a power of a normal operator. -/
private theorem pow_singularValue_le (hA : IsStarNormal A) (m n : ℕ) :
    A.singularValue n ^ (m + 1) ≤ (A ^ (m + 1)).singularValue n := by
  have : Nonempty {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  rw [(A ^ (m + 1)).singularValue_eq_iInf_nnnorm_comp_orthogonal n]
  refine le_ciInf fun V ↦ ?_
  set J := V.valᗮ.subtypeL
  have hm : m + 1 ≠ 0 := m.succ_ne_zero
  -- On `Vᗮ` the pointwise inequality bounds `‖A|_{Vᗮ}‖` by the root of `‖Aᵐ⁺¹|_{Vᗮ}‖`.
  have hroot : ‖A ∘L J‖ ≤ ‖(A ^ (m + 1)) ∘L J‖ ^ ((m + 1 : ℕ) : ℝ)⁻¹ := by
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine le_of_pow_le_pow_left₀ hm (by positivity) ?_
    rw [mul_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hm]
    calc ‖(A ∘L J) x‖ ^ (m + 1) ≤ ‖((A ^ (m + 1)) ∘L J) x‖ * ‖x‖ ^ m :=
          hA.norm_apply_pow_succ_le (J x) m
      _ ≤ ‖(A ^ (m + 1)) ∘L J‖ * ‖x‖ * ‖x‖ ^ m := by gcongr; exact le_opNorm _ _
      _ = ‖(A ^ (m + 1)) ∘L J‖ * ‖x‖ ^ (m + 1) := by ring
  refine (pow_le_pow_left₀ zero_le (A.singularValue_le_nnnorm_comp_orthogonal V.property) _).trans
    ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  exact (pow_le_pow_left₀ (norm_nonneg _) hroot _).trans_eq
    (Real.rpow_inv_natCast_pow (norm_nonneg _) hm)

/-- **Approximation numbers of powers.** For a normal operator `A` on a Hilbert space and `m ≠ 0`,
`aₙ(Aᵐ) = aₙ(A)ᵐ`. The operator need not be compact. -/
theorem singularValue_pow (hA : IsStarNormal A) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    (A ^ m).singularValue n = A.singularValue n ^ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  clear hm
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    -- Horn's inequality bounds the partial sums in the other direction.
    have hHorn (k : ℕ) : ∑ i ∈ range k, (A ^ (m + 2)).singularValue i ≤
        ∑ i ∈ range k, A.singularValue i ^ (m + 2) := by
      have h := sum_rpow_singularValue_comp_le (A ^ (m + 1)) A zero_le_one k
      simp only [ENNReal.rpow_one, ih, ← ContinuousLinearMap.mul_def, ← pow_succ] at h
      exact_mod_cast h
    have hle (i : ℕ) := hA.pow_singularValue_le (m + 1) i
    exact ((sum_eq_sum_iff_of_le fun i _ ↦ hle i).1
      ((sum_le_sum fun i _ ↦ hle i).antisymm (hHorn (n + 1))) n (self_mem_range_succ n)).symm

end IsStarNormal

/-- **Approximation numbers of powers of the modulus.** Between Hilbert spaces,
`aₙ(|T|ᵐ) = aₙ(T)ᵐ` for `m ≠ 0`. -/
@[simp]
theorem ContinuousLinearMap.singularValue_modulus_pow (T : E →L[𝕜] F) {m : ℕ} (hm : m ≠ 0)
    (n : ℕ) : (T.modulus ^ m).singularValue n = T.singularValue n ^ m := by
  rw [T.isSelfAdjoint_modulus.isStarNormal.singularValue_pow hm, singularValue_modulus]

/-- **Approximation numbers of the Gram operator.** Between Hilbert spaces,
`aₙ(T† T) = aₙ(T)²`. -/
@[simp]
theorem ContinuousLinearMap.singularValue_adjoint_comp_self (T : E →L[𝕜] F) (n : ℕ) :
    (T† ∘L T).singularValue n = T.singularValue n ^ 2 := by
  rw [← modulus_comp_modulus, ← ContinuousLinearMap.mul_def, ← sq,
    T.singularValue_modulus_pow two_ne_zero]
