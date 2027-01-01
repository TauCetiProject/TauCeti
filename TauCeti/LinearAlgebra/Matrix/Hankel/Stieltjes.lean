/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import Mathlib.Logic.Equiv.Nat
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.LinearAlgebra.Matrix.Hankel.Hamburger
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Stieltjes's moment theorem

A real sequence `m` is the moment sequence of a measure carried by the half-line `[0, ∞)` if and
only if the Hankel matrices of `m` and of its shift `k ↦ m (k + 1)` are both positive semidefinite.
There is such a measure with infinite support if and only if all Hankel determinants of `m` and of
its shift are positive.

Necessity is the positivity of `∫ x p(x) ^ 2 ∂μ`. For sufficiency, the Hankel matrix of the
sequence `m 0, 0, m 1, 0, m 2, …` is, after sorting the indices by parity, block diagonal with the
Hankel matrices of `m` and of its shift as diagonal blocks. By Hamburger's theorem it is the
moment sequence of a measure `ν` on `ℝ`, and the image of `ν` under `x ↦ x ^ 2` represents `m`.

The representing measure need not be unique, even among the measures carried by `[0, ∞)`.

## Main results

* `TauCeti.posSemidef_hankel_and_shift_iff_exists_represents`: Stieltjes's theorem, semidefinite
  form.
* `TauCeti.hankelDet_pos_and_shift_iff_exists_represents`: Stieltjes's theorem, determinant form.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Theorem 1.15, p. 15.
* B. Simon, *The classical moment problem as a self-adjoint finite difference operator*, Adv. Math.
  137 (1998), 82–203, Theorem 1.
-/

public section

open MeasureTheory Polynomial Matrix

namespace TauCeti

variable {m : ℕ → ℝ}

/-- The Hankel matrix of `m 0, 0, m 1, 0, m 2, …` is positive semidefinite when those of `m` and of
its shift are. -/
private theorem posSemidef_hankel_ite_even
    (h₀ : (Matrix.of fun i j : ℕ => m (i + j)).PosSemidef)
    (h₁ : (Matrix.of fun i j : ℕ => m (i + j + 1)).PosSemidef) :
    (Matrix.of fun i j : ℕ => if Even (i + j) then m ((i + j) / 2) else 0).PosSemidef := by
  rw [← posSemidef_submatrix_equiv Equiv.natSumNatEquivNat]
  convert h₀.fromBlocks_zero_zero h₁ using 1
  ext (i | i) (j | j)
  · simp [← mul_add]
  · simp [parity_simps]
  · simp [parity_simps]
  · have h : 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) := by ring
    simp [h]

/-- **Stieltjes's theorem.** The Hankel matrices of `m` and of its shift `k ↦ m (k + 1)` are
positive semidefinite if and only if some measure carried by `[0, ∞)` represents `m`. -/
theorem posSemidef_hankel_and_shift_iff_exists_represents (m : ℕ → ℝ) :
    ((Matrix.of fun i j : ℕ => m (i + j)).PosSemidef ∧
        (Matrix.of fun i j : ℕ => m (i + j + 1)).PosSemidef) ↔
      ∃ μ : Measure ℝ, Represents μ m ∧ ∀ᵐ x ∂μ, 0 ≤ x := by
  refine ⟨fun ⟨h₀, h₁⟩ => ?_, fun ⟨μ, h, hμ⟩ => ⟨h.posSemidef_hankel, ?_⟩⟩
  · obtain ⟨ν, hν⟩ := (posSemidef_hankel_iff_exists_represents fun k =>
      if Even k then m (k / 2) else 0).mp (posSemidef_hankel_ite_even h₀ h₁)
    have hsq : AEMeasurable (fun x : ℝ => x ^ 2) ν := by fun_prop
    have hpow (k : ℕ) : AEStronglyMeasurable (fun x : ℝ => x ^ k) (ν.map fun x => x ^ 2) := by
      fun_prop
    refine ⟨ν.map fun x => x ^ 2, represents_iff.mpr fun k => ⟨?_, ?_⟩,
      (ae_map_iff hsq measurableSet_Ici).mpr (ae_of_all _ sq_nonneg)⟩
    · rw [integrable_map_measure (hpow k) hsq]
      simpa only [Function.comp_def, ← pow_mul] using hν.integrable_pow (2 * k)
    · rw [integral_map hsq (hpow k)]
      simpa [← pow_mul] using hν.integral_pow (2 * k)
  · simpa [← pow_succ'] using h.posSemidef_hankel_rieszFunctional_mul_X_pow (q := X) (by simpa)

/-- **Stieltjes's theorem, determinant form.** All Hankel determinants of `m` and of its shift
`k ↦ m (k + 1)` are positive if and only if some measure with infinite support carried by `[0, ∞)`
represents `m`. -/
theorem hankelDet_pos_and_shift_iff_exists_represents (m : ℕ → ℝ) :
    ((∀ n, 0 < hankelDet m n) ∧ ∀ n, 0 < hankelDet (fun k => m (k + 1)) n) ↔
      ∃ μ : Measure ℝ, Represents μ m ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ μ.support.Infinite := by
  -- the Hankel determinants of `m` see the number of points of the support
  have hdet {μ : Measure ℝ} (h : Represents μ m) (n : ℕ) :
      0 < hankelDet m n ↔ (n : ℕ∞) ≤ μ.support.encard := by
    rw [← OrthogonalPolynomials.hankelDet_moment_pos_iff (fun k _ ↦ h.integrable_pow k)]
    simp only [ProbabilityTheory.moment_def, Pi.pow_apply, id_eq, h.integral_pow]
  refine ⟨fun ⟨h₀, h₁⟩ => ?_, fun ⟨μ, h, hμ, hinf⟩ => ⟨fun n => ?_, fun n => ?_⟩⟩
  · have hpsd {s : ℕ → ℝ} (hs : ∀ n, 0 < hankelDet s n) :
        (Matrix.of fun i j : ℕ => s (i + j)).PosSemidef :=
      (posSemidef_hankel_iff_forall_posSemidef_hankelMatrix s).mpr fun n =>
        (posDef_hankelMatrix_iff_forall_hankelDet_pos.mpr fun k _ => hs k).posSemidef
    obtain ⟨μ, h, hμ⟩ :=
      (posSemidef_hankel_and_shift_iff_exists_represents m).mp ⟨hpsd h₀, hpsd h₁⟩
    refine ⟨μ, h, hμ, Set.encard_eq_top_iff.mp (ENat.eq_top_iff_forall_ge.mpr fun n => ?_)⟩
    exact (hdet h n).mp (h₀ n)
  · rw [hdet h, hinf.encard_eq]
    exact le_top
  · refine posDef_hankelMatrix_iff_forall_hankelDet_pos.mp
      ((posDef_hankelMatrix_iff _ n).mpr fun p hp _ => ?_) n le_rfl
    rw [← rieszFunctional_mul_X_pow m (p * p) 1]
    refine (h.representsUpTo _).rieszFunctional_pos hinf le_rfl (by simp [hp])
      (hμ.mono fun x hx => ?_)
    simpa using mul_nonneg (mul_self_nonneg _) hx

/-! ### Checks -/

/-- The shift condition is needed: the Hankel matrix of the moments `(-1) ^ k` of `δ₋₁` is positive
semidefinite, but no measure carried by `[0, ∞)` has these moments. -/
example : (Matrix.of fun i j : ℕ => (-1 : ℝ) ^ (i + j)).PosSemidef ∧
    ¬ ∃ μ : Measure ℝ, Represents μ (fun k => (-1) ^ k) ∧ ∀ᵐ x ∂μ, 0 ≤ x := by
  refine ⟨(represents_dirac (-1)).posSemidef_hankel, fun h => ?_⟩
  have := ((posSemidef_hankel_and_shift_iff_exists_represents _).mpr h).2.diag_nonneg (i := 0)
  norm_num at this

end TauCeti
