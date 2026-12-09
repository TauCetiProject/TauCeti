/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic.ComputeDegree
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Eigenspace.Minpoly

/-!
# Invariant real planes for nonreal eigenvalues

A real endomorphism `f` of a finite-dimensional real vector space with a nonreal complex
characteristic root `z` is annihilated on a nonzero vector `v` by the irreducible real quadratic
`X ^ 2 - 2 (Re z) X + ‖z‖ ^ 2`, which divides the minimal polynomial of `f`. Because `z` is not
real, `v` and `f v` are linearly independent over `ℝ`, so they span a two-dimensional `f`-invariant
real subspace on which the characteristic polynomial of `f` is `X ^ 2 - 2 (Re z) X + ‖z‖ ^ 2`.

## Main results

* `LinearMap.exists_invariant_finrank_two_charpoly_restrict`: a real endomorphism with a nonreal
  characteristic root `z` preserves a two-dimensional real subspace on which its characteristic
  polynomial is `X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985:
  Theorem 2.3.4 (p. 82).
-/

public section

open Module Polynomial

namespace LinearMap

/-- **Invariant real plane for a nonreal characteristic root.** If `z ∈ ℂ` with `z.im ≠ 0` is a
root of the characteristic polynomial of a real endomorphism `f`, then `f` preserves a
two-dimensional real subspace `W` on which the characteristic polynomial of `f` is
`X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)`. -/
theorem exists_invariant_finrank_two_charpoly_restrict
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) {z : ℂ} (hz : aeval z f.charpoly = 0) (him : z.im ≠ 0) :
    ∃ (W : Submodule ℝ E) (hW : ∀ x ∈ W, f x ∈ W),
      finrank ℝ W = 2 ∧
      (f.restrict hW).charpoly = X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) := by
  have hmin : aeval z (minpoly ℝ f) = 0 := aeval_minpoly_eq_zero_of_aeval_charpoly_eq_zero hz
  let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
  have hdvd : q ∣ minpoly ℝ f := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ hmin him
  have hqdeg : q.natDegree = 2 := by dsimp [q]; compute_degree!
  obtain ⟨v, hv, hqv⟩ :=
    Module.End.exists_ne_zero_aeval_apply_eq_zero_of_dvd_minpoly hdvd (by rw [hqdeg]; decide)
  have hffv : f (f v) = (2 * z.re) • f v - (‖z‖ ^ 2) • v := by
    simp only [q, map_add, map_sub, map_mul, aeval_C, aeval_X, LinearMap.add_apply,
      LinearMap.sub_apply, algebraMap_end_apply, pow_two, _root_.mul_apply_eq_comp] at hqv
    rw [← sub_eq_zero, ← hqv]
    module
  have hli : LinearIndependent ℝ ![v, f v] := by
    refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    by_cases hg1 : g 1 = 0
    · exact Fin.cases (by simpa [hg1, hv] using hg) (fun i ↦ by simpa [Fin.eq_zero i] using hg1)
    · exfalso
      set c := -(g 0 / g 1)
      have hfv : f v = c • v := by
        rw [← inv_smul_smul₀ hg1 (f v), eq_neg_of_add_eq_zero_right hg, smul_neg, smul_smul]
        simp [c, div_eq_inv_mul]
      have hquad : (c ^ 2 - 2 * z.re * c + ‖z‖ ^ 2) • v = 0 := by
        calc _ = c ^ 2 • v - (2 * z.re * c) • v + ‖z‖ ^ 2 • v := by module
          _ = 0 := by
            rw [sq, ← smul_smul, ← hfv, ← map_smul, ← hfv, hffv, hfv, smul_smul]; module
      have h0 := (smul_eq_zero_iff_left hv).mp hquad
      rw [Complex.sq_norm, Complex.normSq_apply] at h0
      exact him (by nlinarith [sq_nonneg (c - z.re), sq_nonneg z.im])
  let W := Submodule.span ℝ (Set.range ![v, f v])
  have hW : ∀ x ∈ W, f x ∈ W := fun x hx ↦ (Submodule.span_le (p := W.comap f)).2 (by
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.subset_span ⟨1, rfl⟩
    · simpa [hffv] using W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
        (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))) hx
  let b := Module.Basis.span hli
  have h0 : (f.restrict hW) (b 0) = b 1 := Subtype.ext (by simp [b])
  have h1 : (f.restrict hW) (b 1) = (-(‖z‖ ^ 2)) • b 0 + (2 * z.re) • b 1 :=
    Subtype.ext (by simp [b, hffv]; abel)
  have hmat : LinearMap.toMatrix b b (f.restrict hW) = !![0, -(‖z‖ ^ 2); 1, 2 * z.re] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, h0, h1]
  refine ⟨W, hW, by simpa [W] using finrank_span_eq_card hli, ?_⟩
  rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [C_mul]

end LinearMap
