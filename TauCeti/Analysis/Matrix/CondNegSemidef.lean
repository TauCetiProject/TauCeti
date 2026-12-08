/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.CondNegSemidef

/-!
# Real conditionally negative semidefinite matrices over the complex numbers

A real matrix, read as a kernel on its index type, is conditionally negative semidefinite if and
only if it is so as a matrix over `ℂ`, or over any `RCLike` field: for coefficients `xᵢ` summing
to zero the quadratic form `∑ᵢ ∑ⱼ conj(xᵢ) M(vᵢ, vⱼ) xⱼ` of a real symmetric `M` is the sum of the
real quadratic forms of the real and of the imaginary parts of `x`, each of which sums to zero.

## Main statements

* `Matrix.condNegSemidef_map_ofReal_iff`: `M.map (↑)` is conditionally negative semidefinite over
  an `RCLike` field if and only if the real matrix `M` is.
-/

public section

namespace Matrix

open RCLike
open scoped ComplexOrder

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- A real matrix is conditionally negative semidefinite over an `RCLike` field `𝕜` if and only if
it is conditionally negative semidefinite over `ℝ`. -/
theorem condNegSemidef_map_ofReal_iff {M : Matrix n n ℝ} :
    (M.map ((↑) : ℝ → 𝕜)).CondNegSemidef ↔ M.CondNegSemidef := by
  refine ⟨fun h ↦ condNegSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x hx ↦ ?_⟩,
    fun h ↦ condNegSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x hx ↦ ?_⟩⟩
  · simpa using h.isHermitian.apply b a
  · have h' := (condNegSemidef_iff_finite_sum.mp h).2 v (fun i ↦ (x i : 𝕜))
      (by exact_mod_cast congrArg ((↑) : ℝ → 𝕜) hx)
    simp only [map_apply, star_def, conj_ofReal] at h'
    simpa only [star_trivial] using (by exact_mod_cast h' : _ ≤ (0 : ℝ))
  · simpa using congrArg ((↑) : ℝ → 𝕜) (h.isHermitian.apply b a)
  · have hsymm (a b : n) : M a b = M b a := by simpa using h.isHermitian.apply b a
    have hre := (condNegSemidef_iff_finite_sum.mp h).2 v (fun i ↦ re (x i))
      (by rw [← map_sum, hx, map_zero])
    have him := (condNegSemidef_iff_finite_sum.mp h).2 v (fun i ↦ im (x i))
      (by rw [← map_sum, hx, map_zero])
    simp only [star_trivial] at hre him
    -- The mixed terms cancel by the symmetry of `M`.
    have hswap : ∑ i, ∑ j, im (x i) * M (v i) (v j) * re (x j) =
        ∑ i, ∑ j, re (x i) * M (v i) (v j) * im (x j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hsymm (v j) (v i)]
        ring
    refine nonpos_iff.2 ⟨?_, ?_⟩
    · refine le_of_eq_of_le ?_ (add_nonpos hre him)
      simp only [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_apply, star_def, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring
    · rw [← sub_self (∑ i, ∑ j, re (x i) * M (v i) (v j) * im (x j))]
      nth_rewrite 2 [← hswap]
      simp only [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_apply, star_def, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
      ring

end Matrix
