/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.Trace.Pi

/-!
# Uniqueness of the normalized trace

A linear map `φ` on a matrix algebra with `φ (a * b) = φ (b * a)` is a multiple of the normalized
trace, and on a direct sum of matrix algebras it is a combination of the normalized traces of the
blocks. The values of `φ` may lie in any complex vector space, and no positivity or continuity is
assumed.

## Main declarations

* `StarAlgEquiv.map_eq_sum_normalizedTrace_smul`: for an isomorphism `e` of `A` with a direct sum
  of matrix algebras, a linear map `φ` on `A` with `φ (a * b) = φ (b * a)` satisfies
  `φ a = ∑ i, tr (e a i) • φ (z i)`, with `z i` the unit of the block `i`.
* `CStarMatrix.map_eq_normalizedTrace_smul`: the case of one block, `φ a = tr a • φ 1`.
-/

public section

open CStarMatrix

namespace StarAlgEquiv

variable {A : Type*} {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [NonUnitalNonAssocSemiring A] [Star A] [Module ℂ A]
  (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ)

/-- A linear map `φ` on a direct sum of matrix algebras with `φ (a * b) = φ (b * a)` is determined
by its values at the units of the blocks: `φ a` is the sum over the blocks of these values,
multiplied by the normalized traces of the blocks of `a`. -/
theorem map_eq_sum_normalizedTrace_smul [DecidableEq ι] [∀ i, DecidableEq (m i)] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (φ : A →ₗ[ℂ] E) (hφ : ∀ a b, φ (a * b) = φ (b * a)) (a : A) :
    φ a = ∑ i, normalizedTrace (e a i) • φ (e.symm (Pi.single i 1)) := by
  -- Linear functionals separate the points of `E`, so it is enough to treat `f ∘ φ`.
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  let e' : A ≃⋆ₐ[ℂ] ∀ i, Matrix (m i) (m i) ℂ :=
    e.trans (.piCongrRight fun i ↦ ofMatrixStarAlgEquiv.symm)
  obtain ⟨c, -, hc⟩ := (f ∘ₗ φ ∘ₗ LinearMap.ofClass e'.symm)
    |>.exists_apply_eq_sum_mul_trace_of_map_mul_comm fun x y ↦ by
      simp [hφ]
  have h (a : A) : f (φ a) = ∑ i, c i * (ofMatrix.symm (e a i)).trace := by
    have he (i : ι) : e' a i = ofMatrix.symm (e a i) := by simp [e']
    simpa [he] using hc (e' a)
  -- The coefficient of the block `i` is given by the value at the unit of this block.
  have h1 (i : ι) : f (φ (e.symm (Pi.single i 1))) = c i * Fintype.card (m i) := by
    rw [h, e.apply_symm_apply,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, h a, h1, normalizedTrace_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain _ | _ := isEmpty_or_nonempty (m i)
  · simp [Matrix.trace]
  · field_simp

end StarAlgEquiv

namespace CStarMatrix

variable {n : Type*} [Fintype n]

/-- **Uniqueness of the trace.** A linear map `φ` on a matrix algebra with `φ (a * b) = φ (b * a)`
is the normalized trace, multiplied by `φ 1`. -/
theorem map_eq_normalizedTrace_smul [DecidableEq n] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] E) (hφ : ∀ a b, φ (a * b) = φ (b * a)) (a : CStarMatrix n n ℂ) :
    φ a = normalizedTrace a • φ 1 := by
  have h := StarAlgEquiv.map_eq_sum_normalizedTrace_smul
    (StarAlgEquiv.funUnique ℂ Unit (CStarMatrix n n ℂ)).symm φ hφ a
  simpa using h

end CStarMatrix
