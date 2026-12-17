/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.InnerProductSpace.Projection.Interval
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.Analysis.InnerProductSpace.Gram.Projection

/-!
# Covolumes of relative bases

Given a real basis and finite sets of indices `I ⊆ J`, project the new vectors orthogonally
off the span of `I`. The square of the covolume of their integer span is a principal minor
of the Gram matrix of the projected family. Equivalently, it is the ratio of the original
Gram minors on `J` and `I`. In particular, the covolumes multiply along a flag `I ⊆ M ⊆ J`.
-/

public section

open Finset Matrix Submodule ZLattice

namespace Module.Basis

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ E) {I M J : Finset ι}

/-- For fixed lower endpoint, all squared relative covolumes are principal minors of
a single Gram matrix. -/
theorem covolume_relativeBasis_sq (h : I ⊆ J) :
    covolume (span ℤ (Set.range (b.relativeBasis h))) ^ 2 =
      (gram ℝ fun i ↦ (span ℝ (b '' (I : Set ι)))ᗮ.starProjection (b i)).principalMinor
        (J \ I) := by
  rw [covolume_span_sq_eq_det_gram, principalMinor_def]
  congr 1
  ext i j
  simp only [submatrix_apply, gram_apply, Submodule.coe_inner, coe_relativeBasis_apply]

/-- A trivial interval has covolume one. -/
@[simp]
theorem covolume_relativeBasis_self (I : Finset ι) :
    covolume (span ℤ (Set.range (b.relativeBasis (Subset.rfl : I ⊆ I)))) = 1 := by
  apply (sq_eq_sq₀ (covolume_nonneg _ _) zero_le_one).mp
  rw [covolume_relativeBasis_sq, Finset.sdiff_self, principalMinor_empty, one_pow]

/-- Factoring the Gram determinant of a face from that of a larger face leaves the
squared covolume of the relative basis. -/
theorem principalMinor_gram_eq_mul_covolume_relativeBasis_sq (h : I ⊆ J) :
    (gram ℝ b).principalMinor J =
      (gram ℝ b).principalMinor I * covolume (span ℤ (Set.range (b.relativeBasis h))) ^ 2 := by
  let e : ↥I ⊕ ↥(J \ I) ≃ ↥J :=
    (Equiv.Finset.union I (J \ I) disjoint_sdiff).trans
      (Finset.equivOfEq (union_sdiff_of_subset h))
  have hu : span ℝ (Set.range fun i : I ↦ b i.val) = span ℝ (b '' (I : Set ι)) :=
    congrArg (span ℝ) (Set.image_eq_range b (I : Set ι)).symm
  rw [covolume_relativeBasis_sq, principalMinor_def, ← det_submatrix_equiv_self e,
    principalMinor_def, principalMinor_def]
  simp only [submatrix_gram]
  refine Eq.trans ?_ (det_gram_sumElim_eq_mul_det_gram_starProjection
    (fun i : I ↦ b i.val) (fun j : ↥(J \ I) ↦ b j.val) hu)
  congr 2
  funext i
  cases i <;> simp [e]

/-- The relative lattice covolume is multiplicative along a flag of coordinate subspaces. -/
theorem covolume_relativeBasis_mul (h : I ⊆ M) (h' : M ⊆ J) :
    covolume (span ℤ (Set.range (b.relativeBasis h))) *
        covolume (span ℤ (Set.range (b.relativeBasis h'))) =
      covolume (span ℤ (Set.range (b.relativeBasis (h.trans h')))) := by
  have hpos : 0 < (gram ℝ b).principalMinor I := by
    rw [principalMinor_def, submatrix_gram]
    exact (posDef_gram_of_linearIndependent
      (b.linearIndependent.comp (Subtype.val : I → ι) Subtype.val_injective)).det_pos
  apply (sq_eq_sq₀ (mul_nonneg (covolume_nonneg _ _) (covolume_nonneg _ _))
    (covolume_nonneg _ _)).mp
  apply mul_left_cancel₀ hpos.ne'
  rw [mul_pow, ← mul_assoc, ← principalMinor_gram_eq_mul_covolume_relativeBasis_sq,
    ← principalMinor_gram_eq_mul_covolume_relativeBasis_sq,
    ← principalMinor_gram_eq_mul_covolume_relativeBasis_sq]

end Module.Basis
