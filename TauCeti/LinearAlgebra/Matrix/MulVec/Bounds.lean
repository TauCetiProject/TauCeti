/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
/-!
# Matrix-vector membership and remainder bounds

Matrix entries and vector coordinates in a nonunital subsemiring give a product in that
subsemiring. Membership in a ring-homomorphism range can be recovered with a supplied left
inverse whose entries also lie in the range. For complex vectors, component remainder bounds
give the sum of the entry norms times those bounds; zero entries require no estimate.

This contribution was aided by Muse Spark and Codex.
-/
public section
open scoped BigOperators Matrix
namespace Matrix

/-- Entries and coordinates in the image of a ring homomorphism give product coordinates
in the same image. -/
theorem exists_eq_map_mulVec {R K ι κ : Type*} [Semiring R] [Semiring K] [Fintype ι]
    (f : R →+* K) (A : Matrix κ ι K) (v : ι → K)
    (hA : ∀ j i, ∃ z : R, A j i = f z) (hv : ∀ i, ∃ z : R, v i = f z) :
    ∀ j, ∃ z : R, (A *ᵥ v) j = f z := by
  have ha : ∀ j i, A j i ∈ f.srange := by
    intro j i
    obtain ⟨z, hz⟩ := hA j i
    exact NonUnitalRingHom.mem_srange.mpr ⟨z, hz.symm⟩
  have hx : ∀ i, v i ∈ f.srange := by
    intro i
    obtain ⟨z, hz⟩ := hv i
    exact NonUnitalRingHom.mem_srange.mpr ⟨z, hz.symm⟩
  have h := mulVec_apply_mem (s := f.srange) ha hx
  intro j
  obtain ⟨z, hz⟩ := NonUnitalRingHom.mem_srange.mp (show (A *ᵥ v) j ∈ f.srange from h j)
  exact ⟨z, hz.symm⟩

/-- A matrix and a supplied left inverse with entries in the image of a ring homomorphism
make coordinatewise membership in that image equivalent before and after multiplication. -/
theorem forall_exists_eq_map_mulVec_iff {R K ι κ : Type*} [Semiring R] [Semiring K]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (f : R →+* K)
    (A : Matrix κ ι K) (B : Matrix ι κ K) (hBA : B * A = 1)
    (hA : ∀ j i, ∃ z : R, A j i = f z) (hB : ∀ i j, ∃ z : R, B i j = f z)
    (v : ι → K) : (∀ j, ∃ z : R, (A *ᵥ v) j = f z) ↔ ∀ i, ∃ z : R, v i = f z := by
  constructor
  · intro hv
    have h := exists_eq_map_mulVec f B (A *ᵥ v) hB hv
    simpa only [mulVec_mulVec, hBA, one_mulVec] using h
  · exact exists_eq_map_mulVec f A v hA

/-- A row-weighted sum only reads vector values at nonzero entries of that row. -/
theorem sum_mul_eq_of_eq_on_nonzero {R ι κ : Type*} [AddCommMonoid R] [MulZeroClass R]
    [Fintype ι] (A : Matrix κ ι R) (x y : ι → R) (j : κ)
    (h : ∀ i, A j i ≠ 0 → x i = y i) :
    (∑ i, A j i * x i) = ∑ i, A j i * y i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : A j i = 0
  · simp [hz]
  · rw [h i hz]

/-- Componentwise remainder bounds at nonzero entries bound the norm of a matrix-transformed
remainder by the row sum of the entry norms times those bounds. -/
theorem norm_mulVec_sub_le {R ι κ : Type*} [NonUnitalNormedRing R] [Fintype ι]
    (A : Matrix κ ι R) (x y : ι → R) (E : ι → ℝ) (j : κ)
    (h : ∀ i, A j i ≠ 0 → ‖x i - y i‖ ≤ E i) :
    ‖(A *ᵥ x) j - (A *ᵥ y) j‖ ≤ ∑ i, ‖A j i‖ * E i := by
  rw [← Pi.sub_apply, ← mulVec_sub, mulVec_apply_eq_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : A j i = 0
  · simp [hz]
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h i hz) (norm_nonneg _))

end Matrix
