/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.RealPath
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Semisimplicity on the character subgroup

At a point with zero additive coordinate, each regular function on the
powers is a finite sum of geometric sequences. A squarefree real polynomial
that vanishes on their bases annihilates the corresponding real matrix.
-/

public section

open Matrix Polynomial

namespace TauCeti.ExponentialPolynomial

private theorem Regular.exists_finite_aeval {f : Point → ℂ} (hf : Regular f)
    {z : Point} (hz : z.2.toAdd = 0) :
    ∃ s : Finset ℂ, ∀ p : ℝ[X], (∀ a ∈ s, aeval a p = 0) →
      ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : ℂ) * f (z ^ n) = 0 := by
  classical
  induction hf with
  | atom a q =>
    refine ⟨{(z.1 a : ℂ)}, fun p hp ↦ ?_⟩
    have he := hp _ (Finset.mem_singleton_self _)
    rw [aeval_eq_sum_range] at he
    simp only [Complex.real_smul] at he
    have ht (n : ℕ) : (z ^ n).2.toAdd = 0 := by rw [Prod.pow_snd]; simp [hz]
    simp only [Prod.pow_fst, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ht, ← mul_assoc,
      ← Finset.sum_mul, he, zero_mul]
  | add _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun p hp ↦ ?_⟩
    simp only [mul_add, Finset.sum_add_distrib, hs p (fun a ha ↦ hp a (Finset.mem_union_left t ha)),
      ht p (fun a ha ↦ hp a (Finset.mem_union_right s ha)), add_zero]

private theorem exists_squarefree_vanishing (s : Finset ℂ) :
    ∃ p : ℝ[X], Squarefree p ∧ ∀ a ∈ s, aeval a p = 0 := by
  classical
  have hn : ∏ a ∈ s, minpoly ℝ a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ minpoly.ne_zero (IsIntegral.of_finite ℝ a)
  obtain ⟨p, n, hp, -, hd⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  refine ⟨p, hp, fun a ha ↦ ?_⟩
  have h := aeval_eq_zero_of_dvd_aeval_eq_zero
    ((Finset.dvd_prod_of_mem (minpoly ℝ) ha).trans hd) (minpoly.aeval ℝ a)
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a regular family, a real matrix at a point with zero additive coordinate
acts semisimply on real column vectors. -/
theorem isSemisimple_of_snd_eq_zero {F : Point →* Matrix ι ι ℂ} (hf : IsRegularMatrixFamily F)
    {z : Point} (hz : z.2.toAdd = 0) {A : Matrix ι ι ℝ}
    (hA : Complex.ofRealHom.mapMatrix A = F z) :
    Module.End.IsSemisimple A.mulVecLin := by
  classical
  choose s hs using fun ij : ι × ι ↦
    ((isRegularMatrixFamily_iff.mp hf) ij.1 ij.2).exists_finite_aeval hz
  obtain ⟨p, hp, hv⟩ := exists_squarefree_vanishing (Finset.univ.biUnion s)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
  have he : aeval A p = 0 := by
    ext i j
    apply Complex.ofReal_injective
    have h := hs (i, j) p (fun a ha ↦ hv a (Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, ha⟩))
    have hm (n : ℕ) : F (z ^ n) = Complex.ofRealHom.mapMatrix (A ^ n) := by
      rw [map_pow F z, map_pow Complex.ofRealHom.mapMatrix, hA]
    simpa only [aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Matrix.zero_apply, Complex.ofReal_zero,
      hm, RingHom.mapMatrix_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe] using h
  have hlin : toLinAlgEquiv' A = A.mulVecLin := LinearMap.ext (toLinAlgEquiv'_apply A)
  rw [← hlin, aeval_algHom_apply, he, map_zero]

end TauCeti.ExponentialPolynomial
