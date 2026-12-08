/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Complex.Complexification

/-!
# Real invariant planes from nonreal eigenvalues

A nonreal eigenvalue of a real endomorphism gives an invariant real plane. The restriction to
that plane has precisely the eigenvalue and its complex conjugate, each with multiplicity one.
The restriction is similar to multiplication by the eigenvalue on the complex numbers viewed
as a real vector space. This is the two-dimensional deflation step in real Schur triangularization.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  Theorem 2.3.4, pp. 82–83.
-/

public section

open Module Module.End Polynomial TauCeti

namespace Complex

/-- Multiplication by a complex scalar on the real plane has the scalar and its conjugate as
characteristic roots, counted with multiplicity. -/
theorem aroots_charpoly_lsmul (z : ℂ) :
    ((Algebra.lsmul ℝ ℝ ℂ z).charpoly).aroots ℂ = {z, star z} := by
  have hmatrix : LinearMap.toMatrix basisOneI basisOneI (Algebra.lsmul ℝ ℝ ℂ z) =
      !![z.re, -z.im; z.im, z.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI, Algebra.lsmul_apply]
  have hpoly : (Algebra.lsmul ℝ ℝ ℂ z).charpoly.map (algebraMap ℝ ℂ) =
      (X - C z) * (X - C (star z)) := by
    have hadd : z + star z = (algebraMap ℝ ℂ) (z.re + z.re) := by
      simpa [two_mul] using Complex.add_conj z
    have hmul : z * star z = (algebraMap ℝ ℂ) (z.re * z.re - -z.im * z.im) := by
      simpa [Complex.normSq_apply] using Complex.mul_conj z
    rw [← LinearMap.charpoly_toMatrix _ basisOneI, hmatrix, Matrix.charpoly_fin_two,
      Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C]
    rw [← hadd, ← hmul, C_add, C_mul]
    ring
  rw [aroots_def, hpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
  simp

end Complex

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- If `z` is a nonreal characteristic root of `T`, there is an invariant real plane on which
the characteristic roots of `T` are exactly `z` and its conjugate, counted with multiplicity. -/
theorem exists_invariant_finrank_two_aroots_charpoly_restrict (T : E →ₗ[ℝ] E) {z : ℂ}
    (hz : z ∈ T.charpoly.aroots ℂ) (him : z.im ≠ 0) :
    ∃ (V : Submodule ℝ E) (hV : ∀ x ∈ V, T x ∈ V),
      finrank ℝ V = 2 ∧ (T.restrict hV).charpoly.aroots ℂ = {z, star z} := by
  have hchar : T.complexify.charpoly = T.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← charpoly_baseChange, ← arrowCongr_tensorEquivComplexification_baseChange,
      ← LinearEquiv.conj, LinearEquiv.charpoly_conj]
  have hroot : T.complexify.charpoly.IsRoot z :=
    isRoot_of_mem_roots (by simpa only [hchar, aroots_def] using hz)
  obtain ⟨v, hv⟩ := ((hasEigenvalue_iff_isRoot_charpoly _ _).mpr hroot).exists_hasEigenvector
  let f := (Complexification.reLm E).comp ((toSpanSingleton ℂ _ v).restrictScalars ℝ)
  have hf (c : ℂ) : f c = (c • v).re := by simp [f, toSpanSingleton_apply]
  have hcomm (c : ℂ) : T (f c) = f (z * c) := by
    simp only [hf, ← complexify_apply_re, map_smul, hv.apply_eq_smul, smul_smul, mul_comm]
  have hinj : Function.Injective f := by
    refine (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hre : (c • v).re = 0 := (hf c).symm.trans (mem_ker.mp hc)
    have him' : (c • v).im = 0 := by
      have hc' : f (z * c) = 0 := by rw [← hcomm, hf, hre, map_zero]
      rw [hf, ← smul_smul, Complexification.smul_re, hre, smul_zero, zero_sub, neg_eq_zero] at hc'
      exact (smul_eq_zero.mp hc').resolve_left him
    have hzero : c • v = 0 := Complexification.ext (by simpa using hre) (by simpa using him')
    simpa using (smul_eq_zero.mp hzero).resolve_right hv.2
  have hV : ∀ x ∈ range f, T x ∈ range f := by
    rintro _ ⟨c, rfl⟩
    exact ⟨z * c, (hcomm c).symm⟩
  let e := LinearEquiv.ofInjective f hinj
  have he : e.conj (Algebra.lsmul ℝ ℝ ℂ z) = T.restrict hV := by
    ext x
    obtain ⟨c, rfl⟩ := e.surjective x
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, restrict_apply, e,
      LinearEquiv.ofInjective_apply, Algebra.lsmul_apply, smul_eq_mul] using (hcomm c).symm
  exact ⟨range f, hV, e.finrank_eq.symm.trans Complex.finrank_real_complex, by
    rw [← he, LinearEquiv.charpoly_conj, Complex.aroots_charpoly_lsmul]⟩

end LinearMap
