/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Multiplication eigenvalues for zero-dimensional ideals

When the polynomial quotient is finite-dimensional over an algebraically closed field,
`MvPolynomial.hasEigenvalue_lmul_iff` identifies the `Module.End.HasEigenvalue` predicate
for multiplication by a polynomial class with attainment of its value on `MvPolynomial.zeroLocus`.
-/

public section

namespace MvPolynomial

/-- Over an algebraically closed field `K`, multiplication by the class of `f` in the
finite-dimensional quotient by `I` has eigenvalue `μ` exactly when `f` takes the value `μ`
at some point of `zeroLocus K I`. This is the eigenvalue theorem (Cox,
*Stickelberger and the Eigenvalue Theorem*, Theorem 1.1). -/
theorem hasEigenvalue_lmul_iff {σ K : Type*} [Field K] [IsAlgClosed K]
    (f : MvPolynomial σ K) (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (μ : K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
      ∃ a ∈ zeroLocus K I, eval a f = μ := by
  have heigen :
      (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
        ¬ IsUnit (algebraMap K (MvPolynomial σ K ⧸ I) μ - Ideal.Quotient.mk I f) := by
    simp only [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff,
      ← (Algebra.lmul K _).commutes, ← map_sub, Algebra.lmul_isUnit_iff]
  rw [heigen]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨M, hM, hmem⟩ := exists_max_ideal_of_mem_nonunits h
    let := Ideal.Quotient.field M
    let e : K ≃ₐ[K] ((MvPolynomial σ K ⧸ I) ⧸ M) :=
      AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral
    let φ := e.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ K M).comp (Ideal.Quotient.mkₐ K I))
    have heval : φ = aeval (φ ∘ X) := aeval_unique φ
    refine ⟨φ ∘ X, mem_zeroLocus_iff.mpr (fun p hp ↦ ?_), ?_⟩
    · simp only [← heval, φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · rw [← aeval_eq_eval, ← heval, eq_comm]
      simpa only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_sub, map_zero,
        Ideal.Quotient.mk_algebraMap, AlgEquiv.toAlgHom_apply, AlgEquiv.commutes,
        Algebra.algebraMap_self_apply, sub_eq_zero] using
        congrArg e.symm (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  · rintro ⟨a, ha, hf⟩ hu
    let g := Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha)
    have hgf : g (Ideal.Quotient.mk I f) = μ := by
      simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_eq_eval, hf] using
        DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval a) (mem_zeroLocus_iff.mp ha)) f
    exact not_isUnit_zero <| by
      simpa only [map_sub, g.commutes, Algebra.algebraMap_self_apply, hgf, sub_self] using hu.map g

end MvPolynomial
