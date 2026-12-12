/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Conj
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Conj

/-!
# Unitary transport of positive-part square roots

The positive-part square root of an arbitrary self-adjoint partial operator commutes with
unitary conjugation, including its full first-moment domain. This lets the root be transported
between Hilbert spaces while retaining the original vector and both domain witnesses.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Sections 4.3 and 5.3.
-/

public noncomputable section

namespace LinearPMap

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : H →ₗ.[ℂ] H}

/-- Unitary conjugation commutes with the full positive-part square root.
No positivity assumption is imposed on the original self-adjoint operator. -/
@[simp]
theorem _root_.IsSelfAdjoint.sqrtPosPart_conj (hA : IsSelfAdjoint A)
    (U : H ≃ₗᵢ[ℂ] K) :
    (A.conj ((U : H ≃L[ℂ] K) : H ≃ₗ[ℂ] K)).sqrtPosPart (hA.conj U) =
      (A.sqrtPosPart hA).conj ((U : H ≃L[ℂ] K) : H ≃ₗ[ℂ] K) := by
  rw [(hA.conj U).sqrtPosPart_eq_spectralIntegral_ofReal,
    hA.sqrtPosPart_eq_spectralIntegral_ofReal, spectralPVM_conj]
  exact (A.spectralPVM hA).spectralIntegral_conj U (by fun_prop)

/-- The transported root admits exactly the unitary images of vectors in the original
full first-moment domain, including vectors outside the domain of the original operator. -/
@[simp]
theorem _root_.IsSelfAdjoint.mem_sqrtPosPart_conj_domain_iff (hA : IsSelfAdjoint A)
    (U : H ≃ₗᵢ[ℂ] K) (y : K) :
    y ∈ ((A.conj ((U : H ≃L[ℂ] K) : H ≃ₗ[ℂ] K)).sqrtPosPart (hA.conj U)).domain ↔
      U.symm y ∈ (A.sqrtPosPart hA).domain := by
  rw [hA.sqrtPosPart_conj U]
  exact mem_conj_domain_iff

/-- The full transported root acts by the unitary image of the original root value.
The two explicit membership proofs can be chosen independently. -/
theorem _root_.IsSelfAdjoint.sqrtPosPart_conj_apply (hA : IsSelfAdjoint A)
    (U : H ≃ₗᵢ[ℂ] K) (y : K)
    (hy : y ∈ ((A.conj ((U : H ≃L[ℂ] K) : H ≃ₗ[ℂ] K)).sqrtPosPart (hA.conj U)).domain)
    (hx : U.symm y ∈ (A.sqrtPosPart hA).domain) :
    (A.conj ((U : H ≃L[ℂ] K) : H ≃ₗ[ℂ] K)).sqrtPosPart (hA.conj U) ⟨y, hy⟩ =
      U (A.sqrtPosPart hA ⟨U.symm y, hx⟩) := by
  have hc : y ∈ ((A.sqrtPosPart hA).conj ((U : H ≃L[ℂ] K) : H ≃ₗ[ℂ] K)).domain :=
    mem_conj_domain_iff.2 hx
  exact (LinearPMap.congr_fun (hA.sqrtPosPart_conj U) hy hc).trans (conj_apply ⟨y, hc⟩)

end LinearPMap
