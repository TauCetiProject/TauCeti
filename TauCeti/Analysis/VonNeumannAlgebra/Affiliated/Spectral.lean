/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Affiliated
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Conj
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Conj
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral

/-!
# Spectral affiliation of self-adjoint partial operators

A measurable spectral integral is affiliated with a von Neumann algebra containing
every projection of its PVM. For a self-adjoint partial operator, affiliation is
equivalent to membership of every canonical spectral projection in the algebra.
These assertions concern the full partial operators and their original domains.

The affiliation predicate requires a dense domain, but not graph closedness.
Spectral integrals are closed by `TauCeti.ProjValMeasure.isClosed_spectralIntegral`;
self-adjoint operators are closed by `IsSelfAdjoint.isClosed`.

## References

* F. J. Murray and J. von Neumann, *On rings of operators*, Annals of Mathematics
  37 (1936), 116–229.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 5.5.
-/

public section

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A measurable spectral integral is affiliated with any von Neumann algebra containing
all projections of its PVM, on its complete second-moment domain. -/
theorem spectralIntegral_isAffiliated (P : ProjValMeasure X H) (M : VonNeumannAlgebra H)
    (hP : ∀ B hB, P.proj B hB ∈ M) {f : X → ℂ} (hf : Measurable f) :
    LinearPMap.IsAffiliated (P.spectralIntegral f hf) M := by
  refine (LinearPMap.isAffiliated_iff_forall_unitary_conj _ M).2
    ⟨P.dense_spectralIntegral_domain hf, fun u hu => ?_⟩
  have hconj : P.conj (Unitary.linearIsometryEquiv u) = P := by
    apply ProjValMeasure.ext
    intro B hB
    rw [conj_proj, Unitary.conjStarAlgEquiv_unitaryLinearIsometryEquiv,
      Unitary.conjStarAlgAut_apply]
    exact (VonNeumannAlgebra.mem_iff_forall_commutant_unitary_conj.mp (hP B hB))
      (u : H →L[ℂ] H) hu u.property
  rw [← P.spectralIntegral_conj (Unitary.linearIsometryEquiv u) hf, hconj]

end TauCeti.ProjValMeasure

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- A self-adjoint partial operator is affiliated with a von Neumann algebra exactly when
all of its canonical spectral projections belong to that algebra. -/
theorem isAffiliated_iff_spectralPVM_proj_mem (hA : IsSelfAdjoint A)
    (M : VonNeumannAlgebra H) :
    IsAffiliated A M ↔ ∀ B hB, (A.spectralPVM hA).proj B hB ∈ M := by
  constructor
  · intro h B hB
    apply VonNeumannAlgebra.mem_iff_forall_commutant_unitary_conj.mpr
    intro u hu huunitary
    let U : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨u, huunitary⟩
    have he : ((U : H ≃L[ℂ] H) : H ≃ₗ[ℂ] H) = U.toLinearEquiv := by
      apply LinearEquiv.ext
      intro x
      exact congrFun ((ContinuousLinearEquiv.coe_toLinearEquiv U.toContinuousLinearEquiv).trans
        ((LinearIsometryEquiv.coe_toContinuousLinearEquiv U).trans
          (LinearIsometryEquiv.coe_toLinearEquiv U).symm)) x
    have hAU : A.conj ((U : H ≃L[ℂ] H) : H ≃ₗ[ℂ] H) = A := by
      rw [he]
      exact h.conj_eq ⟨u, huunitary⟩ hu
    have hpair : (⟨A.conj ((U : H ≃L[ℂ] H) : H ≃ₗ[ℂ] H), hA.conj U⟩ :
        {T : H →ₗ.[ℂ] H // IsSelfAdjoint T}) = ⟨A, hA⟩ := Subtype.ext hAU
    have hpvm := congrArg
      (fun T : {T : H →ₗ.[ℂ] H // IsSelfAdjoint T} => T.val.spectralPVM T.property) hpair
    have htransport := spectralPVM_proj_conj hA U B hB
    rw [hpvm] at htransport
    simpa only [U, Unitary.conjStarAlgEquiv_unitaryLinearIsometryEquiv,
      Unitary.conjStarAlgAut_apply] using htransport.symm
  · intro hP
    have h := (A.spectralPVM hA).spectralIntegral_isAffiliated M hP
      Complex.continuous_ofReal.measurable
    simpa only [hA.spectralIntegral_ofReal_spectralPVM] using h

end LinearPMap
