/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Affiliated
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Conj
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic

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
theorem isAffiliated_spectralIntegral (P : ProjValMeasure X H) (M : VonNeumannAlgebra H)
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
theorem isAffiliated_iff_forall_spectralPVM_proj_mem (hA : IsSelfAdjoint A)
    (M : VonNeumannAlgebra H) :
    IsAffiliated A M ↔ ∀ B hB, (A.spectralPVM hA).proj B hB ∈ M := by
  rw [isAffiliated_iff_forall_mem_commutant]
  constructor
  · rintro ⟨_, h⟩ B hB
    have hcomm : (A.spectralPVM hA).proj B hB ∈ M.commutant.commutant := by
      apply VonNeumannAlgebra.mem_commutant_iff.mpr
      intro b hb
      exact ((hA.intertwines_iff_forall_commute_spectralPVM_proj b).mp (h b hb) B hB).eq.symm
    simpa only [VonNeumannAlgebra.commutant_commutant] using hcomm
  · intro hP
    refine ⟨hA.dense_domain, fun b hb => ?_⟩
    apply (hA.intertwines_iff_forall_commute_spectralPVM_proj b).mpr
    intro B hB
    have hcomm : (A.spectralPVM hA).proj B hB ∈ M.commutant.commutant := by
      simpa only [VonNeumannAlgebra.commutant_commutant] using hP B hB
    exact (commute_iff_eq _ _).mpr ((VonNeumannAlgebra.mem_commutant_iff.mp hcomm b hb).symm)

end LinearPMap
