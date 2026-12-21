/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
import TauCeti.Analysis.VonNeumannAlgebra.Affiliated.Spectral

/-!
# Bounded commutants on maximal spectral domains

`intertwines_spectralIntegral_of_commute` turns commutation with every measurable-set
projection into `LinearPMap.Intertwines` on the original maximal spectral domain.
Its `mem_domain` field admits the transformed vector; its `apply_eq` field then
identifies the original spectral action. Both fields concern the original partial map.

The bounded map preserves the maximal domain and commutes with the spectral integral there.
This is forward domain preservation: the domain need not equal its inverse image under the
bounded map. For example, the zero map has the whole Hilbert space as that inverse image,
even when the original maximal spectral domain is proper.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 5.5.
-/

public noncomputable section

open scoped Pointwise

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded projection commutant intertwines the original maximal spectral integral.
Use `mem_domain` for domain admission and `apply_eq` for the resulting action identity. -/
theorem intertwines_spectralIntegral_of_commute (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (T : H →L[ℂ] H)
    (hT : ∀ B hB, Commute T (P.proj B hB)) :
    (P.spectralIntegral f hf).Intertwines (P.spectralIntegral f hf) T := by
  let S : Set (H →L[ℂ] H) := {a | ∃ B, ∃ hB : MeasurableSet B, a = P.proj B hB}
  have hS : star S ⊆ S := by
    intro a ha
    rcases Set.mem_star.1 ha with ⟨B, hB, h⟩
    refine ⟨B, hB, ?_⟩
    rw [← star_star a, h, (P.isSelfAdjoint_proj B hB).star_eq]
  have hP : ∀ B hB, P.proj B hB ∈ VonNeumannAlgebra.adjoin S :=
    fun B hB => VonNeumannAlgebra.subset_adjoin S ⟨B, hB, rfl⟩
  have hmem : T ∈ (VonNeumannAlgebra.adjoin S).commutant := by
    apply (VonNeumannAlgebra.mem_commutant_adjoin_iff_of_star_subset hS).2
    rintro a ⟨B, hB, rfl⟩
    exact (hT B hB).eq.symm
  exact LinearPMap.IsAffiliated.intertwines_of_mem_commutant
    (P.isAffiliated_spectralIntegral (VonNeumannAlgebra.adjoin S) hP hf) hmem

end TauCeti.ProjValMeasure
