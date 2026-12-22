/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts

/-!
# The parts of the spectrum of a closed operator

The point, continuous and residual spectra of a partial linear map are defined in
`TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts`. For a closed operator on a
Banach space they cover the spectrum (`LinearPMap.IsClosed.spectrum_eq_union`): by the closed
graph theorem a bijective shift has a bounded inverse
(`LinearPMap.IsClosed.mem_continuousResolventSet_iff_bijective`), so a point of the spectrum whose
shift is injective has a shift that is not surjective. Together with the resolvent set they cover
the scalars (`LinearPMap.IsClosed.continuousResolventSet_union_eq_univ`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, Chapter 2.
* T. Kato, *Perturbation Theory for Linear Operators*, Section III.6.
-/

public section

open Set

namespace LinearPMap

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {A : X →ₗ.[𝕜] X}

/-- **The parts of the spectrum of a closed operator.** For a closed partial linear map on a
Banach space, the spectrum is the union of the point, continuous and residual spectra. -/
theorem IsClosed.spectrum_eq_union (hA : A.IsClosed) :
    A.spectrum = A.pointSpectrum ∪ A.continuousSpectrum ∪ A.residualSpectrum := by
  refine Subset.antisymm (fun z hz ↦ ?_) (union_subset (union_subset
    pointSpectrum_subset_spectrum continuousSpectrum_subset_spectrum)
    residualSpectrum_subset_spectrum)
  rw [mem_spectrum_iff, hA.mem_continuousResolventSet_iff_bijective] at hz
  by_cases hi : Function.Injective fun x : A.domain ↦ z • (x : X) - A x
  · by_cases hd : DenseRange fun x : A.domain ↦ z • (x : X) - A x
    · exact Or.inl (Or.inr (mem_continuousSpectrum_iff.2 ⟨hi, hd, fun hs ↦ hz ⟨hi, hs⟩⟩))
    · exact Or.inr (mem_residualSpectrum_iff.2 ⟨hi, hd⟩)
  · exact Or.inl (Or.inl (mem_pointSpectrum_iff.2 hi))

/-- For a closed partial linear map on a Banach space, the resolvent set and the point,
continuous and residual spectra cover the scalars. -/
theorem IsClosed.continuousResolventSet_union_eq_univ (hA : A.IsClosed) :
    A.continuousResolventSet ∪ (A.pointSpectrum ∪ A.continuousSpectrum ∪ A.residualSpectrum) =
      univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ A.continuousResolventSet
  · exact Or.inl hz
  · exact Or.inr (hA.spectrum_eq_union ▸ (A.mem_spectrum_iff z).2 hz)

end LinearPMap
