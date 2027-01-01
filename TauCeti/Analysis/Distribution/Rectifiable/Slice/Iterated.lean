/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Slice.Iterated
public import TauCeti.Analysis.Distribution.Rectifiable.Integral.Basic
import TauCeti.Analysis.Distribution.Rectifiable.Measurable
import TauCeti.Analysis.Distribution.Rectifiable.Slice.Basic

/-!
# Iterated slices of integral currents

Let `T` be a current of degree `k + r` on an open subset `Ω` of a Euclidean space, and let
`u₀, …, u_{r - 1}` be real functions. If `T` is locally integral and the functions are locally
Lipschitz on `Ω`, then the ordered iterated slice `⟨T, (u₀, …, u_{r - 1}), y⟩`
(`Distribution.iteratedSlice`) is a locally integral `k`-current for almost every `y ∈ ℝʳ`. If `T`
is an integral current and the functions are Lipschitz on `Ω`, almost every iterated slice is an
integral current.

For one function this is the theorem on slices of integral currents. It passes to several functions
by Fubini's theorem, since the levels `y` at which the iterated slice is integral form a
null-measurable set (`Distribution.nullMeasurableSet_isLocallyIntegral`).

## Main declarations

* `Distribution.IsLocallyIntegral.ae_isLocallyIntegral_iteratedSlice`,
  `Distribution.IsIntegralCurrent.ae_isIntegralCurrent_iteratedSlice`,
  `Distribution.IsCompactlySupportedIntegralCurrent.ae_isCompactlySupportedIntegralCurrent_iteratedSlice`:
  almost every iterated slice of a current of one of the three classes of integral currents belongs
  to the same class.

## References

* H. Federer, *Geometric Measure Theory*, §4.2.1 (slicing normal currents by a Lipschitz
  function).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §4 (slicing).
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions NNReal

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k r n : ℕ}
  {T : 𝓓(Ω, V [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ℝ} {u : Fin r → V → ℝ}

/-- **Almost every iterated slice of a locally integral current is locally integral.** If `T` is a
locally integral current of degree `k + r` and the functions `uᵢ` are locally Lipschitz on `Ω`, then
`⟨T, u, y⟩` is a locally integral `k`-current for almost every `y ∈ ℝʳ`. -/
theorem IsLocallyIntegral.ae_isLocallyIntegral_iteratedSlice (hT : IsLocallyIntegral T)
    (h : k + r = n) (hu : ∀ i, LocallyLipschitzOn (Ω : Set V) (u i)) :
    ∀ᵐ y, IsLocallyIntegral (iteratedSlice h T u y) :=
  ae_iteratedSlice_of_ae_slice (P := fun {_} S ↦ IsLocallyIntegral S)
    (fun _ _ ↦ nullMeasurableSet_isLocallyIntegral) h hT
    fun i _ _ hS ↦ hS.ae_isLocallyIntegral_slice (hu i)

/-- **Almost every iterated slice of an integral current is an integral current.** If `T` is an
integral current of degree `k + r` and the functions `uᵢ` are Lipschitz on `Ω`, then `⟨T, u, y⟩` is
an integral `k`-current for almost every `y ∈ ℝʳ`. -/
theorem IsIntegralCurrent.ae_isIntegralCurrent_iteratedSlice (hT : IsIntegralCurrent T)
    (h : k + r = n) {L : Fin r → ℝ≥0} (hu : ∀ i, LipschitzOnWith (L i) (u i) Ω) :
    ∀ᵐ y, IsIntegralCurrent (iteratedSlice h T u y) :=
  ae_iteratedSlice_of_ae_slice (P := fun {_} S ↦ IsIntegralCurrent S)
    (fun _ _ ↦ nullMeasurableSet_isIntegralCurrent) h hT
    fun i _ _ hS ↦ hS.ae_isIntegralCurrent_slice (hu i)

/-- **Almost every iterated slice of a compactly supported integral current is one.** Only local
Lipschitz bounds for the functions `uᵢ` on `Ω` are needed. -/
theorem IsCompactlySupportedIntegralCurrent.ae_isCompactlySupportedIntegralCurrent_iteratedSlice
    (hT : IsCompactlySupportedIntegralCurrent T) (h : k + r = n)
    (hu : ∀ i, LocallyLipschitzOn (Ω : Set V) (u i)) :
    ∀ᵐ y, IsCompactlySupportedIntegralCurrent (iteratedSlice h T u y) := by
  filter_upwards [hT.isLocallyIntegral.ae_isLocallyIntegral_iteratedSlice h hu] with y hy
  have hsub := dsupport_iteratedSlice_subset_dsupport h T u y
  exact hy.isCompactlySupportedIntegralCurrent
    (hT.isCompact_dsupport.of_isClosed_subset isClosed_dsupport hsub) (hsub.trans hT.dsupport_subset)

end Distribution
