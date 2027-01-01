/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.Unitary.DiscreteDecomposition

/-!
# Discreteness of the cuspidal spectrum

Let `𝒢` be a second countable locally compact Hausdorff group, `Γ` a closed subgroup, and `ν` a
nonzero finite right invariant measure on `Γ \ 𝒢`. Suppose that the right convolution operators
`R(f) u = ∫ g, f g • R(g) u ∂μ` take cuspidal classes to bounded functions, with
`|R(f) u| ≤ C ‖u‖₂`. Then the cuspidal subspace of `L²(Γ \ 𝒢, ν)` is a Hilbert direct sum of closed
irreducible subrepresentations, each isomorphism class occurring with finite multiplicity. This file
contains this deduction, which is the last step of the theorem of Gelfand and Piatetski-Shapiro; the
bounds themselves are a hypothesis. When `Γ \ 𝒢` is compact, the decomposition holds
unconditionally.

Both are instances of results on closed invariant subspaces of `L²(Γ \ 𝒢)`, in
`TauCeti/RepresentationTheory/Automorphic/RightTranslation.lean`. By these the bound is only at
issue outside a compact subset of `Γ \ 𝒢`, which may depend on `f`. It is there that cuspidality
enters, through the geometry of `Γ \ 𝒢` near infinity. The hypothesis is
`Subgroup.HasConvolutionBounds`, for the cuspidal subspace. It is verified in
`TauCeti/RepresentationTheory/Automorphic/CuspidalSpectrum/ConvolutionBounds.lean` for groups in
which the unipotent radicals are contracted near infinity, and in
`TauCeti/RepresentationTheory/Automorphic/GeneralLinear/Cuspidal/Spectrum.lean` for `GLₙ` over `ℚ`.

## Main results

* `Subgroup.HasConvolutionBounds.isDiscretelyDecomposable_cuspidalLpRightTranslation`,
  `Subgroup.HasConvolutionBounds.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation`:
  the cuspidal subspace decomposes discretely, with finite multiplicities, if such bounds hold on it
  for functions `f` of arbitrarily small support.
* `Subgroup.isDiscretelyDecomposable_cuspidalLpRightTranslation`,
  `Subgroup.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation`: this is so if
  `Γ \ 𝒢` is compact.

## References

* I. M. Gelfand, M. I. Graev and I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapters 1 and 3.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.6.
-/

public section

open MeasureTheory Measure MulAction TauCeti
open scoped ContRepresentation

namespace Subgroup

variable {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢]
  (Γ : Subgroup 𝒢) [IsClosed (Γ : Set 𝒢)]
  {ν : Measure (orbitRel.Quotient Γ 𝒢)} [IsFiniteMeasure ν] [NeZero ν]
  [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient Γ 𝒢) ν]
  {ι : Type*} {N : ι → Subgroup 𝒢} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

section Criterion

variable {Γ} {μ : Measure 𝒢} [μ.IsHaarMeasure]
  (h : Γ.HasConvolutionBounds μ (Γ.cuspidalLp ℂ 2 ν N ℂ))

include h

/-- **Discreteness of the cuspidal spectrum, given convolution bounds.** Let `ν` be finite, and
suppose that the cuspidal subspace of `L²(Γ \ 𝒢)` has convolution bounds: there are nonzero
functions `f ≥ 0` of arbitrarily small support, continuous of compact support, for which the values
of `R(f) u`, for `u` cuspidal, are bounded by a multiple of the `L²` norm of `u` outside some
compact subset of `Γ \ 𝒢`. Then the cuspidal subspace is a Hilbert direct sum of closed irreducible
subrepresentations. -/
theorem HasConvolutionBounds.isDiscretelyDecomposable_cuspidalLpRightTranslation :
    (Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ).IsDiscretelyDecomposable := by
  rw [cuspidalLpRightTranslation_eq_subrepresentation]
  exact h.isDiscretelyDecomposable _

/-- **Finite multiplicities in the cuspidal spectrum, given convolution bounds.** If `ν` is finite
and the cuspidal subspace of `L²(Γ \ 𝒢)` has convolution bounds, then every irreducible unitary
representation of `𝒢` has finite multiplicity in the cuspidal subspace: the space of continuous
intertwining maps is finite dimensional. -/
theorem HasConvolutionBounds.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ 𝒢 W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ) := by
  rw [cuspidalLpRightTranslation_eq_subrepresentation]
  exact h.finiteDimensional_contIntertwiningMap _ hσ hirr

end Criterion

section Compact

variable [CompactSpace (orbitRel.Quotient Γ 𝒢)]

/-- If `Γ \ 𝒢` is compact, the cuspidal subspace of `L²(Γ \ 𝒢)` is a Hilbert direct sum of closed
irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_cuspidalLpRightTranslation :
    (Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ).IsDiscretelyDecomposable := by
  rw [cuspidalLpRightTranslation_eq_subrepresentation]
  exact Γ.isDiscretelyDecomposable_subrepresentation_lpRightTranslation _

/-- If `Γ \ 𝒢` is compact, every irreducible unitary representation of `𝒢` has finite multiplicity
in the cuspidal subspace of `L²(Γ \ 𝒢)`. -/
theorem finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ 𝒢 W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL Γ.cuspidalLpRightTranslation ℂ 2 ν N ℂ) := by
  rw [cuspidalLpRightTranslation_eq_subrepresentation]
  exact Γ.finiteDimensional_contIntertwiningMap_subrepresentation_lpRightTranslation _ hσ hirr

end Compact

end Subgroup
