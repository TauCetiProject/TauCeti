/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation.Basic
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Checks: discrete decomposition of `L²` of an adelic quotient

Let `G = Spec H` be an affine group of finite type over a number field `K` such that the quotient
`G(K) \ G(𝔸_K)¹` of the norm-one adelic points is compact. The general results on `L²(Γ \ G)` for a
cocompact discrete subgroup apply to it:

* `L²(G(K) \ G(𝔸_K)¹)` is a Hilbert direct sum of closed irreducible subrepresentations;
* among pairwise orthogonal subrepresentations of it, only finitely many are unitarily equivalent to
  a given irreducible unitary representation.

The Gelfand–Piatetski-Shapiro criterion also applies to the restriction of a representation to a
closed invariant subspace `N`, and then asks for compactness of the operators `π(f)` on `N` only.
-/

public section

open MeasureTheory MulAction TauCeti.AdelicPoints Topology
open scoped ContRepresentation

namespace TauCeti.Examples.RightTranslation

section Adelic

variable (K H : Type*) [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H] [MeasurableSpace (normOne K H)] [BorelSpace (normOne K H)]
  [CompactSpace (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H))]
  (ν : Measure (orbitRel.Quotient (rationalSubgroupOfNormOne K H) (normOne K H)))
  [SMulInvariantMeasure (normOne K H)ᵐᵒᵖ _ ν] [IsFiniteMeasure ν]

-- `L²(G(K) \ G(𝔸_K)¹)` decomposes discretely.
example : (lpRightTranslation (normOne K H) ℂ ℂ 2 ν).IsDiscretelyDecomposable :=
  Subgroup.isDiscretelyDecomposable_lpRightTranslation _

-- Each irreducible unitary representation is equivalent to finitely many orthogonal summands.
example {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ (normOne K H) W} (hσ : σ.IsUnitary)
    (hirr : σ.IsTopologicallyIrreducible)
    {s : Set (Subrepresentation
      (lpRightTranslation (normOne K H) ℂ ℂ 2 ν).toRepresentation)}
    (hs : s.Pairwise fun V V' ↦ V.toSubmodule ⟂ V'.toSubmodule) :
    {V ∈ s | σ.UnitarilyEquivalent (ContRepresentation.subrepresentation _ V.toSubmodule
      V.contRepresentation_apply_mem_toSubmodule)}.Finite := by
  have := Subgroup.finiteDimensional_contIntertwiningMap_lpRightTranslation
    (rationalSubgroupOfNormOne K H) (ν := ν) hσ hirr
  exact ContRepresentation.finite_setOf_unitarilyEquivalent _ σ hs

end Adelic

-- The criterion on a closed invariant subspace, such as a space of cusp forms.
example {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H}
    (hπ : π.IsUnitary) (hcont : ∀ v, Continuous fun g ↦ π g v) (N : Submodule ℂ H)
    [CompleteSpace N] (hN : ∀ g, ∀ v ∈ N, π g v ∈ N) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure]
    (h : ∀ U ∈ 𝓝 (1 : G), ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
      Function.support f ⊆ U ∧
        IsCompactOperator fun v : N ↦ ∫ g, (f g : ℂ) • π.subrepresentation N hN g v ∂μ) :
    (π.subrepresentation N hN).IsDiscretelyDecomposable :=
  (hπ.subrepresentation hN).isDiscretelyDecomposable fun _ ↦
    Set.image_univ ▸ ContRepresentation.exists_isCompactOperator_apply_ne_zero_of_integral
      (ContRepresentation.continuous_subrepresentation_apply hcont) μ h Filter.univ_mem

end TauCeti.Examples.RightTranslation
