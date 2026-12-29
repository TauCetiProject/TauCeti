/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact

/-!
# Gluing parallel sections of local homology

On a finite-dimensional Hausdorff manifold without boundary, a family of local homology classes
invariant under path transport is locally represented by a single relative class. In the
manifold dimension, it therefore glues uniquely over every
compact subset. For a compact manifold, this gives a unique absolute homology class with the
prescribed local values. For integral coefficients and a parallel family of local generators,
this is the existence and uniqueness argument for the fundamental class.

No connectedness assumption is needed: orientations may be chosen independently on components.
The comparison of homological orientations with tangent-space orientations, and the boundary
formula for manifolds with boundary, are separate matters.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and Theorem 3.26.
-/

public section

noncomputable section

open CategoryTheory Metric Module Set Topology

universe w

namespace TauCeti

variable {M E : Type w} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- A transport-invariant family of local homology classes is represented near every point by a
single relative class. This holds in every degree, not only in the dimension of the manifold. -/
theorem exists_mem_nhds_localHomologyRestriction_eq_of_invariant {Λ : Type*} [Ring Λ]
    (N : ModuleCat.{w} Λ) (k : ℕ)
    (α : ∀ x : M, (localHomology N {x} k : ModuleCat.{w} Λ))
    (hα : ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
      localHomologyTransport N M E k f (α x.as) = α y.as) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ β : (localHomology N U k : ModuleCat.{w} Λ),
      ∀ y (hy : y ∈ U), localHomologyRestriction N (singleton_subset_iff.2 hy) k β = α y := by
  -- A closed chart ball about `x`, on which the family is represented.
  obtain ⟨r, -, -, hUV, hU, β, hβ⟩ := exists_map_eq_of_transport
    (isChartConstant_localHomologyFunctor N k) (localHomologyTransport N M E k)
    (fun φ _ hK hKc hKφ _ _ γ hγ ↦
      localHomologyRestriction_comp_localHomologyTransport N φ hK hKc hKφ γ hγ k)
    isOpen_univ (s := fun y ↦ α y) (fun γ _ ↦ hα (Path.Homotopic.Quotient.mk γ)) ⟨x, mem_univ x⟩
  exact ⟨_, hU, β, hβ⟩

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- A parallel family of top-dimensional local classes glues uniquely over a compact subset.
The compatibility hypothesis is path transport, rather than the existence of local lifts. -/
theorem existsUnique_localHomologyRestriction_eq_of_invariant {n : ℕ}
    (hn : finrank ℝ E = n) {A : Set M} (hA : IsCompact A)
    (α : ∀ x : M, (localHomology N {x} n : ModuleCat.{w} Λ))
    (hα : ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
      localHomologyTransport N M E n f (α x.as) = α y.as) :
    ∃! γ : (localHomology N A n : ModuleCat.{w} Λ),
      ∀ x (hx : x ∈ A), localHomologyRestriction N (singleton_subset_iff.2 hx) n γ = α x := by
  refine existsUnique_localHomologyRestriction_eq_of_isCompact N hn hA α fun x _ ↦ ?_
  obtain ⟨U, hU, β, hβ⟩ :=
    exists_mem_nhds_localHomologyRestriction_eq_of_invariant N n α hα x
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, β, fun y hy _ ↦ hβ y hy⟩

/-- On a compact manifold, a parallel family of top-dimensional local classes is the family of
local values of exactly one absolute singular homology class under
`singularHomologyToLocalHomology`. -/
theorem existsUnique_singularHomology_localHomologyRestriction_eq_of_invariant [CompactSpace M]
    {n : ℕ} (hn : finrank ℝ E = n)
    (α : ∀ x : M, (localHomology N {x} n : ModuleCat.{w} Λ))
    (hα : ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
      localHomologyTransport N M E n f (α x.as) = α y.as) :
    ∃! γ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ),
      ∀ x : M, singularHomologyToLocalHomology N x n γ = α x := by
  obtain ⟨β, hβ, huniq⟩ :=
    existsUnique_localHomologyRestriction_eq_of_invariant N hn isCompact_univ α hα
  let e := asIso ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
    (C := ModuleCat.{w} Λ) N n)
  refine ⟨e.inv β, fun x ↦ (singularHomologyToLocalHomology_apply N x _).trans ?_, fun δ hδ ↦ ?_⟩
  · have he : ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
        (C := ModuleCat.{w} Λ) N n).hom (e.inv β) = β := e.inv_hom_id_apply β
    rw [he]
    exact hβ x (mem_univ x)
  · apply (ModuleCat.mono_iff_injective e.hom).1 inferInstance
    exact (huniq (e.hom δ)
      (fun x _ ↦ (singularHomologyToLocalHomology_apply N x δ).symm.trans (hδ x))).trans
      (e.inv_hom_id_apply β).symm

end TauCeti
