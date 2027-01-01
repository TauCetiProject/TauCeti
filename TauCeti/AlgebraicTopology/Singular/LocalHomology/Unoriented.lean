/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Components
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# The fundamental class of a closed manifold without orientation

Let `K` be a Dedekind-finite ring whose only unit is `1`, such as `ZMod 2`. Every compact Hausdorff
`n`-manifold `M` has exactly one fundamental class in `Hₙ(M; K)`
(`TauCeti.existsUnique_isFundamentalClass_of_subsingleton_units`), and no orientation is needed.
This file names it, `TauCeti.unorientedFundamentalClass K n M`, for manifolds modelled on `ℝⁿ`. It
is preserved by homeomorphisms, the class of a disjoint union is the sum of the two classes, and it
is nonzero when `M` is nonempty.

If `M` is the boundary of a compact manifold `X` and is collared, its class is zero in `Hₙ(X; K)`
(`TauCeti.singularHomologyMap_subtypeVal_unorientedFundamentalClass_eq_zero`): it is the image under
the connecting homomorphism of the fundamental class of `X` relative to its boundary. This is what
makes the fundamental class an invariant of bordism.

## Main definitions and results

* `TauCeti.unorientedFundamentalClass`: the fundamental class with coefficients in `K`.
* `TauCeti.IsFundamentalClass.eq_unorientedFundamentalClass`: it is the only fundamental class.
* `TauCeti.singularHomologyMap_unorientedFundamentalClass`: homeomorphisms preserve it.
* `TauCeti.unorientedFundamentalClass_sum`: the fundamental class of a disjoint union.
* `TauCeti.singularHomologyMap_subtypeVal_unorientedFundamentalClass_eq_zero`: the fundamental class
  of a boundary is zero in the homology of the manifold which it bounds.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3,
  Theorem 3.26 and the discussion of manifolds with boundary.
-/

public section

noncomputable section

open Set Topology ContinuousMap

universe w

namespace TauCeti

section Closed

variable (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ] (n : ℕ)
  (M : Type w) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The charts of `M` with values in a copy of `ℝⁿ` in the universe of `M`, as the theorems on local
homology require. -/
@[instance_reducible]
private def liftedChartedSpace : ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n))) M :=
  ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) M (by simp)

variable [T2Space M] [CompactSpace M]

private theorem existsUnique_isFundamentalClass :
    ∃! μ : ((singularChains K).obj (TopCat.of M)).homology n,
      IsFundamentalClass (N := ModuleCat.of K K) μ :=
  let _ := liftedChartedSpace n M
  existsUnique_isFundamentalClass_of_subsingleton_units K
    (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (by simp)

/-- **The fundamental class of a closed manifold without orientation.** Let `M` be a compact
Hausdorff `n`-manifold modelled on `ℝⁿ`, and let `K` be a Dedekind-finite ring whose only unit is
`1`, such as `ZMod 2`. This is the unique class in `Hₙ(M; K)` which generates the local homology at
every point. -/
def unorientedFundamentalClass : ((singularChains K).obj (TopCat.of M)).homology n :=
  (existsUnique_isFundamentalClass K n M).choose

/-- The class `TauCeti.unorientedFundamentalClass` is fundamental. -/
theorem isFundamentalClass_unorientedFundamentalClass :
    IsFundamentalClass (N := ModuleCat.of K K) (unorientedFundamentalClass K n M) :=
  (existsUnique_isFundamentalClass K n M).choose_spec.1

variable {K n M}

/-- Every fundamental class with coefficients in `K` is `TauCeti.unorientedFundamentalClass`. -/
theorem IsFundamentalClass.eq_unorientedFundamentalClass
    {μ : ((singularChains K).obj (TopCat.of M)).homology n}
    (hμ : IsFundamentalClass (N := ModuleCat.of K K) μ) : μ = unorientedFundamentalClass K n M :=
  (existsUnique_isFundamentalClass K n M).unique hμ
    (isFundamentalClass_unorientedFundamentalClass K n M)

/-- The fundamental class of a nonempty closed manifold is not zero. -/
theorem unorientedFundamentalClass_ne_zero [Nontrivial K] [Nonempty M] :
    unorientedFundamentalClass K n M ≠ 0 := fun h ↦
  let _ := liftedChartedSpace n M
  not_isFundamentalClass_zero (M := M) (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) (n := n)
    (by simp) (ModuleCat.of K K) (h ▸ isFundamentalClass_unorientedFundamentalClass K n M)

variable {N : Type w} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [T2Space N]
  [CompactSpace N]

/-- A homeomorphism of closed manifolds carries the fundamental class to the fundamental class. -/
@[simp]
theorem singularHomologyMap_unorientedFundamentalClass (e : M ≃ₜ N) :
    singularHomologyMap K n e.toContinuousMap (unorientedFundamentalClass K n M) =
      unorientedFundamentalClass K n N :=
  ((isFundamentalClass_unorientedFundamentalClass K n M).map_homeomorph
    e).eq_unorientedFundamentalClass

variable (K n M N) in
/-- **The fundamental class of a disjoint union** of closed manifolds is the sum of the images of
the two fundamental classes. -/
theorem unorientedFundamentalClass_sum :
    unorientedFundamentalClass K n (M ⊕ N) =
      singularHomologyMap K n ⟨Sum.inl, continuous_inl⟩ (unorientedFundamentalClass K n M) +
        singularHomologyMap K n ⟨Sum.inr, continuous_inr⟩ (unorientedFundamentalClass K n N) :=
  ((isFundamentalClass_unorientedFundamentalClass K n M).map_inl_add_map_inr
    (isFundamentalClass_unorientedFundamentalClass K n N)).eq_unorientedFundamentalClass.symm

end Closed

section Boundary

variable (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ] {n : ℕ}
  {X U : Type w} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
  {B : Set X} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [CompactSpace B]

/-- **The fundamental class of a boundary bounds.** Let `X` be a compact Hausdorff space and `B` a
collared closed `n`-manifold in `X` whose complement is an `(n + 1)`-manifold, the image of an open
embedding `ι : U → X`. For instance, `X` is a compact manifold with boundary `B`. Then the
fundamental class of `B`, with coefficients in a Dedekind-finite ring whose only unit is `1`, is
zero in `Hₙ(X; K)`. -/
theorem singularHomologyMap_subtypeVal_unorientedFundamentalClass_eq_zero {ι : U → X}
    (hι : IsOpenEmbedding ι) (hιB : range ι = Bᶜ) (hB : IsCollared (Subtype.val : B → X)) :
    singularHomologyMap K n (ContinuousMap.subtypeVal B) (unorientedFundamentalClass K n B) =
      0 := by
  obtain rfl : B = (range ι)ᶜ := by rw [hιB, compl_compl]
  have : T2Space U := hι.isEmbedding.t2Space
  let _ := liftedChartedSpace (n + 1) U
  -- The class of `X` relative to `B`; its boundary is the fundamental class of `B`.
  obtain ⟨γ, hγ, -⟩ := existsUnique_span_localHomologyRestriction_range_eq_top (n := n + 1)
    (E := ULift.{w} (EuclideanSpace ℝ (Fin (n + 1)))) (f := (Subtype.val : ↥(range ι)ᶜ → X))
    (by simp) hι (by rw [Subtype.range_coe, compl_compl]) K hB
  have hδ := isFundamentalClass_singularHomologyδ_of_forall_span_eq_top (ModuleCat.of K K) hB
    (γ := γ) (by rintro _ ⟨x, rfl⟩; exact hγ x)
  rw [← hδ.eq_unorientedFundamentalClass]
  -- Two consecutive maps in the long exact sequence of the pair compose to zero. The map of the
  -- pair `(X, B)` is by definition the inclusion of `B`.
  exact CategoryTheory.ConcreteCategory.congr_hom ((TopPair.ofSubset (X := TopCat.of X)
    (range ι)ᶜ).singularHomologyδ_comp (ModuleCat.of K K) (n + 1) n rfl) γ

end Boundary

end TauCeti
