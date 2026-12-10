/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Simplex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sobolev traces on simplex facets

The trace on the closed facet of a full-dimensional simplex is a bounded linear
map from the first-order Sobolev space of its interior into the facet's Lᵖ space
for normalized Hausdorff measure. This gives the face values used in averaged
finite element interpolation, without requiring pointwise values of a Sobolev
function on the boundary.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Theorem 1.5.1.3.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace TauCeti
open scoped ENNReal

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}

omit [FiniteDimensional ℝ F] in
private theorem isBounded_cellInterior (K : Simplex ℝ F (n + 1)) :
    IsBounded (Opens.interior K.closedInterior : Set F) := by
  rw [Opens.coe_interior]
  exact K.isCompact_closedInterior.isBounded.subset interior_subset

variable [MeasurableSpace F] [BorelSpace F]
  {μ : Measure F} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The trace onto a closed facet of a full-dimensional simplex of dimension n + 1,
for 1 ≤ p < ∞, using normalized Hausdorff measure on the facet. -/
def facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) :
    W1p μ (Opens.interior K.closedInterior) p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (K.faceOpposite i).closedInterior) :=
  letI := nontrivial_of_finrank_eq_succ hF
  (Lp.restrictOfSubsetL (t := frontier (Opens.interior K.closedInterior : Set F))
    (by simpa only [Opens.coe_interior] using
      K.closedInterior_faceOpposite_subset_frontier_interior_closedInterior hF i)).comp
    (W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
      (by simpa only [Opens.coe_interior] using K.isLipschitzDomain_interior_closedInterior hF)
      (isBounded_cellInterior K))

/-- On the closed facet, the facet trace agrees almost everywhere with the trace on the
frontier of the open cell. -/
theorem coeFn_facetTrace (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    (hp : p ≠ ⊤) (i : Fin (n + 2)) (u : W1p μ (Opens.interior K.closedInterior) p) :
    letI := nontrivial_of_finrank_eq_succ hF
    K.facetTrace hF hp i u =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict
      (K.faceOpposite i).closedInterior]
      W1p.frontierTraceOfIsLipschitzDomain (E := EuclideanSpace ℝ (Fin n)) hp
        (by simpa only [Opens.coe_interior] using K.isLipschitzDomain_interior_closedInterior hF)
        (by
          rw [Opens.coe_interior]
          exact K.isCompact_closedInterior.isBounded.subset interior_subset) u := by
  rw [facetTrace, ContinuousLinearMap.comp_apply]
  exact Lp.coeFn_restrictOfSubsetL _ _

/-- The facet trace of a Sobolev function represented by a continuous function up to the
boundary of the cell agrees almost everywhere on the facet with that function, for 1 ≤ p < ∞. -/
theorem facetTrace_ae_eq_of_continuousOn (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2))
    {u : W1p μ (Opens.interior K.closedInterior) p} {f : F → ℝ}
    (hf : ContinuousOn f (closure (interior K.closedInterior)))
    (hu : W1p.value u =ᵐ[μ.restrict (interior K.closedInterior)] f) :
    K.facetTrace hF hp i u =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict
      (K.faceOpposite i).closedInterior] f := by
  let := nontrivial_of_finrank_eq_succ hF
  have htrace := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn
    (E := EuclideanSpace ℝ (Fin n)) hp
    (by simpa only [Opens.coe_interior] using K.isLipschitzDomain_interior_closedInterior hF)
    (isBounded_cellInterior K) (u := u)
    (by simpa only [Opens.coe_interior] using hf)
    (by simpa only [Opens.coe_interior] using hu)
  exact (K.coeFn_facetTrace hF hp i u).trans
    (ae_restrict_of_ae_restrict_of_subset
      (by simpa only [Opens.coe_interior] using
        K.closedInterior_faceOpposite_subset_frontier_interior_closedInterior hF i) htrace)

/-- If the open cell lies in an open domain and a closed facet lies in the domain's frontier,
the facet trace of the restriction of any zero-boundary Sobolev function on the domain vanishes,
for 1 ≤ p < ∞. -/
theorem facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) (i : Fin (n + 2)) {Ω : Opens F}
    (hK : Opens.interior K.closedInterior ≤ Ω)
    (hface : (K.faceOpposite i).closedInterior ⊆ frontier (Ω : Set F))
    {u : W1p μ Ω p} (hu : u ∈ w1p0Submodule μ Ω p) :
    K.facetTrace hF hp i (W1p.restrictL hK u) = 0 := by
  let T := (K.facetTrace (μ := μ) hF hp i).comp (W1p.restrictL hK)
  have hT : ∀ (v : W1p μ Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value v =ᵐ[μ.restrict (Ω : Set F)] f →
      T v =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (K.faceOpposite i).closedInterior] f := by
    intro v f hf hv
    have hs : interior K.closedInterior ⊆ (Ω : Set F) := by
      simpa only [← Opens.coe_interior] using SetLike.coe_subset_coe.mpr hK
    simp only [T, ContinuousLinearMap.comp_apply]
    exact K.facetTrace_ae_eq_of_continuousOn hF hp i (hf.mono (closure_mono hs))
      ((W1p.value_restrictL_ae hK v).trans (ae_restrict_of_ae_restrict_of_subset hs hv))
  have hker := W1p.w1p0Submodule_le_ker_of_ae_mem_frontier
    ((ae_restrict_mem (K.faceOpposite i).isCompact_closedInterior.isClosed.measurableSet).mono
      fun _ hx ↦ hface hx) hT hu
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, T,
    ContinuousLinearMap.comp_apply] using hker

end Affine.Simplex
