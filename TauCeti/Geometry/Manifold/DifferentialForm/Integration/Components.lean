/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Topology.Sets.Opens

/-!
# Integration over a finite open partition

The integral of a top form over an oriented manifold is additive over a finite partition into open
subsets, such as the partition of a compact manifold into its connected components
(`TauCeti.integralTopForm_eq_sum_restrict`), because a form is the sum of its restrictions to the
pieces, extended by zero (`TauCeti.RoughForm.sum_indicator_eq_self`, in
`TauCeti.Geometry.Manifold.DifferentialForm.Support`). Statements about integrals
over compact oriented manifolds thereby reduce to connected ones.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

/-- **Integration over an open partition.** If an oriented manifold `M` is the union of finitely
many pairwise disjoint open subsets `U i`, for instance of the connected components of a compact
manifold, the integral over `M` of an integrable top form `φ` is the sum of its integrals over the
`U i`, for the restricted orientations: `∫_M φ = ∑ i, ∫_{U i} φ|_{U i}`. -/
theorem integralTopForm_eq_sum_restrict {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation I M (Fin k)) {U : ι → Opens M} (hU : Pairwise (Disjoint on U))
    (hM : ⨆ i, U i = ⊤) {φ : RoughForm I M ℝ k} (hφ : IntegrableTopForm φ) :
    integralTopForm o φ =
      ∑ i, integralTopForm (o.restrict (U i)) (mpullback I I ((↑) : U i → M) φ) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hint (i : ι) : IntegrableTopForm (φ.indicator (U i : Set M)) :=
    hφ.indicator (U i).isOpen.isChartMeasurable
  -- `φ` is the sum of its restrictions to the pieces, each supported in its piece.
  conv_lhs => rw [← RoughForm.sum_indicator_eq_self (U := fun i ↦ (U i : Set M))
    (fun _ _ hij ↦ Opens.coe_disjoint.2 (hU hij))
    (by simpa using congrArg ((↑) : Opens M → Set M) hM) φ]
  rw [integralTopForm_sum o _ _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcl : IsClosed (U i : Set M) :=
    (TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top U hM hU i).1
  rw [← integralTopForm_mpullback_subtypeVal o (U i)
    ((φ.tsupport_indicator_subset_closure _).trans hcl.closure_eq.subset),
    RoughForm.mpullback_subtypeVal_indicator]

end TauCeti
