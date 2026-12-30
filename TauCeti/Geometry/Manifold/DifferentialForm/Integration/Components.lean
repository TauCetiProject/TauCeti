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
(`TauCeti.integralTopForm_eq_sum_restrict`). Statements about integrals over compact oriented
manifolds thereby reduce to connected ones.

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
  -- `φ` is the sum of its restrictions to the pieces, each supported in its piece.
  have hsum : φ = ∑ i, φ.indicator (U i : Set M) := by
    funext x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hM ▸ Opens.mem_top x)
    have h := Finset.sum_eq_single (M := E [⋀^Fin k]→L[ℝ] ℝ) (s := Finset.univ)
      (f := fun j ↦ φ.indicator (U j : Set M) x) i
      (fun j _ hji ↦ RoughForm.indicator_apply_of_notMem φ
        fun hj ↦ (Opens.coe_disjoint.2 (hU hji)).le_bot ⟨hj, hi⟩)
      fun h ↦ absurd (Finset.mem_univ i) h
    exact ((RoughForm.indicator_apply_of_mem φ hi).symm.trans h.symm).trans
      (Finset.sum_apply (M := fun _ ↦ E [⋀^Fin k]→L[ℝ] ℝ) x Finset.univ _).symm
  have hint (i : ι) : IntegrableTopForm (φ.indicator (U i : Set M)) :=
    hφ.indicator (U i).isOpen.isChartMeasurable
  conv_lhs => rw [hsum]
  rw [integralTopForm_sum o _ _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcl : IsClosed (U i : Set M) :=
    (TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top U hM hU i).1
  rw [← integralTopForm_mpullback_subtypeVal o (U i)
    ((φ.tsupport_indicator_subset_closure _).trans hcl.closure_eq.subset),
    RoughForm.mpullback_indicator, Subtype.coe_preimage_self, RoughForm.indicator_univ]

end TauCeti
