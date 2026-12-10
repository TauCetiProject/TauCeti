/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Tower
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Colimit
import TauCeti.Topology.CWComplex.Classical.CompactSupport

/-!
# Cochains of a CW complex with values in a local system as a limit over its skeleta

Let `C` be a relative CW complex in a Hausdorff space and `L` a local coefficient system on `C`.
The skeleta `skeletonLT C n` of `C`, with their inclusions into `C` (`TauCeti.skeletonCocone`),
are embedded subspaces, and every compact subset of `C` lies in one of them
(`TauCeti.exists_subset_range_skeletonCocone_ι_app`), even when `C` is infinite-dimensional. So
the singular cochains of `C` with values in `L` are the inverse limit of the singular cochains of
its skeleta with values in the restrictions of `L`
(`TauCeti.isLimitSkeletonCochainComplexCone`), and the cohomology of `C` with values in `L` sits
in the Milnor sequence

`0 → lim¹ₙ Hᵏ(Xⁿ; L) → Hᵏ⁺¹(C; L) → limₙ Hᵏ⁺¹(Xⁿ; L) → 0`

of `TauCeti.LocalCoefficientSystem.limOneToCohomology` and
`TauCeti.LocalCoefficientSystem.cohomologyToLim`, applied with the hypotheses
`TauCeti.isEmbedding_skeletonCocone_ι_app` and `TauCeti.exists_subset_range_skeletonCocone_ι_app`.
The restriction of `L` to the `n`-th stage of the tower is `TauCeti.skeletonSystem C L n`
(`TauCeti.cochainComplexTower_skeletonCocone_obj`), the coefficients used by the cellular cochain
complex `TauCeti.directCellularCochainComplex`. So statements about the cohomology of the
finite-dimensional skeleta, such as a comparison of cellular and singular cohomology there, reach
the whole complex through this sequence once the relevant `lim¹` terms vanish.

## References

* A. Hatcher, *Algebraic Topology*, Proposition A.1 (compact subsets of CW complexes), Section 3.F
  (the Milnor sequence for the skeleta of a CW complex) and Section 3.H (cohomology with local
  coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u v w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The inclusions of the skeleta into a relative CW complex are embeddings. -/
lemma isEmbedding_skeletonCocone_ι_app (n : ℕ) : IsEmbedding ((skeletonCocone C).ι.app n) :=
  IsEmbedding.inclusion (skeletonLT C (n : ℕ∞)).subset_complex

/-- **The skeleta of a relative CW complex absorb compact sets**: every compact subset of the
complex lies in one of its skeleta. -/
lemma exists_subset_range_skeletonCocone_ι_app {K : Set (skeletonCocone C).pt}
    (hK : IsCompact K) : ∃ n, K ⊆ Set.range ((skeletonCocone C).ι.app n) := by
  obtain ⟨n, hn⟩ := exists_subset_skeletonLT_of_isCompact (C := C)
    (hK.image continuous_subtypeVal) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  exact ⟨n, fun x hx ↦ ⟨⟨x.val, hn ⟨x, hx, rfl⟩⟩, rfl⟩⟩

variable {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-- **The cochains of a CW complex with values in a local system are the inverse limit of the
cochains of its skeleta.** The cochain complex of a relative CW complex `C` with values in `L`, with
the restrictions to the skeleta, is the limit of the tower of cochain complexes of the skeleta with
values in the restrictions `TauCeti.skeletonSystem C L n` of `L`. -/
def isLimitSkeletonCochainComplexCone :
    IsLimit (LocalCoefficientSystem.cochainComplexCone (skeletonCocone C) L) :=
  LocalCoefficientSystem.isLimitCochainComplexCone L (isEmbedding_skeletonCocone_ι_app C)
    fun _ hK ↦ exists_subset_range_skeletonCocone_ι_app C hK

/-- The `n`-th term of the tower of cochain complexes of the skeleta is the cochain complex of the
stage `skeletonLT C n` with values in `TauCeti.skeletonSystem C L n`. -/
lemma cochainComplexTower_skeletonCocone_obj (n : ℕ) :
    (LocalCoefficientSystem.cochainComplexTower (skeletonCocone C) L).obj (Opposite.op n) =
      LocalCoefficientSystem.cochainComplex (skeletonSystem C L n) :=
  (rfl)

end TauCeti
