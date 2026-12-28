/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Classifying
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
import TauCeti.Geometry.Manifold.FiberBundle.Principal.FirstChernClass

/-!
# First Chern classes of circle bundles are pulled back from complex projective space

Let `P → M` be a smooth principal circle bundle over a compact manifold. For every sufficiently
large `n` it is classified by a smooth map `f : M → CPⁿ⁺¹`
(`TauCeti.ComplexProjectiveSpace.eventually_exists_contMDiff_equivariant_hopf`), and the first Chern
class of its line `P ×_{U(1)} ℂ` is `f^* c`, for the first Chern class `c` of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`).

## Main results

* `TauCeti.ComplexProjectiveSpace.`
  `eventually_exists_lineFirstChernClass_eq_singularCohomologyMap_hopf`: the first Chern class of
  the line of a circle bundle is a smooth pullback of that of the Hopf line.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17 (the first Chern class classifies complex line bundles).
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  (P : M → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

/-- **The first Chern class of a circle bundle is pulled back from complex projective space.** For
every sufficiently large `n` there is a smooth map `f : M → CPⁿ⁺¹` such that the first Chern class
of the line `P ×_{U(1)} ℂ` of the smooth principal circle bundle `P` over the compact manifold `M`
is `f^* c`, for the first Chern class `c` of the Hopf line. -/
theorem eventually_exists_lineFirstChernClass_eq_singularCohomologyMap_hopf :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ f : C^∞⟮I, M; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯,
        lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
          TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
            (hopfLineFirstChernClass (n + 1)) := by
  filter_upwards [eventually_exists_contMDiff_equivariant_hopf I P] with n ⟨f, Φ, hΦ, hΦG, hΦf⟩
  refine ⟨f, ?_⟩
  rw [← PrincipalBundle.characterFirstChernClass_id, ← characterFirstChernClass_hopf_id]
  exact ManifoldTotalSpace.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant P _ _
    ⟨f, f.contMDiff.continuous⟩ hΦ.continuous hΦG hΦf

end TauCeti.ComplexProjectiveSpace
