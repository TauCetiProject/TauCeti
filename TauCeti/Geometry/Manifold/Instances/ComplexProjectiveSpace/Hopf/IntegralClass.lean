/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Classifying
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.FirstChernClass
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.TransitionSign

/-!
# Integral classes of degree two are pulled back from complex projective space

Let `c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ) ∈ H²(CPⁿ; ℤ)` be the first Chern class of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`). This file proves that every class
`u ∈ H²(M; ℤ)` of a compact smooth manifold `M` is `f^* c` for a smooth map `f : M → CPⁿ`, for every
sufficiently large `n`
(`TauCeti.ComplexProjectiveSpace.`
`eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq`).
Torsion classes are included. Since `n` may be any large number, finitely many classes, on different
compact manifolds, are pulled back from the class `c` of a single projective space.

**The proof.** Every class `u` of `H²(M; ℤ)` is the first Chern class of the line of a smooth
principal circle bundle `P` over `M` (`TauCeti.exists_lineFirstChernClass_eq`), and `P` is the
pullback of a Hopf bundle along a smooth map `f`, so `u = f^* c`
(`TauCeti.ComplexProjectiveSpace.`
`eventually_exists_lineFirstChernClass_eq_singularCohomologyMap_hopf`).

## Main results

* `TauCeti.ComplexProjectiveSpace.`
  `eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq`: every integral class of
  degree two on a compact manifold is a smooth pullback of the first Chern class of the Hopf line.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17 (the first Chern class classifies complex line bundles).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §23 (the universal bundle).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

variable (I) in
/-- **Every integral class of degree two on a compact manifold is pulled back from `CPⁿ`.** Let `M`
be a compact smooth manifold and `u ∈ H²(M; ℤ)`. For every sufficiently large `n` there is a smooth
map `f : M → CPⁿ⁺¹` with `f^* c = u`, where `c` is the first Chern class of the Hopf line. Torsion
classes are included. -/
theorem eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq
    (u : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ f : C^∞⟮I, M; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯,
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
          (hopfLineFirstChernClass (n + 1)) = u := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨P, _, _, _, _, _, _, rfl⟩ := exists_lineFirstChernClass_eq I u
  exact (eventually_exists_lineFirstChernClass_eq_singularCohomologyMap_hopf I P).mono
    fun _ ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩

end TauCeti.ComplexProjectiveSpace
