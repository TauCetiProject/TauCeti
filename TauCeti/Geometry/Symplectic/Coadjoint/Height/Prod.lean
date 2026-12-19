/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Morse.Prod
public import TauCeti.Geometry.Symplectic.Coadjoint.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Heights on the coadjoint orbit of a product of Lie groups

Let `G` and `K` be real Lie groups with finite-dimensional boundaryless models, with Lie algebras
`𝔤` and `𝔨`, and fix `ν ∈ 𝔤*` and `ν' ∈ 𝔨*`. The coadjoint orbit of the covector `(ν, ν')` of
`G × K` is the product of the coadjoint orbits `O_ν` and `O_ν'`, through the symplectomorphism
`Ψ : (G × K) ⧸ (G × K)_{(ν, ν')} ≃ O_ν × O_ν'`, `[(g, k)] ↦ ([g], [k])`
(`Module.Dual.coadjointOrbitProdDiffeomorph`). This file shows that the Morse theory of heights is
additive along this decomposition.

For `ξ` in the Lie algebra of `G × K`, with components `X = d(pr_G) ξ ∈ 𝔤` and
`X' = d(pr_K) ξ ∈ 𝔨`, the height `f_ξ = ⟨μ, ξ⟩` on the orbit of `(ν, ν')` is the separated sum

`f_ξ = (f_X ∘ pr₁ + f_X' ∘ pr₂) ∘ Ψ`

of the heights of `X` on `O_ν` and of `X'` on `O_ν'`
(`Module.Dual.orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp`). Hence:

* a point `x` is a critical point of `f_ξ` exactly when both components of `Ψ x` are critical
  points of `f_X` and `f_X'`
  (`Module.Dual.mem_criticalPoints_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff`), and
  a nondegenerate one exactly when both components are nondegenerate
  (`isManifoldNondegenerateCriticalPoint_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff`
  in the namespace `Module.Dual`);
* at a critical point **the Morse indices add**,
  `index_x(f_ξ) = index_(Ψ x).1(f_X) + index_(Ψ x).2(f_X')`
  (`Module.Dual.manifoldMorseIndex_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply`);
* if `f_X` and `f_X'` are Morse functions, so is `f_ξ`
  (`Module.Dual.isMorse_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply`).

The converse of the last statement fails without critical points on both factors: when `f_X'` has
no critical point, `f_ξ` has none either, whatever `f_X` is. On compact orbits every height has a
critical point, and the Morse property of `f_ξ` then forces it on both factors by the
nondegeneracy statement above.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1 (Morse functions on products).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK} [J.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J ∞ K]

variable (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (ν' : Module.Dual ℝ (GroupLieAlgebra J K))
  (ξ : GroupLieAlgebra (I.prod J) (G × K))

/-! ### The height of a product is a separated sum -/

/-- **The height on a product orbit, pointwise.** At a point `x` of the coadjoint orbit of
`(ν, ν')`, the height of `ξ ∈ Lie(G × K)` is the sum of the heights of its components
`d(pr_G) ξ` and `d(pr_K) ξ` at the two components of the corresponding point of `O_ν × O_ν'`. -/
theorem orbitMap_groupLieAlgebraDualProdDualEquivDual_apply
    (x : (G × K) ⧸ (coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
      (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))) :
    (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) x ξ =
      (coadjointRepresentation ℝ I G).orbitMap ν (coadjointOrbitProdDiffeomorph ν ν' x).1
          ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ) +
        (coadjointRepresentation ℝ J K).orbitMap ν' (coadjointOrbitProdDiffeomorph ν ν' x).2
          ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ) := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual, groupLieAlgebraDualProdDualEquivDual_apply]

/-- **The height on a product orbit is a separated sum.** Read through the product diffeomorphism
`Ψ : (G × K) ⧸ (G × K)_{(ν, ν')} ≃ O_ν × O_ν'`, the height `f_ξ` of `ξ ∈ Lie(G × K)` is
`f_X ∘ pr₁ + f_X' ∘ pr₂` for the heights of `X = d(pr_G) ξ` on `O_ν` and `X' = d(pr_K) ξ` on
`O_ν'`. -/
theorem orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp :
    (fun x ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) x ξ) =
      ((fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
          ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)) ∘ Prod.fst +
        (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
          ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ)) ∘ Prod.snd) ∘
        coadjointOrbitProdDiffeomorph ν ν' :=
  funext (orbitMap_groupLieAlgebraDualProdDualEquivDual_apply ν ν' ξ)

/-! ### Critical points, nondegeneracy and Morse indices -/

variable {ν ν' ξ}
  {x : (G × K) ⧸ (coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
    (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))}

/-- **Critical points of a height on a product orbit.** A point `x` of the coadjoint orbit of
`(ν, ν')` is a critical point of the height of `ξ` exactly when the components of the corresponding
point of `O_ν × O_ν'` are critical points of the heights of `d(pr_G) ξ` and `d(pr_K) ξ`. -/
theorem mem_criticalPoints_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff :
    x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
          ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
            (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
        (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) ↔
      (coadjointOrbitProdDiffeomorph ν ν' x).1 ∈ criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
            ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)) ∧
        (coadjointOrbitProdDiffeomorph ν ν' x).2 ∈ criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
          (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
            ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ)) := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp,
    ((coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph x).mem_criticalPoints_comp_iff
      (by simp), mem_criticalPoints, mem_criticalPoints, mem_criticalPoints]
  exact mvfderiv_comp_fst_add_comp_snd_eq_zero_iff
    ((ν.contMDiff_orbitMap_coadjointRepresentation_apply _).mdifferentiableAt (by simp))
    ((ν'.contMDiff_orbitMap_coadjointRepresentation_apply _).mdifferentiableAt (by simp))

/-- **Nondegenerate critical points of a height on a product orbit.** A point `x` of the coadjoint
orbit of `(ν, ν')` is a nondegenerate critical point of the height of `ξ` exactly when the
components of the corresponding point of `O_ν × O_ν'` are nondegenerate critical points of the
heights of `d(pr_G) ξ` and `d(pr_K) ξ`. -/
theorem
    isManifoldNondegenerateCriticalPoint_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff :
    IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
          ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
            (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
        (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) x ↔
      IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
            ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).1 ∧
        IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
          (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
            ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).2 := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp,
    ((coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph x
      ).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)]
  exact isManifoldNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff

/-- **The Morse indices of heights add over products.** At a critical point `x` of the height of
`ξ` on the coadjoint orbit of `(ν, ν')`, its Morse index is the sum of the Morse indices of the
heights of `d(pr_G) ξ` on `O_ν` and of `d(pr_K) ξ` on `O_ν'` at the components of the
corresponding point of `O_ν × O_ν'`. -/
theorem manifoldMorseIndex_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply
    (hx : x ∈ criticalPoints
      𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
        ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
      (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ)) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
          ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
            (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
        (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) x =
      manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
            ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).1 +
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
          (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
            ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).2 := by
  have hf := ν.contMDiff_orbitMap_coadjointRepresentation_apply
    ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)
  have hg := ν'.contMDiff_orbitMap_coadjointRepresentation_apply
    ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ)
  have hloc := (coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph x
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp] at hx ⊢
  -- Pull the index back along the product diffeomorphism, then split the separated sum.
  rw [hloc.manifoldMorseIndex_comp (by simp)
      (((hf.comp contMDiff_fst).add (hg.comp contMDiff_snd)).contMDiffAt.of_le (by simp))
      ((hloc.mem_criticalPoints_comp_iff (by simp)).1 hx)]
  exact manifoldMorseIndex_comp_fst_add_comp_snd
    ((hf.contMDiffAt.of_le (by simp)).contDiffAt_comp_extChartAt_symm)
    ((hg.contMDiffAt.of_le (by simp)).contDiffAt_comp_extChartAt_symm)

/-- **Products of Morse heights are Morse.** If the heights of `d(pr_G) ξ` on `O_ν` and of
`d(pr_K) ξ` on `O_ν'` are Morse functions, then the height of `ξ` on the coadjoint orbit of
`(ν, ν')` is a Morse function. -/
theorem isMorse_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply
    (hX : IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
        ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)))
    (hX' : IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
      (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
        ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ))) :
    IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
        ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
      (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp]
  exact (hX.comp_fst_add_comp_snd hX').comp_isLocalDiffeomorph
    (coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph

end Module.Dual
