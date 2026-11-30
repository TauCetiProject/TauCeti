/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Coadjoint.Map

/-!
# Heights on coadjoint orbits along homomorphisms of Lie groups

Let `φ : K →* G` be a homomorphism of real Lie groups with finite-dimensional boundaryless models
whose differential `dφ : 𝔨 → 𝔤` at the identity is surjective, and let `ν ∈ 𝔤*`. The map
`Φ : [k] ↦ [φ k]` from the coadjoint orbit of `ν ∘ dφ ∈ 𝔨*` to the coadjoint orbit of `ν` is a local
diffeomorphism pulling back the Kirillov–Kostant–Souriau form
(`MonoidHom.coadjointOrbitQuotientMap`), and a symplectomorphism when `φ` meets every coset of
`G_ν` (`MonoidHom.coadjointOrbitDiffeomorph`). The main example is a covering homomorphism
`K → K ⧸ Γ` by a discrete central subgroup `Γ`, such as `SU(2) → SO(3)`: the two groups have
different integral character lattices, but the same real coadjoint orbits.

This file shows that `Φ` carries the Morse theory of heights. For `ξ ∈ 𝔨` the height `f_ξ` on the
orbit of `ν ∘ dφ` is the height of `dφ ξ` read through `Φ`,

`f_ξ = f_(dφ ξ) ∘ Φ`

(`MonoidHom.orbitMap_comp_groupLieAlgebraMap_apply_eq_comp`), and since `dφ` is surjective every
height on the orbit of `ν` arises in this way. Hence `Φ` matches the critical points
(`MonoidHom.mem_criticalPoints_orbitMap_comp_groupLieAlgebraMap_apply_iff`), their nondegeneracy
(`MonoidHom.isManifoldNondegenerateCriticalPoint_orbitMap_comp_groupLieAlgebraMap_apply_iff`) and
their Morse indices (`MonoidHom.manifoldMorseIndex_orbitMap_comp_groupLieAlgebraMap_apply`), and
heights are Morse on one orbit exactly when they are on the other, once `φ` meets every coset of
`G_ν` (`MonoidHom.isMorse_orbitMap_comp_groupLieAlgebraMap_apply_iff`). In particular finite
central coverings preserve the Morse indices of heights.

## References

* R. Bott, *An application of the Morse theory to the topology of Lie groups*, Bull. Soc. Math.
  France 84 (1956), 251–281.
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace MonoidHom

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK} [J.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J ∞ K]
  (φ : K →* G) (hdφ : Surjective (φ.groupLieAlgebraMap J I))
  (ν : Dual ℝ (GroupLieAlgebra I G)) (ξ : GroupLieAlgebra J K)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless] in
/-- **Heights along a homomorphism.** The height of `ξ ∈ 𝔨` on the coadjoint orbit of `ν ∘ dφ` is
the height of `dφ ξ` on the coadjoint orbit of `ν`, read through the induced map
`[k] ↦ [φ k]` of coadjoint orbits. -/
theorem orbitMap_comp_groupLieAlgebraMap_apply_eq_comp :
    (fun x ↦ (coadjointRepresentation ℝ J K).orbitMap
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) x ξ) =
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (φ.groupLieAlgebraMap J I ξ)) ∘
        φ.coadjointOrbitQuotientMap hdφ ν := by
  funext x
  rw [← φ.orbitMap_coadjointOrbitQuotientMap_comp_groupLieAlgebraMap hdφ ν x]
  rfl

variable {ν ξ}
  {x : K ⧸ (coadjointRepresentation ℝ J K).stabilizer
    (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)}

/-- **Critical points of heights along a homomorphism.** A point `x` of the coadjoint orbit of
`ν ∘ dφ` is a critical point of the height of `ξ` exactly when its image `[φ k]` is a critical point
of the height of `dφ ξ` on the coadjoint orbit of `ν`. -/
theorem mem_criticalPoints_orbitMap_comp_groupLieAlgebraMap_apply_iff :
    x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
        (fun y ↦ (coadjointRepresentation ℝ J K).orbitMap
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) y ξ) ↔
      φ.coadjointOrbitQuotientMap hdφ ν x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (φ.groupLieAlgebraMap J I ξ)) := by
  rw [φ.orbitMap_comp_groupLieAlgebraMap_apply_eq_comp hdφ]
  exact (φ.isLocalDiffeomorph_coadjointOrbitQuotientMap hdφ ν x).mem_criticalPoints_comp_iff
    (by simp)

/-- **Nondegenerate critical points of heights along a homomorphism.** A point `x` of the
coadjoint orbit of `ν ∘ dφ` is a nondegenerate critical point of the height of `ξ` exactly when its
image `[φ k]` is a nondegenerate critical point of the height of `dφ ξ` on the coadjoint orbit of
`ν`. -/
theorem isManifoldNondegenerateCriticalPoint_orbitMap_comp_groupLieAlgebraMap_apply_iff :
    IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
        (fun y ↦ (coadjointRepresentation ℝ J K).orbitMap
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) y ξ) x ↔
      IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (φ.groupLieAlgebraMap J I ξ))
        (φ.coadjointOrbitQuotientMap hdφ ν x) := by
  rw [φ.orbitMap_comp_groupLieAlgebraMap_apply_eq_comp hdφ]
  exact (φ.isLocalDiffeomorph_coadjointOrbitQuotientMap hdφ ν x
    ).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)

/-- **Morse indices of heights along a homomorphism.** At a critical point `x` of the height of `ξ`
on the coadjoint orbit of `ν ∘ dφ`, its Morse index is the Morse index of the height of `dφ ξ` at
the image `[φ k]` on the coadjoint orbit of `ν`. In particular a finite central covering preserves
the Morse indices of heights. -/
theorem manifoldMorseIndex_orbitMap_comp_groupLieAlgebraMap_apply
    (hx : x ∈ criticalPoints
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
      (fun y ↦ (coadjointRepresentation ℝ J K).orbitMap
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) y ξ)) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
        (fun y ↦ (coadjointRepresentation ℝ J K).orbitMap
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) y ξ) x =
      manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (φ.groupLieAlgebraMap J I ξ))
        (φ.coadjointOrbitQuotientMap hdφ ν x) := by
  have hcrit := (φ.mem_criticalPoints_orbitMap_comp_groupLieAlgebraMap_apply_iff hdφ).1 hx
  rw [φ.orbitMap_comp_groupLieAlgebraMap_apply_eq_comp hdφ]
  exact (φ.isLocalDiffeomorph_coadjointOrbitQuotientMap hdφ ν x).manifoldMorseIndex_comp (by simp)
    ((ν.contMDiff_orbitMap_coadjointRepresentation_apply _).contMDiffAt.of_le (by simp)) hcrit

include hdφ in
/-- **Morse heights pull back along a homomorphism.** If the height of `dφ ξ` is a Morse function
on the coadjoint orbit of `ν`, then the height of `ξ` is a Morse function on the coadjoint orbit of
`ν ∘ dφ`. -/
theorem isMorse_orbitMap_comp_groupLieAlgebraMap_apply
    (h : IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (φ.groupLieAlgebraMap J I ξ))) :
    IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
      (fun y ↦ (coadjointRepresentation ℝ J K).orbitMap
        (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) y ξ) := by
  rw [φ.orbitMap_comp_groupLieAlgebraMap_apply_eq_comp hdφ]
  exact h.comp_isLocalDiffeomorph (φ.isLocalDiffeomorph_coadjointOrbitQuotientMap hdφ ν)

include hdφ in
/-- **Morse heights along a homomorphism meeting every coset.** If moreover `φ` meets every coset
of `G_ν`, for instance if `φ` is surjective, then the height of `ξ` is a Morse function on the
coadjoint orbit of `ν ∘ dφ` exactly when the height of `dφ ξ` is a Morse function on the coadjoint
orbit of `ν`. -/
theorem isMorse_orbitMap_comp_groupLieAlgebraMap_apply_iff
    (hφ : Surjective
      ((QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) ∘ φ)) :
    IsMorse
        𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap)))
        (fun y ↦ (coadjointRepresentation ℝ J K).orbitMap
          (ν.comp (φ.groupLieAlgebraMap J I).toLinearMap) y ξ) ↔
      IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (φ.groupLieAlgebraMap J I ξ)) := by
  refine ⟨fun h ↦ ?_, φ.isMorse_orbitMap_comp_groupLieAlgebraMap_apply hdφ⟩
  -- Push the height forward along the inverse of the diffeomorphism of coadjoint orbits.
  have h' := h.comp_isLocalDiffeomorph
    (φ.coadjointOrbitDiffeomorph hdφ ν hφ).symm.isLocalDiffeomorph
  rwa [φ.orbitMap_comp_groupLieAlgebraMap_apply_eq_comp hdφ,
    ← φ.coe_coadjointOrbitDiffeomorph hdφ ν hφ, Function.comp_assoc, ← Diffeomorph.coe_trans,
    Diffeomorph.symm_trans_self, Diffeomorph.coe_refl, Function.comp_id] at h'

end MonoidHom
