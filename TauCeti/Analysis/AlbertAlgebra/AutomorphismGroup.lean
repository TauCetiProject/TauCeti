/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Algebra.Algebra.AutomorphismGroup
public import TauCeti.Analysis.AlbertAlgebra.Compact
public import TauCeti.Analysis.Normed.Module.FiniteDimension.LinearEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# `F₄` is compact

The automorphism group `F₄ = TauCeti.automorphismGroup ℝ J` of the compact Albert algebra
`J = CompactAlbertAlgebra ℝ` preserves the trace form `⟪A, B⟫ = T(A ∘ B)`, so it acts on `J` by
isometries. Viewed as continuous linear maps of `J`, the automorphisms form a compact set: they are
exactly the multiplicative linear isometries of `J`, since an isometry of a finite-dimensional space
is bijective, and these form a closed subset of the unit ball of `J →L[ℝ] J`. As a subgroup of the
linear automorphisms of `J`, `F₄` carries the topology of
`TauCeti/Topology/Algebra/Module/GeneralLinearGroup.lean`, which makes it a topological group
acting continuously on `J`; in finite dimension this topology is the one induced from `J →L[ℝ] J`
(`LinearEquiv.isEmbedding_toContinuousLinearMapMonoidHom`). So `F₄` is a compact topological
group. Its Lie group structure and its dimension `52` are not proved here.

## Main definitions

* `TauCeti.CompactAlbertAlgebra.automorphismGroupToContinuousLinearMap`: `F₄` embedded in
  `J →L[ℝ] J`, as a monoid homomorphism, the restriction of
  `LinearEquiv.toContinuousLinearMapMonoidHom`.

## Main results

* The `IsIsometricSMul` instance: `F₄` acts by isometries on `J`.
* `TauCeti.CompactAlbertAlgebra.range_automorphismGroupToContinuousLinearMap`: the
  automorphisms, as continuous linear maps, are the multiplicative linear isometries.
* `TauCeti.CompactAlbertAlgebra.isCompact_range_automorphismGroupToContinuousLinearMap` and the
  `CompactSpace` instance on `F₄`: **`F₄` is compact**. Its topology is the one induced from
  `J →L[ℝ] J` (`TauCeti.CompactAlbertAlgebra.isEmbedding_automorphismGroupToContinuousLinearMap`).

## References

* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145–205, §4.2: `𝕆P²` as the
  trace-one projections in `h₃(𝕆)`, with `F₄` as its group of symmetries.
* H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, Geom. Dedicata **19** (1985),
  7–63.
-/

public section

open Metric

namespace TauCeti

namespace CompactAlbertAlgebra

/-! ### `F₄` acts by isometries -/

/-- **`F₄` acts on the compact Albert algebra by isometries**: an automorphism preserves the trace
form (`TauCeti.CompactAlbertAlgebra.norm_map_of_map_mul`). -/
instance :
    IsIsometricSMul (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (CompactAlbertAlgebra ℝ) :=
  ⟨fun g => Isometry.of_dist_eq fun A B => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    exact norm_map_of_map_mul _ (map_mul_of_mem_automorphismGroup g.property) (A - B)⟩

/-! ### Compactness of `F₄` -/

/-- **`F₄` as a group of continuous linear maps**: the embedding of the automorphism group of the
compact Albert algebra `J` into the continuous linear endomorphisms `J →L[ℝ] J`, as a monoid
homomorphism, restricting `LinearEquiv.toContinuousLinearMapMonoidHom`. Its range is the set of
multiplicative linear isometries of `J`
(`TauCeti.CompactAlbertAlgebra.range_automorphismGroupToContinuousLinearMap`), which is compact.
-/
noncomputable def automorphismGroupToContinuousLinearMap :
    automorphismGroup ℝ (CompactAlbertAlgebra ℝ) →*
      (CompactAlbertAlgebra ℝ →L[ℝ] CompactAlbertAlgebra ℝ) :=
  LinearEquiv.toContinuousLinearMapMonoidHom.comp (automorphismGroup ℝ _).subtype

/-- The embedding of `F₄` into `J →L[ℝ] J` applies the automorphism. -/
@[simp]
theorem automorphismGroupToContinuousLinearMap_apply
    (g : automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (A : CompactAlbertAlgebra ℝ) :
    automorphismGroupToContinuousLinearMap g A =
      (g : CompactAlbertAlgebra ℝ ≃ₗ[ℝ] CompactAlbertAlgebra ℝ) A := by
  simp [automorphismGroupToContinuousLinearMap]

/-- The embedding of `F₄` into `J →L[ℝ] J` is injective. -/
theorem automorphismGroupToContinuousLinearMap_injective :
    Function.Injective automorphismGroupToContinuousLinearMap :=
  LinearEquiv.toContinuousLinearMapMonoidHom_injective.comp Subtype.val_injective

/-- **The automorphisms of the compact Albert algebra are its multiplicative linear isometries**:
viewed as continuous linear maps, the automorphisms are exactly the `T : J →L[ℝ] J` with
`T (A ∘ B) = T A ∘ T B` and `‖T A‖ = ‖A‖`. An automorphism is an isometry because it preserves the
trace form, and a linear isometry of the finite-dimensional space `J` is bijective. -/
theorem range_automorphismGroupToContinuousLinearMap :
    Set.range automorphismGroupToContinuousLinearMap =
      {T : CompactAlbertAlgebra ℝ →L[ℝ] CompactAlbertAlgebra ℝ |
        (∀ A B, T (A * B) = T A * T B) ∧ ∀ A, ‖T A‖ = ‖A‖} := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨by simp,
      by simpa using norm_map_of_map_mul _ (map_mul_of_mem_automorphismGroup g.property)⟩
  · rintro ⟨hmul, hnorm⟩
    have hinj : Function.Injective (T : CompactAlbertAlgebra ℝ →ₗ[ℝ] CompactAlbertAlgebra ℝ) := by
      refine (injective_iff_map_eq_zero _).mpr fun A hA => norm_eq_zero.mp ?_
      rw [← hnorm A]
      simpa using hA
    refine ⟨⟨LinearEquiv.ofInjectiveEndo _ hinj, mem_automorphismGroup_iff_map_mul.mpr hmul⟩, ?_⟩
    ext A : 1
    simp [LinearEquiv.coe_ofInjectiveEndo]

/-- **`F₄` is compact**: the automorphisms of the compact Albert algebra, viewed as continuous
linear maps, form a compact subset of `J →L[ℝ] J`. By
`TauCeti.CompactAlbertAlgebra.range_automorphismGroupToContinuousLinearMap` they are the
multiplicative linear isometries, a closed subset of the unit ball of the finite-dimensional
space `J →L[ℝ] J`. -/
theorem isCompact_range_automorphismGroupToContinuousLinearMap :
    IsCompact (Set.range automorphismGroupToContinuousLinearMap) := by
  rw [range_automorphismGroupToContinuousLinearMap]
  -- Instance search does not find the properness of this finite-dimensional space by itself.
  have := FiniteDimensional.proper_real (CompactAlbertAlgebra ℝ →L[ℝ] CompactAlbertAlgebra ℝ)
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((isBounded_closedBall (x := (0 : CompactAlbertAlgebra ℝ →L[ℝ] CompactAlbertAlgebra ℝ))
      (r := 1)).subset ?_)
  · have : {T : CompactAlbertAlgebra ℝ →L[ℝ] CompactAlbertAlgebra ℝ |
        (∀ A B, T (A * B) = T A * T B) ∧ ∀ A, ‖T A‖ = ‖A‖} =
        (⋂ A, ⋂ B, {T | T (A * B) = T A * T B}) ∩ ⋂ A, {T | ‖T A‖ = ‖A‖} := by
      ext T
      simp
    rw [this]
    refine (isClosed_iInter fun A => isClosed_iInter fun B => isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun A => isClosed_eq ?_ continuous_const)
    · exact continuous_id.clm_apply continuous_const
    · exact (continuous_id.clm_apply continuous_const).mul
        (continuous_id.clm_apply continuous_const)
    · exact (continuous_id.clm_apply continuous_const).norm
  · rintro T ⟨-, hnorm⟩
    exact mem_closedBall_zero_iff.mpr <|
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by rw [hnorm, one_mul]

/-- **The embedding of `F₄` into `J →L[ℝ] J` is a topological embedding**, for the topology of
`F₄` as a subgroup of the linear automorphisms `J ≃ₗ[ℝ] J`
(`LinearEquiv.isEmbedding_toContinuousLinearMapMonoidHom`). -/
theorem isEmbedding_automorphismGroupToContinuousLinearMap :
    Topology.IsEmbedding automorphismGroupToContinuousLinearMap :=
  LinearEquiv.isEmbedding_toContinuousLinearMapMonoidHom.comp Topology.IsEmbedding.subtypeVal

/-- The embedding of `F₄` into `J →L[ℝ] J` is continuous. -/
@[fun_prop]
theorem continuous_automorphismGroupToContinuousLinearMap :
    Continuous automorphismGroupToContinuousLinearMap :=
  isEmbedding_automorphismGroupToContinuousLinearMap.continuous

/-- **`F₄` is a compact space**, and so a compact topological group. -/
instance : CompactSpace (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) :=
  ⟨isEmbedding_automorphismGroupToContinuousLinearMap.isCompact_iff.mpr <| by
    rw [Set.image_univ]
    exact isCompact_range_automorphismGroupToContinuousLinearMap⟩

end CompactAlbertAlgebra

end TauCeti
