/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Algebra.AlbertAlgebra.Compact.CayleyPlane
public import TauCeti.Analysis.AlbertAlgebra.Compact
public import TauCeti.Analysis.Normed.Module.FiniteDimension.LinearEquiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Cayley plane is compact, and so is `F₄`

The Cayley plane `𝕆P² = TauCeti.CompactAlbertAlgebra.cayleyPlane ℝ` is the set of idempotents of
trace one in the compact Albert algebra `J = CompactAlbertAlgebra ℝ`, the 27-dimensional Euclidean
space of Hermitian `3 × 3` matrices over the real octonions with the trace form
`⟪A, B⟫ = T(A ∘ B)` as inner product. An idempotent `A` has `‖A‖² = T(A ∘ A) = T(A)`, so every
point of `𝕆P²` lies on the unit sphere of `J`. The Cayley plane is cut out of `J` by the
continuous equations `A ∘ A = A` and `T(A) = 1`, so it is a closed subset of the unit sphere, and
hence compact.

The automorphism group `F₄ = TauCeti.automorphismGroup ℝ J` preserves the trace form, so it acts
on `J`, and on `𝕆P²`, by isometries. Viewed as continuous linear maps of `J`, the automorphisms
form a compact set: they are exactly the multiplicative linear isometries of `J`, since an
isometry of a finite-dimensional space is bijective, and these form a closed subset of the unit
ball of `J →L[ℝ] J`. As a subgroup of the linear automorphisms of `J`, `F₄` carries the topology
of `TauCeti/Topology/Algebra/Module/GeneralLinearGroup.lean`, which makes it a topological group
acting continuously on `J`; in finite dimension this topology is the one induced from `J →L[ℝ] J`
(`LinearEquiv.isEmbedding_toContinuousLinearMapMonoidHom`). So `F₄` is a compact topological
group, acting continuously on `𝕆P²`. Its Lie group structure, its dimension `52` and its
transitive action on `𝕆P²` are not proved here.

## Main definitions

* `TauCeti.CompactAlbertAlgebra.automorphismGroupToContinuousLinearMap`: `F₄` embedded in
  `J →L[ℝ] J`, as a monoid homomorphism, the restriction of
  `LinearEquiv.toContinuousLinearMapMonoidHom`.

## Main results

* `TauCeti.CompactAlbertAlgebra.norm_eq_one_of_mem_cayleyPlane` and
  `TauCeti.CompactAlbertAlgebra.cayleyPlane_subset_sphere`: the Cayley plane lies on the unit
  sphere.
* `TauCeti.CompactAlbertAlgebra.isClosed_cayleyPlane` and
  `TauCeti.CompactAlbertAlgebra.isCompact_cayleyPlane`: **the Cayley plane is compact**, with the
  corresponding `CompactSpace` instance.
* The `IsIsometricSMul` instances: `F₄` acts by isometries on `J` and on `𝕆P²`.
* `TauCeti.CompactAlbertAlgebra.range_automorphismGroupToContinuousLinearMap`: the
  automorphisms, as continuous linear maps, are the multiplicative linear isometries.
* `TauCeti.CompactAlbertAlgebra.isCompact_range_automorphismGroupToContinuousLinearMap` and the
  `CompactSpace` instance on `F₄`: **`F₄` is compact**. Its topology is the one induced from
  `J →L[ℝ] J` (`TauCeti.CompactAlbertAlgebra.isEmbedding_automorphismGroupToContinuousLinearMap`).
* The `ContinuousSMul` instance: `F₄` acts continuously on `𝕆P²`.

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

/-! ### Compactness of the Cayley plane -/

/-- **A point of the Cayley plane has norm one**: `‖A‖² = T(A ∘ A) = T(A) = 1`. -/
theorem norm_eq_one_of_mem_cayleyPlane {A : CompactAlbertAlgebra ℝ} (hA : A ∈ cayleyPlane ℝ) :
    ‖A‖ = 1 := by
  have h := norm_sq_eq_trace_of_isIdempotentElem (isIdempotentElem_of_mem_cayleyPlane hA)
  rw [trace_eq_one_of_mem_cayleyPlane hA, pow_eq_one_iff_of_nonneg (norm_nonneg A) two_ne_zero] at h
  exact h

/-- **The Cayley plane lies on the unit sphere** of the compact Albert algebra. -/
theorem cayleyPlane_subset_sphere : cayleyPlane ℝ ⊆ sphere (0 : CompactAlbertAlgebra ℝ) 1 :=
  fun _ hA => mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_mem_cayleyPlane hA)

/-- **The Cayley plane is closed**: it is cut out by the continuous equations `A ∘ A = A` and
`T(A) = 1`. -/
theorem isClosed_cayleyPlane : IsClosed (cayleyPlane ℝ) := by
  have : cayleyPlane ℝ = {A | A * A = A} ∩ {A | trace A = 1} := Set.ext fun _ => mem_cayleyPlane
  rw [this]
  exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
    (isClosed_eq (contDiff_trace (n := 0)).continuous continuous_const)

/-- **The Cayley plane is compact**: it is a closed subset of the unit sphere of the
finite-dimensional space `CompactAlbertAlgebra ℝ`. -/
theorem isCompact_cayleyPlane : IsCompact (cayleyPlane ℝ) :=
  (isCompact_sphere 0 1).of_isClosed_subset isClosed_cayleyPlane cayleyPlane_subset_sphere

/-- The Cayley plane, with the subspace topology, is a compact space. -/
instance : CompactSpace (cayleyPlane ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_cayleyPlane

/-! ### `F₄` acts by isometries -/

/-- **`F₄` acts on the compact Albert algebra by isometries**: an automorphism preserves the trace
form (`TauCeti.CompactAlbertAlgebra.norm_map_of_map_mul`). -/
instance :
    IsIsometricSMul (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (CompactAlbertAlgebra ℝ) :=
  ⟨fun g => Isometry.of_dist_eq fun A B => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    exact norm_map_of_map_mul _ (map_mul_of_mem_automorphismGroup g.property) (A - B)⟩

/-- **`F₄` acts on the Cayley plane by isometries.** -/
instance : IsIsometricSMul (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (cayleyPlane ℝ) :=
  ⟨fun g => Isometry.of_dist_eq fun A B => by
    rw [Subtype.dist_eq, Subtype.dist_eq, coe_smul_cayleyPlane, coe_smul_cayleyPlane]
    exact dist_smul g (A : CompactAlbertAlgebra ℝ) B⟩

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

/-- **`F₄` acts continuously on the Cayley plane.** -/
instance : ContinuousSMul (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (cayleyPlane ℝ) :=
  ⟨continuous_induced_rng.mpr <| by
    simp_rw [Function.comp_def, coe_smul_cayleyPlane]
    exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

end CompactAlbertAlgebra

end TauCeti
