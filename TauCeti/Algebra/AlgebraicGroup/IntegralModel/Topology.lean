/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.PointTopology.Functoriality
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.ZariskiDense
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Integral points of smooth models are compact open

Let `A` be a bialgebra over a ring `O` whose base change to `K` is identified with `H`, and let `B`
be an `O`-subalgebra of a topological `K`-algebra `L`. The points of the model `A` with values in
`B` form a subset of the points of `H` with values in `L` which is compact when `B` is, and open
when `B` is and `A` is of finite type. For a model over the `S`-integers of a number field and `B`
the integral adeles away from `S`, this gives a compact open subgroup of the adelic points away from
`S`.

When `O → K` is injective, the case `L = K` with `B` the image of `O` concerns the integral points:
they are open, respectively compact, when the image of `O` in `K` is. In particular, let `E` be a
nonarchimedean local field with valuation ring `𝒪[E]`. For a smooth model `𝒢` over `𝒪[E]` of an
affine `E`-group `G`, the integral points `𝒢(𝒪[E])` are a compact open subgroup of `G(E)` for the
point topology. If `G` is smooth and connected, they are Zariski dense in `G`, like every open
subgroup of `G(E)`.

## Main results

* `TauCeti.IntegralModel.isCompact_integralPoints`, `TauCeti.IntegralModel.isOpen_integralPoints`:
  for `O → K` injective, the integral points of a Hopf algebra over `O` are compact when the image
  of `O` in `K` is, and open when this image is and the algebra is of finite type.
* `TauCeti.IntegralModel.vanishingIdeal_integralPoints_eq_bot`,
  `TauCeti.IntegralModel.eq_zero_of_forall_algHom_apply_eq_zero`: over `𝒪[E]`, the integral points
  of a group of finite type with smooth connected generic fibre are Zariski dense in that fibre, and
  detect the functions on the group if it is flat.
* `TauCeti.IntegralModel.isCompact_range_pointsMap`, `TauCeti.IntegralModel.isOpen_range_pointsMap`:
  the points of a model with values in a compact, respectively open, subalgebra form a compact,
  respectively open, subset of the points of the generic fibre.
* `TauCeti.IntegralModel.SmoothModel.isCompact_integralPoints`,
  `TauCeti.IntegralModel.SmoothModel.isOpen_integralPoints`: for `O → K` injective, the integral
  points of a smooth model are compact, respectively open, when the image of `O` in `K` is.
* `TauCeti.IntegralModel.SmoothModel.integralPointsCompactOpenSubgroup`: the integral points
  bundled as a `TauCeti.CompactOpenSubgroup` of `G(E)`.
* `TauCeti.IntegralModel.SmoothModel.integralPointsCompactOpenSubgroup_toSubgroup`:
  the underlying subgroup is `𝒢.integralPoints`.
* `TauCeti.IntegralModel.IsHyperspecialSubgroup.isOpen`,
  `TauCeti.IntegralModel.IsHyperspecialSubgroup.isCompact`: for `O → K` injective, a hyperspecial
  subgroup over `O` is open, respectively compact, when the image of `O` in `K` is.
-/

public section

open TensorProduct Topology ValuativeRel WithConv

namespace TauCeti.IntegralModel

open scoped TauCeti.PointTopology

section ModelPoints

variable {O K A H L : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [Bialgebra O A] [Semiring H] [Bialgebra K H] [CommSemiring L] [Algebra K L]
  [Algebra O L] [IsScalarTower O K L] [TopologicalSpace L]
  (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L)

section

variable [IsTopologicalSemiring L]

/-- For a model `A` of `H` and a subalgebra `B` of a topological `K`-algebra `L`, the map
`IntegralModel.pointsMap` is composition with the inclusion `B → L`, followed by the
homeomorphism of `Hom_O(A, L)` with the points of the generic fibre. -/
private theorem pointsMap_eq_comp :
    (pointsMap e B : WithConv (A →ₐ[O] B) → WithConv (H →ₐ[K] L)) =
      (BialgEquiv.mapDomainContinuousMulEquiv (R := L) e).symm ∘
        PointTopology.baseChangePointsContinuousMulEquiv (K := K) ∘ AlgHom.mapValue B.val := by
  funext x
  rw [Function.comp_apply, Function.comp_apply]
  refine ((BialgEquiv.mapDomainContinuousMulEquiv (R := L) e).symm_apply_eq.2 ?_).symm
  apply (PointTopology.baseChangePointsContinuousMulEquiv (k := O) (K := K)
    (A := A) (R := L)).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  ext a
  simp

/-- The map from the points of a model with values in a subalgebra `B` of `L` to the points of its
generic fibre with values in `L` is an embedding of topological spaces. -/
theorem isEmbedding_pointsMap : IsEmbedding (pointsMap e B) := by
  rw [pointsMap_eq_comp]
  exact (BialgEquiv.mapDomainContinuousMulEquiv (R := L) e).symm.toHomeomorph.isEmbedding.comp <|
    (PointTopology.baseChangePointsContinuousMulEquiv (k := O) (K := K)
      (A := A) (R := L)).toHomeomorph.isEmbedding.comp <|
        AlgHom.isEmbedding_mapValue IsEmbedding.subtypeVal

end

/-- **Points with values in an open subalgebra are open.** If `B` is an open subalgebra of `L` and
the coordinate algebra of the model is of finite type, then the points of the model with values in
`B` form an open subset of the points of the generic fibre with values in `L`. -/
theorem isOpen_range_pointsMap [Algebra.FiniteType O A] (hB : IsOpen (B : Set L)) :
    IsOpen (Set.range (pointsMap e B)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := O) (A := A)
  convert isOpen_iInter_of_finite (fun i : s ↦ hB.preimage
    (PointTopology.continuous_eval_ofConv (k := K) (R := L) (e (1 ⊗ₜ[O] (i : A))))) using 1
  ext x
  rw [← MonoidHom.mem_mrange', mem_mrange_pointsMap_iff_of_adjoin_eq_top e B hs]
  simp

end ModelPoints

/-- **Points with values in a compact subalgebra are compact.** If `B` is a compact subalgebra of
`L`, then the points of the model with values in `B` form a compact subset of the points of the
generic fibre with values in `L`. -/
theorem isCompact_range_pointsMap {O K A H L : Type*} [CommRing O] [CommSemiring K] [Algebra O K]
    [CommRing A] [Bialgebra O A] [Semiring H] [Bialgebra K H] [CommRing L] [Algebra K L]
    [Algebra O L] [IsScalarTower O K L] [TopologicalSpace L] [IsTopologicalRing L] [T1Space L]
    (e : K ⊗[O] A ≃ₐc[K] H) (B : Subalgebra O L) (hB : IsCompact (B : Set L)) :
    IsCompact (Set.range (pointsMap e B)) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  exact isCompact_range (isEmbedding_pointsMap e B).continuous

section IntegralPoints

/-- **The integral points are open.** Let `O → K` be injective with open image. For a Hopf algebra
`A` of finite type over `O`, the integral points form an open subgroup of the points of
`K ⊗[O] A`. -/
theorem isOpen_integralPoints {O K : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K]
    [FaithfulSMul O K] [TopologicalSpace K] (A : Type*) [Semiring A] [HopfAlgebra O A]
    [Algebra.FiniteType O A] (hO : IsOpen (Set.range (algebraMap O K))) :
    IsOpen (integralPoints O K A : Set (WithConv (K ⊗[O] A →ₐ[K] K))) := by
  rw [integralPoints_eq_range_pointsMap_bot, MonoidHom.coe_range]
  exact isOpen_range_pointsMap _ _ (by rwa [Algebra.coe_bot])

/-- **The integral points are compact.** Let `O → K` be injective with compact image. For a
commutative Hopf algebra `A` over `O`, the integral points form a compact subgroup of the points of
`K ⊗[O] A`. -/
theorem isCompact_integralPoints {O K : Type*} [CommRing O] [CommRing K] [Algebra O K]
    [FaithfulSMul O K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (A : Type*)
    [CommRing A] [HopfAlgebra O A] (hO : IsCompact (Set.range (algebraMap O K))) :
    IsCompact (integralPoints O K A : Set (WithConv (K ⊗[O] A →ₐ[K] K))) := by
  rw [integralPoints_eq_range_pointsMap_bot, MonoidHom.coe_range]
  exact isCompact_range_pointsMap _ _ (by rwa [Algebra.coe_bot])

section LocalField

variable {E A : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing A] [HopfAlgebra 𝒪[E] A] [Algebra.FiniteType 𝒪[E] A]
  [Algebra.Smooth E (E ⊗[𝒪[E]] A)] [ConnectedSpace (PrimeSpectrum (E ⊗[𝒪[E]] A))]

variable (E A) in
/-- **The integral points are Zariski dense in the generic fibre.** Let `G` be an affine group of
finite type over the ring of integers of a nonarchimedean local field `E`, with smooth connected
generic fibre. A function on the generic fibre that vanishes on `G(𝒪[E])` is zero. -/
theorem vanishingIdeal_integralPoints_eq_bot :
    HopfIdeal.vanishingIdeal (integralPoints 𝒪[E] E A) = ⊥ :=
  HopfIdeal.vanishingIdeal_eq_bot_of_isOpen_of_isNonarchimedeanLocalField <|
    isOpen_integralPoints A isOpenEmbedding_ofId_integer.isOpen_range

/-- Let `G = Spec A` be a flat affine group of finite type over the ring of integers of a
nonarchimedean local field `E`, with smooth connected generic fibre. A function on `G` that vanishes
on `G(𝒪[E])` is zero. -/
theorem eq_zero_of_forall_algHom_apply_eq_zero [Module.Flat 𝒪[E] A] {a : A}
    (ha : ∀ g : A →ₐ[𝒪[E]] 𝒪[E], g a = 0) : a = 0 := by
  refine Algebra.TensorProduct.includeRight_injective (R := 𝒪[E]) (A := E)
    (IsFractionRing.injective 𝒪[E] E) (.trans ?_ (map_zero _).symm)
  refine HopfIdeal.vanishingIdeal_eq_bot_iff.mp (vanishingIdeal_integralPoints_eq_bot E A) _
    fun g hg ↦ ?_
  obtain ⟨y, rfl⟩ := mem_integralPoints_iff_exists.mp hg
  simp [ha]

end LocalField

end IntegralPoints

namespace SmoothModel

universe u

section PointsIn

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H) {L : Type*} [CommRing L]
  [Algebra K L] [Algebra O L] [IsScalarTower O K L] [TopologicalSpace L] {B : Subalgebra O L}

/-- The points of a smooth model with values in an open subalgebra `B` of `L` are open in the points
of its generic fiber with values in `L`. -/
theorem isOpen_pointsIn (hB : IsOpen (B : Set L)) :
    IsOpen (𝒢.pointsIn B : Set (WithConv (H →ₐ[K] L))) := by
  rw [pointsIn_def, MonoidHom.coe_range]
  exact isOpen_range_pointsMap _ _ hB

/-- The points of a smooth model with values in a compact subalgebra `B` of `L` are compact. -/
theorem isCompact_pointsIn [IsTopologicalRing L] [T1Space L] (hB : IsCompact (B : Set L)) :
    IsCompact (𝒢.pointsIn B : Set (WithConv (H →ₐ[K] L))) := by
  rw [pointsIn_def, MonoidHom.coe_range]
  exact isCompact_range_pointsMap _ _ hB

end PointsIn

section IntegralPoints

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K] [FaithfulSMul O K]
  [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

/-- **The integral points of a smooth model are open** when `O → K` is injective with open image:
`𝒢(O)` is then an open subgroup of `G(K)`. -/
theorem isOpen_integralPoints (hO : IsOpen (Set.range (algebraMap O K))) :
    IsOpen (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) := by
  rw [integralPoints_eq_pointsIn_bot]
  exact 𝒢.isOpen_pointsIn (by rwa [Algebra.coe_bot])

/-- **The integral points of a smooth model are compact** when `O → K` is injective with compact
image: `𝒢(O)` is then a compact subgroup of `G(K)`. -/
theorem isCompact_integralPoints [IsTopologicalRing K] [T1Space K]
    (hO : IsCompact (Set.range (algebraMap O K))) :
    IsCompact (𝒢.integralPoints : Set (WithConv (H →ₐ[K] K))) := by
  rw [integralPoints_eq_pointsIn_bot]
  exact 𝒢.isCompact_pointsIn (by rwa [Algebra.coe_bot])

end IntegralPoints

section LocalField

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : FiniteTypeCommHopfAlgCat.{u, u} E}
  (𝒢 : SmoothModel 𝒪[E] E H)

/-- The compact open subgroup of generic-fibre points of a smooth model `𝒢` over the valuation
ring `𝒪[E]` of a nonarchimedean local field `E` that extend to `𝒪[E]`. -/
noncomputable def integralPointsCompactOpenSubgroup : CompactOpenSubgroup (WithConv (H →ₐ[E] E)) :=
  { toSubgroup := 𝒢.integralPoints
    isOpen' := 𝒢.isOpen_integralPoints isOpenEmbedding_ofId_integer.isOpen_range
    isCompact' := 𝒢.isCompact_integralPoints
      (isCompact_range isClosedEmbedding_ofId_integer.continuous) }

/-- The underlying subgroup of the compact open bundle is `𝒢.integralPoints`. -/
@[simp]
theorem integralPointsCompactOpenSubgroup_toSubgroup :
    𝒢.integralPointsCompactOpenSubgroup.toSubgroup = 𝒢.integralPoints :=
  (rfl)

/-- Membership in the compact open bundle is membership in `𝒢.integralPoints`. -/
@[simp]
theorem mem_integralPointsCompactOpenSubgroup {x : WithConv (H →ₐ[E] E)} :
    x ∈ 𝒢.integralPointsCompactOpenSubgroup ↔ x ∈ 𝒢.integralPoints :=
  Iff.rfl

/-- The compact open bundle and `𝒢.integralPoints` have the same carrier. -/
@[simp]
theorem coe_integralPointsCompactOpenSubgroup :
    (𝒢.integralPointsCompactOpenSubgroup : Set (WithConv (H →ₐ[E] E))) = 𝒢.integralPoints := by
  rw [← 𝒢.integralPointsCompactOpenSubgroup_toSubgroup, OpenSubgroup.coe_toSubgroup,
    CompactOpenSubgroup.coe_toOpenSubgroup]

end LocalField

end SmoothModel

namespace IsHyperspecialSubgroup

universe u

variable {O K : Type u} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] [FaithfulSMul O K]
  [TopologicalSpace K] {H : FiniteTypeCommHopfAlgCat.{u, u} K}
  {P : Subgroup (WithConv (H →ₐ[K] K))}

/-- When `O → K` is injective with open image, hyperspecial subgroups over `O` are open. -/
theorem isOpen (hP : IsHyperspecialSubgroup O P) (hO : IsOpen (Set.range (algebraMap O K))) :
    IsOpen (P : Set (WithConv (H →ₐ[K] K))) := by
  obtain ⟨𝒢, -, rfl⟩ := (isHyperspecialSubgroup_iff O P).1 hP
  exact 𝒢.isOpen_integralPoints hO

/-- When `O → K` is injective with compact image, hyperspecial subgroups over `O` are compact. -/
theorem isCompact [IsTopologicalRing K] [T1Space K] (hP : IsHyperspecialSubgroup O P)
    (hO : IsCompact (Set.range (algebraMap O K))) :
    IsCompact (P : Set (WithConv (H →ₐ[K] K))) := by
  obtain ⟨𝒢, -, rfl⟩ := (isHyperspecialSubgroup_iff O P).1 hP
  exact 𝒢.isCompact_integralPoints hO

end IsHyperspecialSubgroup

end TauCeti.IntegralModel
