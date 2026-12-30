/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Unipotent.AdditiveSection
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CentralSeries
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Compactness of the adelic quotient of a unipotent group

Let `N` be a unipotent algebraic group over a number field `K`. Then there is a compact set `C` in
`N(𝔸_K)` with `N(𝔸_K) = N(K) C`. So the space `N(𝔸_K) / N(K)` of left cosets `n N(K)` is compact.
This is the quotient in the `CompactSpace` statements below; inversion identifies it with
`N(K) \ N(𝔸_K)`.

For the additive group this is the compactness of `𝔸_K / K`
(`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem`), and the general
case is a dévissage to it. The group `N` has a series of closed subgroups
`N = N₀ ⊇ N₁ ⊇ ⋯ ⊇ 1` in which `Nₘ₊₁` is the kernel of a homomorphism `x : Nₘ → 𝔾ₐ`
(`TauCeti.unipotentCommHopfAlgProperty.exists_isDescendingCentralSeries`), and in characteristic
zero the homomorphism `x`, if not trivial, has a section `φ`
(`TauCeti.unipotentCommHopfAlgProperty.exists_bialgHom_forall_inv_mul_mul_inv_mem`). Let `D` be a
compact set of adeles with `𝔸_K = K + D`. For `g ∈ Nₘ(𝔸_K)` write `x(g) = y + z` with `y ∈ K` and
`z ∈ D`. Then `φ(y)⁻¹ g φ(z)⁻¹` lies in `Nₘ₊₁(𝔸_K)`. So if `Nₘ₊₁(𝔸_K) ⊆ N(K) C`, then
`Nₘ(𝔸_K) ⊆ N(K) C φ(D)`.

For a unipotent closed subgroup `N` of finite type of an affine group `G`, such as the unipotent
radical of a parabolic subgroup, the statement is also given for the points `N(𝔸_K)` inside
`G(𝔸_K)`, with `N(K)` the intersection of `N(𝔸_K)` with the rational points of `G`. The constant term
`∫ f(n g) dn` of an automorphic form `f` along a parabolic subgroup is an integral over
`N(K) \ N(𝔸_K)`.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.exists_isCompact_range_diagonal_mul_eq_univ`: there is a
  compact `C` with `N(K) C = N(𝔸_K)`.
* `TauCeti.unipotentCommHopfAlgProperty.compactSpace_quotient_range_diagonal`: the space
  `N(𝔸_K) / N(K)` of left cosets is compact.
* `TauCeti.unipotentCommHopfAlgProperty.exists_isCompact_range_diagonal_subgroupOf_mul_eq_univ` and
  `TauCeti.unipotentCommHopfAlgProperty.compactSpace_quotient_range_diagonal_subgroupOf`: the same
  for a unipotent closed subgroup of finite type of an affine group.
* `TauCeti.AdelicPoints.compactSpace_unipotentRadical_quotient_range_diagonal_subgroupOf`: the
  instance for the unipotent radical of a closed subgroup of an affine algebraic group.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*,
  Publ. Math. IHÉS 16 (1963), 5–30.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), Chapter 5.
-/

public section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat TauCeti.AdditiveGroup
open scoped Pointwise NumberField.AdeleRing

namespace TauCeti

universe u v

namespace unipotentCommHopfAlgProperty

variable {K : Type u} [Field K] [NumberField K]

/-- The inductive step: let `V(I)` be a unipotent closed subgroup of `G`, and `V(J)` a closed
subgroup containing the kernel of a homomorphism `x : V(I) → 𝔾ₐ`. If the adelic points of `V(J)` are
contained in `G(K) C` for a compact set `C`, then so are those of `V(I)`, for another compact
set. -/
private theorem exists_isCompact_subset_of_sup_span {H : _root_.CommHopfAlgCat.{v} K}
    {I J : HopfIdeal K H} (hI : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient H I))
    {x : H} (hx : Bialgebra.IsPrimitiveElem K (Ideal.Quotient.mk I.toIdeal x))
    (hJ : J.toIdeal ≤ I.toIdeal ⊔ Ideal.span {x})
    (h : ∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      (quotientPointsSubgroup H J (CommAlgCat.of K 𝔸[K]) : Set (AdelicPoints (𝓞 K) K H)) ⊆
        (AdelicPoints.diagonal (𝓞 K) K H).range * C) :
    ∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      (quotientPointsSubgroup H I (CommAlgCat.of K 𝔸[K]) : Set (AdelicPoints (𝓞 K) K H)) ⊆
        (AdelicPoints.diagonal (𝓞 K) K H).range * C := by
  obtain ⟨C, hC, hJC⟩ := h
  obtain ⟨φ, -, hφ⟩ := hI.exists_bialgHom_forall_inv_mul_mul_inv_mem hx hJ
  obtain ⟨D, hD, hcover⟩ := GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem K
  -- The one-parameter subgroup of `G(𝔸)` given by `φ`.
  let c (a : 𝔸[K]) : AdelicPoints (𝓞 K) K H :=
    BialgHom.mapDomain φ ((gaPointsMulEquiv (R := K)).symm (.ofAdd a))
  have hc : Continuous c := φ.continuous_mapDomain.comp <|
    ((gaPointsContinuousMulEquiv K 𝔸[K]).symm.continuous.comp continuous_ofAdd).congr fun a ↦
      gaPointsContinuousMulEquiv_symm_apply (.ofAdd a)
  refine ⟨C * c '' D, hC.mul (hD.image hc), fun g hg ↦ ?_⟩
  -- Split off `x(g) = y + z`, with `y` rational and `z` in `D`.
  obtain ⟨y, hy⟩ := hcover (g.ofConv x)
  set z : 𝔸[K] := g.ofConv x - algebraMap K 𝔸[K] y
  obtain ⟨_, ⟨γ, rfl⟩, b, hb, hγb⟩ :=
    hJC (hφ 𝔸[K] g hg (algebraMap K 𝔸[K] y) z (add_sub_cancel _ _))
  replace hγb : AdelicPoints.diagonal (𝓞 K) K H γ * b =
    (c (algebraMap K 𝔸[K] y))⁻¹ * g * (c z)⁻¹ := hγb
  -- The point `c y` is rational.
  let γ' := BialgHom.mapDomain φ ((gaPointsMulEquiv (R := K)).symm (.ofAdd y))
  have hγ' : AdelicPoints.diagonal (𝓞 K) K H γ' = c (algebraMap K 𝔸[K] y) := by
    rw [AdelicPoints.diagonal_eq_mapValue, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
      Algebra.ofId_apply]
  have hg' : g = AdelicPoints.diagonal (𝓞 K) K H (γ' * γ) * (b * c z) := by
    rw [map_mul, hγ', mul_assoc, ← mul_assoc _ b, hγb]
    group
  rw [hg']
  exact Set.mul_mem_mul ⟨_, rfl⟩ (Set.mul_mem_mul hb ⟨_, hy, rfl⟩)

/-- **The adelic quotient of a unipotent group is compact**, in terms of representatives: for a
unipotent algebraic group `N` over a number field `K` there is a compact subset `C` of `N(𝔸_K)` with
`N(K) C = N(𝔸_K)`. -/
theorem exists_isCompact_range_diagonal_mul_eq_univ {H : Type v} [CommRing H] [HopfAlgebra K H]
    [Algebra.FiniteType K H]
    (hH : unipotentCommHopfAlgProperty K (_root_.CommHopfAlgCat.of K H)) :
    ∃ C : Set (AdelicPoints (𝓞 K) K H), IsCompact C ∧
      ((AdelicPoints.diagonal (𝓞 K) K H).range : Set (AdelicPoints (𝓞 K) K H)) * C = Set.univ := by
  let G := _root_.CommHopfAlgCat.of K H
  let P (J : HopfIdeal K G) : Prop := ∃ C : Set (AdelicPoints (𝓞 K) K G), IsCompact C ∧
    (quotientPointsSubgroup G J (CommAlgCat.of K 𝔸[K]) : Set (AdelicPoints (𝓞 K) K G)) ⊆
      (AdelicPoints.diagonal (𝓞 K) K G).range * C
  obtain ⟨N, I, hI, -, hN, hstep⟩ := hH.exists_isDescendingCentralSeries
  have hP : P (I 0) := by
    refine Nat.decreasingInduction (motive := fun m _ ↦ P (I m)) (fun m _ ih ↦ ?_) ?_ N.zero_le
    · obtain ⟨x, hx, hxI⟩ := hstep m
      exact exists_isCompact_subset_of_sup_span (H := G)
        (hH.of_surjective (CommHopfAlgCat.mkQuotient G (I m)).hom
          (CommHopfAlgCat.mkQuotient_surjective G (I m))) hx hxI.le ih
    · -- The last group of the series is trivial.
      refine ⟨1, isCompact_singleton, fun g hg ↦ ?_⟩
      rw [hN] at hg
      rw [mul_one, eq_one_of_mem_quotientPointsSubgroup_augmentation G _ hg]
      exact one_mem (AdelicPoints.diagonal (𝓞 K) K G).range
  obtain ⟨C, hC, hGC⟩ := hP
  rw [hI.zero_eq_bot, CommHopfAlgCat.quotientPointsSubgroup_bot] at hGC
  exact ⟨C, hC, Set.eq_univ_of_univ_subset hGC⟩

/-- **The adelic quotient of a unipotent group is compact**: for a unipotent algebraic group `N`
over a number field `K`, the space `N(𝔸_K) / N(K)` of left cosets `n N(K)` is compact. -/
theorem compactSpace_quotient_range_diagonal {H : Type v} [CommRing H] [HopfAlgebra K H]
    [Algebra.FiniteType K H]
    (hH : unipotentCommHopfAlgProperty K (_root_.CommHopfAlgCat.of K H)) :
    CompactSpace (AdelicPoints (𝓞 K) K H ⧸ (AdelicPoints.diagonal (𝓞 K) K H).range) := by
  obtain ⟨C, hC, hΓC⟩ := hH.exists_isCompact_range_diagonal_mul_eq_univ
  exact QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hC hΓC

section ClosedSubgroup

variable {H : _root_.CommHopfAlgCat.{v} K} {I : HopfIdeal K H}
  [Algebra.FiniteType K (CommHopfAlgCat.quotient H I)]

/-- For a unipotent closed subgroup `N` of finite type of an affine group `G` over a number field
`K`, there is a compact subset `C` of `N(𝔸_K)` with `(G(K) ∩ N(𝔸_K)) C = N(𝔸_K)`. -/
theorem exists_isCompact_range_diagonal_subgroupOf_mul_eq_univ
    (hI : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient H I)) :
    ∃ C : Set (quotientPointsSubgroup H I (CommAlgCat.of K 𝔸[K])), IsCompact C ∧
      ((AdelicPoints.diagonal (𝓞 K) K H).range.subgroupOf
        (quotientPointsSubgroup H I (CommAlgCat.of K 𝔸[K])) :
          Set (quotientPointsSubgroup H I (CommAlgCat.of K 𝔸[K]))) * C = Set.univ := by
  obtain ⟨C, hC, hΓC⟩ := hI.exists_isCompact_range_diagonal_mul_eq_univ
  -- The continuous surjection from the points of the coordinate ring of `N` to `N(𝔸) ⊆ G(𝔸)`, which
  -- is by definition the range of `quotientPointsHom`.
  let e := (quotientPointsHom H I (CommAlgCat.of K 𝔸[K])).hom.rangeRestrict
  have he : Continuous e :=
    (PointTopology.isEmbedding_quotientPointsHom 𝔸[K] H I).continuous.subtype_mk _
  refine ⟨e '' C, hC.image he, Set.eq_univ_of_forall fun n ↦ ?_⟩
  obtain ⟨q, rfl⟩ := MonoidHom.rangeRestrict_surjective _ n
  obtain ⟨_, ⟨γ, rfl⟩, c, hc, rfl⟩ := hΓC.ge (Set.mem_univ q)
  refine ⟨e (AdelicPoints.diagonal (𝓞 K) K _ γ), Subgroup.mem_subgroupOf.mpr <|
    MonoidHom.mem_range.mpr ⟨BialgHom.mapDomain (CommHopfAlgCat.mkQuotient H I).hom γ, ?_⟩,
    e c, Set.mem_image_of_mem e hc, (map_mul e _ _).symm⟩
  rw [← AdelicPoints.mapDomain_diagonal, MonoidHom.coe_rangeRestrict,
    ← congrFun (coe_quotientPointsHom H I (CommAlgCat.of K 𝔸[K]))]

/-- For a unipotent closed subgroup `N` of finite type of an affine group `G` over a number field
`K`, the space `N(𝔸_K) / (G(K) ∩ N(𝔸_K))` of left cosets `n (G(K) ∩ N(𝔸_K))` is compact. -/
theorem compactSpace_quotient_range_diagonal_subgroupOf
    (hI : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient H I)) :
    CompactSpace (quotientPointsSubgroup H I (CommAlgCat.of K 𝔸[K]) ⧸
      (AdelicPoints.diagonal (𝓞 K) K H).range.subgroupOf
        (quotientPointsSubgroup H I (CommAlgCat.of K 𝔸[K]))) := by
  obtain ⟨C, hC, hΓC⟩ := hI.exists_isCompact_range_diagonal_subgroupOf_mul_eq_univ
  exact QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ hC hΓC

end ClosedSubgroup

end unipotentCommHopfAlgProperty

/-- For the unipotent radical `N` of a closed subgroup `P` of an affine algebraic group `G` over a
number field `K`, for instance of a parabolic subgroup, the space `N(𝔸_K) / (G(K) ∩ N(𝔸_K))` of left
cosets `n (G(K) ∩ N(𝔸_K))` is compact. -/
instance AdelicPoints.compactSpace_unipotentRadical_quotient_range_diagonal_subgroupOf
    {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
    (P : HopfIdeal K G) :
    CompactSpace (quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K 𝔸[K]) ⧸
      (AdelicPoints.diagonal (𝓞 K) K G).range.subgroupOf
        (quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K 𝔸[K]))) :=
  ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
    P.smoothUnipotent_unipotentRadical).2.compactSpace_quotient_range_diagonal_subgroupOf

end TauCeti
