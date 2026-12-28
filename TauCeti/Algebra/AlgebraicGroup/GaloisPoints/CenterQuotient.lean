/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Commutative
public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.FaithfullyFlat
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Action

/-!
# The quotient by the center on points and on nonabelian `H¹`

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `H`, let
`Z` be its scheme-theoretic center and `G/Z` the center quotient. For an algebraically closed
algebraic extension `L/k` the points form a central extension

`1 → Z(L) → G(L) → (G/Z)(L) → 1`

equivariant for the group `Γ` of `k`-automorphisms of `L`. Consequently two classes of
`H¹(Γ, G(L))` have the same image in `H¹(Γ, (G/Z)(L))` exactly when they differ by the action of a
class of `H¹(Γ, Z(L))`. When `k` is perfect and `G` is reductive, this map is the forgetful map
from the classes of pure inner twists of `G` to the classes of inner twists.

## Main definitions

* `TauCeti.GaloisPoints.centerHom`: the inclusion `Z(L) → G(L)`, with `Z(L)` written additively.

## Main results

* `TauCeti.GaloisPoints.map_surjective_of_faithfullyFlat`: a faithfully flat finite-type
  coordinate morphism is surjective on points.
* `TauCeti.GaloisPoints.isGroupExtension_centerHom`: the central extension above.
* `TauCeti.GaloisPoints.map_centerQuotient_eq_map_iff`: the fibres of
  `H¹(Γ, G(L)) → H¹(Γ, (G/Z)(L))` are the orbits of `H¹(Γ, Z(L))`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GaloisPoints

universe u v w

section Center

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
  (L : Type w) [CommRing L] [Algebra k L]

/-- The inclusion `Z(L) → G(L)` of the points of the scheme-theoretic center, with the commutative
group `Z(L)` written additively, as required for coefficients of abelian cohomology. -/
noncomputable def centerHom :
    Multiplicative (Additive (GaloisPoints k
      (CommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H)) L)) →ₜ*
      GaloisPoints k H L :=
  (map L (CommHopfAlgCat.mkQuotient H
    (CommHopfAlgCat.centerDefiningIdeal H)).hom).comp
    ⟨(MulEquiv.multiplicativeAdditive _).toMonoidHom, continuous_of_discreteTopology⟩

/-- The center inclusion acts by precomposition with the quotient map. -/
@[simp]
theorem centerHom_apply (z) :
    centerHom H L z = map L (CommHopfAlgCat.mkQuotient H
      (CommHopfAlgCat.centerDefiningIdeal H)).hom z.toAdd.toMul :=
  (rfl)

/-- The points of `G(L)` coming from `Z(L)` are the universally central points. -/
theorem mem_range_centerHom_iff (g : GaloisPoints k H L) :
    g ∈ Set.range (centerHom H L) ↔
      HopfAlgebra.IsCentralPoint ((equiv k H L).symm g) := by
  rw [← CommHopfAlgCat.mem_centerPointsSubgroup_iff H (CommAlgCat.of k L)]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(equiv k _ L).symm z.toAdd.toMul, (equiv k H L).injective ?_⟩
    rw [MulEquiv.apply_symm_apply, centerHom_apply]
    conv_rhs => rw [← (equiv k _ L).apply_symm_apply z.toAdd.toMul, map_equiv]
    rw [CommHopfAlgCat.coe_quotientPointsHom]
  · rintro ⟨q, hq⟩
    refine ⟨.ofAdd (.ofMul (equiv k _ L q)), (equiv k H L).symm.injective ?_⟩
    rw [← hq, centerHom_apply, toAdd_ofAdd, toMul_ofMul]
    rw [map_equiv, MulEquiv.symm_apply_apply]
    rw [CommHopfAlgCat.coe_quotientPointsHom]

/-- The inclusion of the points of the scheme-theoretic center is injective. -/
theorem centerHom_injective : Function.Injective (centerHom H L) := by
  intro x y h
  rw [centerHom_apply, centerHom_apply] at h
  rw [← (equiv k _ L).apply_symm_apply x.toAdd.toMul,
    ← (equiv k _ L).apply_symm_apply y.toAdd.toMul, map_equiv, map_equiv,
    ← CommHopfAlgCat.coe_quotientPointsHom H (CommHopfAlgCat.centerDefiningIdeal H)
      (CommAlgCat.of k L)] at h
  have he := CommHopfAlgCat.quotientPointsHom_injective H
    (CommHopfAlgCat.centerDefiningIdeal H) (CommAlgCat.of k L) ((equiv k H L).injective h)
  exact Multiplicative.toAdd.injective (Additive.toMul.injective ((equiv k _ L).symm.injective he))

/-- The points of the scheme-theoretic center are central in `G(L)`. -/
theorem range_centerHom_le_center :
    (centerHom H L).toMonoidHom.range ≤ Subgroup.center (GaloisPoints k H L) := by
  intro g hg
  have hcentral := (mem_range_centerHom_iff H L g).mp hg
  rw [Subgroup.mem_center_iff]
  have hc := MulEquivClass.apply_mem_center (equiv k H L)
    (HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr hcentral))
  rw [MulEquiv.apply_symm_apply] at hc
  exact Semigroup.mem_center_iff.mp hc

end Center

section Kernel

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
  (L : Type w) [CommRing L] [Algebra k L]

/-- A point of `G(L)` is trivial in `(G/Z)(L)` exactly when it is universally central. -/
theorem map_centerQuotient_eq_one_iff (g : GaloisPoints k H.obj L) :
    map L H.centerQuotientι.hom g = 1 ↔
      HopfAlgebra.IsCentralPoint ((equiv k H.obj L).symm g) := by
  obtain ⟨p, rfl⟩ := (equiv k H.obj L).surjective g
  rw [map_equiv, MulEquiv.symm_apply_apply, map_eq_one_iff _ (equiv k _ L).injective]
  exact H.mapDomain_centerQuotientι_eq_one_iff

end Kernel

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
  (L : Type w) [Field L] [Algebra k L]

/-- **The center quotient on points**: over an algebraically closed extension `L/k`,
`1 → Z(L) → G(L) → (G/Z)(L) → 1` is an equivariant extension of groups. -/
theorem isGroupExtension_centerHom [IsAlgClosed L] :
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (centerHom H.obj L)
      (map L H.centerQuotientι.hom) where
  map_smul_left σ z := map_smul _ σ z.toAdd.toMul
  map_smul_right σ g := map_smul _ σ g
  isEmbedding := by
    refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (centerHom H.obj L).continuous
      (centerHom_injective H.obj L) fun _ _ ↦ isOpen_discrete _).isEmbedding
  surjective := by
    refine map_surjective_of_faithfullyFlat L H.centerQuotientι ?_ H.faithfullyFlat_centerQuotientι
    refine AlgHom.FiniteType.of_comp_finiteType (f := Algebra.ofId k _) ?_
    rw [Subsingleton.elim (AlgHom.comp _ _) (Algebra.ofId k H.obj)]
    exact RingHom.finiteType_algebraMap.mpr H.finiteType
  mulExact g := (map_centerQuotient_eq_one_iff H L g).trans (mem_range_centerHom_iff H.obj L g).symm

variable [IsAlgClosed L] [Algebra.IsIntegral k L]

/-- **The fibres of `H¹(Γ, G(L)) → H¹(Γ, (G/Z)(L))`** are the orbits of `H¹(Γ, Z(L))`: two
classes have the same image exactly when a class of the center carries one to the other. -/
theorem map_centerQuotient_eq_map_iff
    {x y : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H.obj L)} :
    haveI : Algebra.FiniteType k H.obj := H.finiteType
    NonabelianH1.map (ContinuousMonoidHom.id _) (map L H.centerQuotientι.hom)
          (isGroupExtension_centerHom H L).compatible_right x =
        NonabelianH1.map (ContinuousMonoidHom.id _) (map L H.centerQuotientι.hom)
          (isGroupExtension_centerHom H L).compatible_right y ↔
      ∃ z, NonabelianH1.centralVAdd (isGroupExtension_centerHom H L).map_smul_left
        (range_centerHom_le_center H.obj L) z x = y :=
  (isGroupExtension_centerHom H L).map_eq_map_iff_exists_centralVAdd _

end TauCeti.GaloisPoints
