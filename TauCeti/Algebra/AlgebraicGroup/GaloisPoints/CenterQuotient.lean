/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Commutative
public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Action
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Quotients by central closed subgroups on points and on nonabelian `H¹`

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `H`, let
`Z` be a central closed subgroup and `G/Z` the quotient. For an algebraically closed
algebraic extension `L/k` the points form a central extension

`1 → Z(L) → G(L) → (G/Z)(L) → 1`

equivariant for the group `Γ` of `k`-automorphisms of `L`. Consequently two classes of
`H¹(Γ, G(L))` have the same image in `H¹(Γ, (G/Z)(L))` exactly when they differ by the action of a
class of `H¹(Γ, Z(L))`. For the full center, when `k` is perfect and `G` is reductive, this map is
the forgetful map from the classes of pure inner twists of `G` to the classes of inner twists.

## Main definitions

* `TauCeti.GaloisPoints.centerHom`: the full center inclusion, with `Z(L)` written additively.

## Main results

* `TauCeti.GaloisPoints.isGroupExtension_quotientHom`: exactness for a normal closed subgroup.
* `TauCeti.GaloisPoints.map_coinvariantsι_eq_map_iff`: the fibre theorem for a central subgroup.

* `TauCeti.GaloisPoints.isGroupExtension_centerHom`: the central extension above.
* `TauCeti.GaloisPoints.map_centerQuotientι_eq_map_iff`: the fibres of
  `H¹(Γ, G(L)) → H¹(Γ, (G/Z)(L))` are the orbits of `H¹(Γ, Z(L))`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.GaloisPoints

universe u v w

section SubgroupPoints

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k) (I : HopfIdeal k H)
  (L : Type w) [CommRing L] [Algebra k L]

/-- The inclusion `Z(L) → G(L)` of the points of the closed subgroup, with the
group `Z(L)` written additively, for use with central coefficients. -/
noncomputable def quotientHom :
    Multiplicative (Additive (GaloisPoints k
      (CommHopfAlgCat.quotient H I) L)) →ₜ*
      GaloisPoints k H L :=
  (map L (CommHopfAlgCat.mkQuotient H I).hom).comp
    (ContinuousMulEquiv.multiplicativeAdditive _).toContinuousMonoidHom

/-- The subgroup inclusion acts by precomposition with the quotient map. -/
@[simp]
theorem quotientHom_apply (z) :
    quotientHom H I L z = map L (CommHopfAlgCat.mkQuotient H I).hom z.toAdd.toMul := by
  change map L (CommHopfAlgCat.mkQuotient H I).hom
    (ContinuousMulEquiv.multiplicativeAdditive _ z) = _
  rw [ContinuousMulEquiv.multiplicativeAdditive_apply]

/-- The points of `G(L)` coming from `Z(L)` are those cut out by the ideal. -/
theorem mem_range_quotientHom_iff (g : GaloisPoints k H L) :
    g ∈ Set.range (quotientHom H I L) ↔
      (equiv k H L).symm g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k L) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(equiv k _ L).symm z.toAdd.toMul, (equiv k H L).injective ?_⟩
    rw [MulEquiv.apply_symm_apply, quotientHom_apply]
    conv_rhs => rw [← (equiv k _ L).apply_symm_apply z.toAdd.toMul, map_equiv]
    rw [CommHopfAlgCat.coe_quotientPointsHom]
  · rintro ⟨q, hq⟩
    refine ⟨.ofAdd (.ofMul (equiv k _ L q)), (equiv k H L).symm.injective ?_⟩
    rw [← hq, quotientHom_apply, toAdd_ofAdd, toMul_ofMul]
    rw [map_equiv, MulEquiv.symm_apply_apply]
    rw [CommHopfAlgCat.coe_quotientPointsHom]

/-- The inclusion of the points of the closed subgroup is injective. -/
theorem quotientHom_injective : Function.Injective (quotientHom H I L) := by
  intro x y h
  rw [quotientHom_apply, quotientHom_apply] at h
  rw [← (equiv k _ L).apply_symm_apply x.toAdd.toMul,
    ← (equiv k _ L).apply_symm_apply y.toAdd.toMul, map_equiv, map_equiv,
    ← CommHopfAlgCat.coe_quotientPointsHom H I
      (CommAlgCat.of k L)] at h
  have he := CommHopfAlgCat.quotientPointsHom_injective H I (CommAlgCat.of k L)
    ((equiv k H L).injective h)
  exact Multiplicative.toAdd.injective (Additive.toMul.injective ((equiv k _ L).symm.injective he))


/-- A central closed subgroup has central image on points over any value algebra. -/
theorem range_quotientHom_le_center (hI : I.IsCentral) :
    (quotientHom H I L).toMonoidHom.range ≤ Subgroup.center (GaloisPoints k H L) := by
  intro g hg
  obtain ⟨q, hq⟩ := (mem_range_quotientHom_iff H I L g).mp hg
  -- Apply centrality to the universal point first, since L may be in a larger universe.
  let A := CommAlgCat.of k (CommHopfAlgCat.quotient H I)
  have hc := HopfAlgebra.mem_center.mp (CommHopfAlgCat.quotientPointsSubgroup_le_center H I hI A
    (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H I A (toConv (AlgHom.id k _))))
  have hcentral : HopfAlgebra.IsCentralPoint ((equiv k H L).symm g) := by
    rw [← hq, CommHopfAlgCat.coe_quotientPointsHom]
    have hh := hc.mapValue q.ofConv
    rw [AlgHom.mapValue_apply, CommHopfAlgCat.coe_quotientPointsHom,
      BialgHom.mapDomain_apply] at hh
    rw [BialgHom.mapDomain_apply]
    exact hh
  have hm := MulEquivClass.apply_mem_center (equiv k H L)
    (HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr hcentral))
  rw [MulEquiv.apply_symm_apply] at hm
  rw [Subgroup.mem_center_iff]
  exact Semigroup.mem_center_iff.mp hm

end SubgroupPoints

section Normal

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
  {I : HopfIdeal k H.obj} (L : Type w)

/-- The kernel on points of a normal quotient is the subgroup cut out by the ideal. -/
theorem map_coinvariantsι_eq_one_iff [CommRing L] [Algebra k L] (hI : I.IsNormal)
    (g : GaloisPoints k H.obj L) :
    letI : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
      (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    map L (CommHopfAlgCat.coinvariantsι hI).hom g = 1 ↔
      (equiv k H.obj L).symm g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj I
        (CommAlgCat.of k L) := by
  let _ : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
    (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  obtain ⟨p, rfl⟩ := (equiv k H.obj L).surjective g
  rw [map_equiv, MulEquiv.symm_apply_apply, map_eq_one_iff _ (equiv k _ L).injective,
    BialgHom.mapDomain_apply]
  refine (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff (CommHopfAlgCat.coinvariantsι hI)
    (CommAlgCat.of k L) p).trans ?_
  rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hI]

variable [Field L] [Algebra k L] [IsAlgClosed L]

-- Both presentations of the quotient use the same equivariance and exactness argument.
private theorem extensionOfProjection {B : _root_.CommHopfAlgCat.{u} k} (f : B ⟶ H.obj)
    (hfp : f.hom.toAlgHom.toRingHom.FinitePresentation)
    (hff : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : ∀ g : GaloisPoints k H.obj L,
      map L f.hom g = 1 ↔ g ∈ Set.range (quotientHom H.obj I L)) :
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (quotientHom H.obj I L) (map L f.hom) := by
  exact {
    map_smul_left σ z := by
      rw [quotientHom_apply, quotientHom_apply, Multiplicative.toAdd_smul, Additive.toMul_smul,
        map_smul]
    map_smul_right σ g := map_smul _ σ g
    isEmbedding :=
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (quotientHom H.obj I L).continuous
        (quotientHom_injective H.obj I L) fun _ _ ↦ isOpen_discrete _).isEmbedding
    surjective := map_surjective_of_faithfullyFlat L f
      (AlgHom.FiniteType.of_finitePresentation hfp) hff
    mulExact := hker
  }

/-- Over an algebraically closed extension, a normal quotient gives an equivariant group
extension on points. -/
theorem isGroupExtension_quotientHom (hI : I.IsNormal) :
    letI : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
      (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (quotientHom H.obj I L)
      (map L (CommHopfAlgCat.coinvariantsι hI).hom) := by
  let _ : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
    (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  let _ := H.finiteType
  exact extensionOfProjection H L (CommHopfAlgCat.coinvariantsι hI)
    (CommHopfAlgCat.finitePresentation_coinvariantsι hI)
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hI) fun g ↦
      (map_coinvariantsι_eq_one_iff H L hI g).trans (mem_range_quotientHom_iff H.obj I L g).symm

/-- Two classes have the same image in the cohomology of a central quotient precisely when
one is obtained from the other by the action of the cohomology of the central subgroup. -/
theorem map_coinvariantsι_eq_map_iff [Algebra.IsIntegral k L] (hI : I.IsCentral)
    {x y : NonabelianH1 (L ≃ₐ[k] L) (GaloisPoints k H.obj L)} :
    haveI : Algebra.FiniteType k H.obj := H.finiteType
    letI : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI.isNormal) :=
      (CommHopfAlgCat.coinvariants hI.isNormal).hopfAlgebra
    haveI : _root_.Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H.obj I) := hI.isCocomm_quotient
    NonabelianH1.map (ContinuousMonoidHom.id _)
          (map L (CommHopfAlgCat.coinvariantsι hI.isNormal).hom)
          (isGroupExtension_quotientHom H L hI.isNormal).compatible_right x =
        NonabelianH1.map (ContinuousMonoidHom.id _)
          (map L (CommHopfAlgCat.coinvariantsι hI.isNormal).hom)
          (isGroupExtension_quotientHom H L hI.isNormal).compatible_right y ↔
      ∃ z, NonabelianH1.centralVAdd (isGroupExtension_quotientHom H L hI.isNormal).map_smul_left
        (range_quotientHom_le_center H.obj I L hI) z x = y := by
  let _ := H.finiteType
  let _ : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI.isNormal) :=
    (CommHopfAlgCat.coinvariants hI.isNormal).hopfAlgebra
  let _ := hI.isCocomm_quotient
  exact (isGroupExtension_quotientHom H L hI.isNormal).map_eq_map_iff_exists_centralVAdd _

end Normal

section Center

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k) [Module.Projective k H]
  (L : Type w) [CommRing L] [Algebra k L]

/-- The inclusion `Z(L) → G(L)` of the points of the scheme-theoretic center, with the commutative
group `Z(L)` written additively, as required for coefficients of abelian cohomology. -/
noncomputable def centerHom :
    Multiplicative (Additive (GaloisPoints k
      (CommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H)) L)) →ₜ*
      GaloisPoints k H L :=
  quotientHom H (CommHopfAlgCat.centerDefiningIdeal H) L

/-- The center inclusion acts by precomposition with the quotient map. -/
@[simp]
theorem centerHom_apply (z) :
    centerHom H L z = map L (CommHopfAlgCat.mkQuotient H
      (CommHopfAlgCat.centerDefiningIdeal H)).hom z.toAdd.toMul :=
  quotientHom_apply H (CommHopfAlgCat.centerDefiningIdeal H) L z

/-- The points of `G(L)` coming from `Z(L)` are the universally central points. -/
theorem mem_range_centerHom_iff (g : GaloisPoints k H L) :
    g ∈ Set.range (centerHom H L) ↔
      HopfAlgebra.IsCentralPoint ((equiv k H L).symm g) := by
  rw [← CommHopfAlgCat.mem_centerPointsSubgroup_iff H (CommAlgCat.of k L)]
  exact mem_range_quotientHom_iff H (CommHopfAlgCat.centerDefiningIdeal H) L g

/-- The inclusion of the points of the scheme-theoretic center is injective. -/
theorem centerHom_injective : Function.Injective (centerHom H L) :=
  quotientHom_injective H (CommHopfAlgCat.centerDefiningIdeal H) L

/-- The points of the scheme-theoretic center are central in `G(L)`. -/
theorem range_centerHom_le_center :
    (centerHom H L).toMonoidHom.range ≤ Subgroup.center (GaloisPoints k H L) :=
  range_quotientHom_le_center H _ L (CommHopfAlgCat.isCentral_centerDefiningIdeal H)

end Center

section Kernel

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
  (L : Type w) [CommRing L] [Algebra k L]

/-- A point of `G(L)` is trivial in `(G/Z)(L)` exactly when it is universally central. -/
theorem map_centerQuotientι_eq_one_iff (g : GaloisPoints k H.obj L) :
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
      (map L H.centerQuotientι.hom) :=
  extensionOfProjection H L (I := CommHopfAlgCat.centerDefiningIdeal H.obj)
    H.centerQuotientι H.finitePresentation_centerQuotientι H.faithfullyFlat_centerQuotientι
    fun g ↦ (map_centerQuotientι_eq_one_iff H L g).trans (mem_range_centerHom_iff H.obj L g).symm

variable [IsAlgClosed L] [Algebra.IsIntegral k L]

/-- **The fibres of `H¹(Γ, G(L)) → H¹(Γ, (G/Z)(L))`** are the orbits of `H¹(Γ, Z(L))`: two
classes have the same image exactly when a class of the center carries one to the other. -/
theorem map_centerQuotientι_eq_map_iff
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
