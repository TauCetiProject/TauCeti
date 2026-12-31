/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Action
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Quotients by closed subgroups on points and on nonabelian `H¹`

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `H`, let
`Z` be a central closed subgroup and `G/Z` the quotient. For an algebraically closed
algebraic extension `L/k` the points form a central extension

`1 → Z(L) → G(L) → (G/Z)(L) → 1`

equivariant for the group `Γ` of `k`-automorphisms of `L`. Consequently two classes of
`H¹(Γ, G(L))` have the same image in `H¹(Γ, (G/Z)(L))` exactly when they differ by the action of a
class of `H¹(Γ, Z(L))`.

Now let `L` be a commutative ring and `k` the subring fixed by the group `Γ` of `k`-automorphisms of
`L`, for instance a Galois extension `L/k` of fields. Let `G → Q` be a homomorphism of affine groups
over `k` with kernel `N`, central or not, and give `Γ` a topology for which it acts continuously on
the discrete group `G(L)`. For a Galois extension of fields the Krull topology has this property if
`G` is of finite type or `L/k` is finite. If `G(L) → Q(L)` is surjective, a rational point of `Q`
defines a class in `H¹(Γ, N(L))`, which is trivial exactly when the point lifts to `G(k)`. So
`G(k) → Q(k)` is surjective if `G(L) → Q(L)` is and `H¹(Γ, N(L))` is trivial. If `k` is a perfect field and `L` is
its algebraic closure, the first condition holds for every quotient homomorphism of groups of finite
type. For the kernels `GLₙ` and `SLₙ` the second one is Hilbert's Theorem 90.

## Main declarations

* `CommHopfAlgCat.quotientGaloisPointsHom`: the inclusion on points of a closed subgroup.
* `CommHopfAlgCat.galoisPointsMap_eq_one_iff`: the kernel on points of any morphism.
* `CommHopfAlgCat.galoisPointsMap_coinvariantsι_eq_one_iff`: the kernel of the quotient on points.
* `CommHopfAlgCat.isGroupExtension_quotientGaloisPointsHom_of_surjective`: homomorphisms that are
  surjective on points.
* `CommHopfAlgCat.Hom.mapDomain_surjective_of_map_surjective`,
  `CommHopfAlgCat.Hom.mapDomain_surjective_of_subsingleton_nonabelianH1`: surjectivity on rational
  points if the kernel has trivial `H¹`.
* `TauCeti.GaloisPoints.isGroupExtension_quotientGaloisPointsHom`: normal quotients.
* `TauCeti.GaloisPoints.map_coinvariantsι_eq_map_iff`: the fibre theorem for a central subgroup.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4 and I.5.7.
-/

public section

open CategoryTheory WithConv

universe u v w

namespace CommHopfAlgCat

open TauCeti
open TauCeti.GaloisPoints (equiv map map_equiv map_surjective_of_comap_surjective)

section SubgroupPoints

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k) (I : HopfIdeal k H)
  (L : Type w) [CommRing L] [Algebra k L]

/-- The inclusion `Z(L) → G(L)` of the points of the closed subgroup, with the
group `Z(L)` written additively, for use with central coefficients. -/
noncomputable def quotientGaloisPointsHom :
    Multiplicative (Additive (GaloisPoints k
      (CommHopfAlgCat.quotient H I) L)) →ₜ*
      GaloisPoints k H L :=
  (map L (CommHopfAlgCat.mkQuotient H I).hom).comp
    (ContinuousMulEquiv.multiplicativeAdditive _).toContinuousMonoidHom

/-- The subgroup inclusion acts by precomposition with the quotient map. -/
@[simp]
theorem quotientGaloisPointsHom_apply (z) :
    quotientGaloisPointsHom H I L z = map L (CommHopfAlgCat.mkQuotient H I).hom z.toAdd.toMul := by
  -- Rewriting with coe_comp fails because the tagged monoid instance agrees with the
  -- original one only after unfolding the type tags. Evaluate the composite first.
  change map L (CommHopfAlgCat.mkQuotient H I).hom
    (ContinuousMulEquiv.multiplicativeAdditive _ z) = _
  rw [ContinuousMulEquiv.multiplicativeAdditive_apply]

/-- The subgroup inclusion commutes with automorphisms of the value algebra. -/
theorem quotientGaloisPointsHom_smul (σ : L ≃ₐ[k] L) (z) :
    quotientGaloisPointsHom H I L (σ • z) = σ • quotientGaloisPointsHom H I L z := by
  rw [quotientGaloisPointsHom_apply, quotientGaloisPointsHom_apply,
    Multiplicative.toAdd_smul, Additive.toMul_smul,
    GaloisPoints.map_smul]

/-- The points of `G(L)` coming from `Z(L)` are those cut out by the ideal. -/
theorem mem_range_quotientGaloisPointsHom_iff (g : GaloisPoints k H L) :
    g ∈ Set.range (quotientGaloisPointsHom H I L) ↔
      (equiv k H L).symm g ∈ CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k L) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(equiv k _ L).symm z.toAdd.toMul, (equiv k H L).injective ?_⟩
    rw [MulEquiv.apply_symm_apply, quotientGaloisPointsHom_apply]
    conv_rhs => rw [← (equiv k _ L).apply_symm_apply z.toAdd.toMul, map_equiv]
    rw [CommHopfAlgCat.coe_quotientPointsHom]
  · rintro ⟨q, hq⟩
    refine ⟨.ofAdd (.ofMul (equiv k _ L q)), (equiv k H L).symm.injective ?_⟩
    rw [← hq, quotientGaloisPointsHom_apply, toAdd_ofAdd, toMul_ofMul]
    rw [map_equiv, MulEquiv.symm_apply_apply]
    rw [CommHopfAlgCat.coe_quotientPointsHom]

/-- The inclusion of the points of the closed subgroup is injective. -/
theorem quotientGaloisPointsHom_injective : Function.Injective (quotientGaloisPointsHom H I L) := by
  intro x y h
  rw [quotientGaloisPointsHom_apply, quotientGaloisPointsHom_apply] at h
  rw [← (equiv k _ L).apply_symm_apply x.toAdd.toMul,
    ← (equiv k _ L).apply_symm_apply y.toAdd.toMul, map_equiv, map_equiv,
    ← CommHopfAlgCat.coe_quotientPointsHom H I
      (CommAlgCat.of k L)] at h
  have he := CommHopfAlgCat.quotientPointsHom_injective H I (CommAlgCat.of k L)
    ((equiv k H L).injective h)
  exact Multiplicative.toAdd.injective (Additive.toMul.injective ((equiv k _ L).symm.injective he))

/-- A central closed subgroup has central image on points over any value algebra. -/
theorem range_quotientGaloisPointsHom_le_center (hI : I.IsCentral) :
    (quotientGaloisPointsHom H I L).toMonoidHom.range ≤ Subgroup.center (GaloisPoints k H L) := by
  intro g hg
  have hcentral := CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup H I hI
    (CommAlgCat.of k L) ((mem_range_quotientGaloisPointsHom_iff H I L g).mp hg)
  have hm := MulEquivClass.apply_mem_center (equiv k H L)
    (HopfAlgebra.center_le_center (HopfAlgebra.mem_center.mpr hcentral))
  rw [MulEquiv.apply_symm_apply] at hm
  rw [Subgroup.mem_center_iff]
  exact Semigroup.mem_center_iff.mp hm

end SubgroupPoints

/-- A point maps to the identity exactly when it belongs to the subgroup defined by the
kernel Hopf ideal of the morphism. -/
theorem galoisPointsMap_eq_one_iff {k : Type u} [CommRing k]
    {B H : _root_.CommHopfAlgCat.{v} k} (L : Type w) [CommRing L] [Algebra k L]
    (f : B ⟶ H) (g : GaloisPoints k H L) :
    map L f.hom g = 1 ↔
      (equiv k H L).symm g ∈ CommHopfAlgCat.quotientPointsSubgroup H
        (CommHopfAlgCat.kernelHopfIdeal f) (CommAlgCat.of k L) := by
  obtain ⟨p, rfl⟩ := (equiv k H L).surjective g
  rw [map_equiv, MulEquiv.symm_apply_apply, map_eq_one_iff _ (equiv k _ L).injective,
    BialgHom.mapDomain_apply]
  exact CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff f (CommAlgCat.of k L) p

section Kernel

variable {k : Type u} [Field k] (H : _root_.CommHopfAlgCat.{u} k)
  {I : HopfIdeal k H} (L : Type w)

/-- The kernel on points of a normal quotient is the subgroup cut out by the ideal. -/
theorem galoisPointsMap_coinvariantsι_eq_one_iff [CommRing L] [Algebra k L] (hI : I.IsNormal)
    (g : GaloisPoints k H L) :
    letI : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
      (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    map L (CommHopfAlgCat.coinvariantsι hI).hom g = 1 ↔
      (equiv k H L).symm g ∈ CommHopfAlgCat.quotientPointsSubgroup H I
        (CommAlgCat.of k L) := by
  let _ : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
    (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  rw [galoisPointsMap_eq_one_iff L (CommHopfAlgCat.coinvariantsι hI),
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hI]

end Kernel

section Projection

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k)
  {I : HopfIdeal k H} (L : Type w)

/-- A homomorphism that is surjective on `L`-valued points gives an equivariant extension on these
points when the closed subgroup is its kernel on points. -/
theorem isGroupExtension_quotientGaloisPointsHom_of_surjective [CommRing L] [Algebra k L]
    {B : _root_.CommHopfAlgCat.{v} k} (f : B ⟶ H) (hs : Function.Surjective (map L f.hom))
    (hker : ∀ g : GaloisPoints k H L,
      map L f.hom g = 1 ↔ g ∈ Set.range (quotientGaloisPointsHom H I L)) :
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (quotientGaloisPointsHom H I L) (map L f.hom) where
  map_smul_left := quotientGaloisPointsHom_smul H I L
  map_smul_right σ g := GaloisPoints.map_smul _ σ g
  isEmbedding :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (quotientGaloisPointsHom H I L).continuous
      (quotientGaloisPointsHom_injective H I L) fun _ _ ↦ isOpen_discrete _).isEmbedding
  surjective := hs
  mulExact := hker

/-- A finite-type projection surjective on prime spectra gives an equivariant extension on
points over an algebraically closed field when the closed subgroup is its kernel on points. -/
theorem isGroupExtension_quotientGaloisPointsHom_of_comap_surjective
    [Field L] [Algebra k L] [IsAlgClosed L] {B : _root_.CommHopfAlgCat.{v} k} (f : B ⟶ H)
    (hfinite : f.hom.toAlgHom.FiniteType)
    (hs : Function.Surjective (PrimeSpectrum.comap f.hom.toAlgHom.toRingHom))
    (hker : ∀ g : GaloisPoints k H L,
      map L f.hom g = 1 ↔ g ∈ Set.range (quotientGaloisPointsHom H I L)) :
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (quotientGaloisPointsHom H I L) (map L f.hom) :=
  H.isGroupExtension_quotientGaloisPointsHom_of_surjective L f
    (map_surjective_of_comap_surjective L f hfinite hs) hker

end Projection

section Rational

/-- **Rational points lift if the kernel has trivial `H¹`.** Let `L` be a commutative ring and `k` a
subring that consists of the elements fixed by the group `Γ` of `k`-automorphisms of `L`. The main
example is a Galois extension `L/k` of fields, finite or infinite. Let `f` be the coordinate map of
a homomorphism `G → Q` of affine groups over `k` with kernel `N`, and give `Γ` a topology for which
it acts continuously on the discrete group `G(L)`. For a Galois extension of fields the Krull
topology has this property if `G` is of finite type or `L/k` is finite. If `G(L) → Q(L)` is
surjective and `H¹(Γ, N(L))` is trivial, then `G(k) → Q(k)` is surjective. -/
theorem Hom.mapDomain_surjective_of_map_surjective {k : Type u} [CommRing k]
    {H K : _root_.CommHopfAlgCat.{v} k} (L : Type w) [CommRing L] [Algebra k L] [FaithfulSMul k L]
    [Algebra.IsInvariant k L (L ≃ₐ[k] L)] [TopologicalSpace (L ≃ₐ[k] L)]
    [ContinuousSMul (L ≃ₐ[k] L) (GaloisPoints k K L)] (f : H ⟶ K)
    (hs : Function.Surjective (map L f.hom))
    [Subsingleton (NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (CommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f)) L))] :
    Function.Surjective (BialgHom.mapDomain (A := k) f.hom) := by
  have hE := K.isGroupExtension_quotientGaloisPointsHom_of_surjective
    (I := CommHopfAlgCat.kernelHopfIdeal f) L f hs fun g ↦
      (galoisPointsMap_eq_one_iff L f g).trans (K.mem_range_quotientGaloisPointsHom_iff _ L g).symm
  have : Subsingleton (NonabelianH1 (L ≃ₐ[k] L) (Multiplicative (Additive
      (GaloisPoints k (CommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f)) L)))) :=
    (NonabelianH1.mapEquiv (ContinuousMulEquiv.multiplicativeAdditive
      (GaloisPoints k (CommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f)) L))
      fun σ x ↦ by simp).injective.subsingleton
  intro y
  obtain ⟨x, hx, hxy⟩ := (hE.connecting_eq_one_iff
    (c := ⟨GaloisPoints.ofRational k H L y, fun σ ↦ GaloisPoints.smul_ofRational σ y⟩)).mp
      (Subsingleton.elim _ _)
  obtain ⟨x, rfl⟩ := GaloisPoints.mem_range_ofRational_iff.mpr hx
  exact ⟨x, GaloisPoints.ofRational_injective k H L
    ((GaloisPoints.map_ofRational f.hom x).symm.trans hxy)⟩

/-- **Quotients by groups with trivial `H¹` are surjective on rational points** over a perfect field
`k`. Let `L/k` be an algebraically closed Galois extension, that is, an algebraic closure of the
perfect field `k`, and let `f` be the coordinate map of a homomorphism `G → Q` of affine groups,
where `G` is of finite type. If `f` is injective, so that `G → Q` is a quotient homomorphism, and
the kernel `N` has trivial `H¹(Gal(L/k), N(L))`, then `G(k) → Q(k)` is surjective. -/
theorem Hom.mapDomain_surjective_of_subsingleton_nonabelianH1 {k : Type u} [Field k] (L : Type w)
    [Field L] [Algebra k L] [IsAlgClosed L] [IsGalois k L] {H K : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k K] (f : H ⟶ K) (hf : Function.Injective f.hom)
    [Subsingleton (NonabelianH1 (L ≃ₐ[k] L)
      (GaloisPoints k (CommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f)) L))] :
    Function.Surjective (BialgHom.mapDomain (A := k) f.hom) := by
  have := CommHopfAlgCat.finiteType_of_injective f hf
  refine f.mapDomain_surjective_of_map_surjective L fun y ↦ ?_
  obtain ⟨y, rfl⟩ := (equiv k H _).surjective y
  obtain ⟨x, rfl⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective L f hf y
  exact ⟨equiv k K _ x, map_equiv f.hom x⟩

end Rational

end CommHopfAlgCat

namespace TauCeti.GaloisPoints

section Normal

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
  {I : HopfIdeal k H.obj} (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L]

/-- Over an algebraically closed extension, a normal quotient gives an equivariant group
extension on points. -/
theorem isGroupExtension_quotientGaloisPointsHom (hI : I.IsNormal) :
    letI : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
      (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (H.obj.quotientGaloisPointsHom I L)
      (map L (CommHopfAlgCat.coinvariantsι hI).hom) := by
  let _ : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI) :=
    (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  let _ := H.finiteType
  exact H.obj.isGroupExtension_quotientGaloisPointsHom_of_comap_surjective L
    (CommHopfAlgCat.coinvariantsι hI)
    (AlgHom.FiniteType.of_finitePresentation (CommHopfAlgCat.finitePresentation_coinvariantsι hI))
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
      (CommHopfAlgCat.faithfullyFlat_coinvariantsι hI)).2 fun g ↦
      (H.obj.galoisPointsMap_coinvariantsι_eq_one_iff L hI g).trans
        (H.obj.mem_range_quotientGaloisPointsHom_iff I L g).symm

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
          (isGroupExtension_quotientGaloisPointsHom H L hI.isNormal).compatible_right x =
        NonabelianH1.map (ContinuousMonoidHom.id _)
          (map L (CommHopfAlgCat.coinvariantsι hI.isNormal).hom)
          (isGroupExtension_quotientGaloisPointsHom H L hI.isNormal).compatible_right y ↔
      ∃ z, NonabelianH1.centralVAdd
        (isGroupExtension_quotientGaloisPointsHom H L hI.isNormal).map_smul_left
        (H.obj.range_quotientGaloisPointsHom_le_center I L hI) z x = y := by
  let _ := H.finiteType
  let _ : _root_.HopfAlgebra k (CommHopfAlgCat.coinvariants hI.isNormal) :=
    (CommHopfAlgCat.coinvariants hI.isNormal).hopfAlgebra
  let _ := hI.isCocomm_quotient
  exact (isGroupExtension_quotientGaloisPointsHom H L hI.isNormal).map_eq_map_iff_exists_centralVAdd
    _

end Normal

end TauCeti.GaloisPoints
