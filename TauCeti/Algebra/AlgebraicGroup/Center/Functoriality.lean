/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap

/-!
# Centers under dominant affine-group homomorphisms

A schematically dominant homomorphism of affine groups over a field carries the source center
into the target center. This gives a restricted homomorphism of the represented centers,
compatible with identity and composition. The corresponding statement for central points is
`TauCeti.HopfAlgebra.IsCentralPoint.mapDomain_of_injective`. Dominance is essential: an arbitrary
subgroup's center need not be central in the ambient group.

Consequently, a dominant homomorphism with central kernel and centerless target has kernel
equal to the full scheme-theoretic source center. In particular, a central isogeny onto an
adjoint semisimple group is a quotient by the source center. The argument retains infinitesimal
centers and kernels and does not require smoothness, connectedness, or finite type.

Over any commutative ring, a composite `G → H → L` of homomorphisms with central kernel has central
kernel as soon as the points of `G` with central image in `H` are central
(`isCentral_kernelHopfIdeal_comp`). Here the coordinate algebras of `G` and `H` are assumed
projective, so that their centers are represented.

The center is a characteristic subgroup. In particular the center of a normal closed subgroup `N`
of `G` is normal in `G` (`TauCeti.HopfIdeal.IsNormal.comapOfSurjective_centerDefiningIdeal`), again
over any commutative ring, provided that the coordinate algebra of `N` is projective.

The conjugation-defect argument follows the normal-image proof in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image`, using triviality of the action rather
than stability of an ideal.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.k and 21, centers and adjoint groups.
-/

public section

open _root_.CommHopfAlgCat

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [Field k] {H K L : _root_.CommHopfAlgCat.{v} k}

/-- A dominant affine-group homomorphism carries the source center into the target center.
In coordinate rings, subgroup containment reverses and the center ideal pulls back along `f`. -/
theorem centerDefiningIdeal_le_comap (f : H ⟶ K) (hf : Function.Injective f.hom) :
    centerDefiningIdeal H ≤ (centerDefiningIdeal K).comap f.hom :=
  (centerDefiningIdeal_le_iff H _).mpr
    ((isCentral_centerDefiningIdeal K).comap_of_injective f.hom hf)

/-- The inverse image of the target center under a dominant affine-group homomorphism contains
the source center. This is `centerDefiningIdeal_le_comap` stated with the extended ideal. -/
theorem map_centerDefiningIdeal_le (f : H ⟶ K) (hf : Function.Injective f.hom) :
    (centerDefiningIdeal H).map f.hom ≤ centerDefiningIdeal K :=
  HopfIdeal.map_le_iff.mpr fun _ hx ↦
    HopfIdeal.mem_comap.mp (centerDefiningIdeal_le_comap f hf hx)

/-- The coordinate morphism of the restriction of a dominant homomorphism to the represented
centers. As usual, the coordinate arrow points opposite to the group homomorphism. -/
noncomputable def mapCenter (f : H ⟶ K) (hf : Function.Injective f.hom) :
    quotient H (centerDefiningIdeal H) ⟶ quotient K (centerDefiningIdeal K) :=
  liftQuotient (centerDefiningIdeal H) (f ≫ mkQuotient K (centerDefiningIdeal K)) (by
    intro x hx
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      BialgHom.coe_toAlgHom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    rw [mkQuotient_eq_zero_iff]
    exact HopfIdeal.mem_comap.mp (centerDefiningIdeal_le_comap f hf hx))

/-- Restriction to the centers commutes with their inclusions into the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_mapCenter (f : H ⟶ K) (hf : Function.Injective f.hom) :
    mkQuotient H (centerDefiningIdeal H) ≫ mapCenter f hf =
      f ≫ mkQuotient K (centerDefiningIdeal K) := by
  rw [mapCenter, mkQuotient_comp_liftQuotient]

/-- The restricted coordinate map sends the class of a function to the class of its image. -/
-- Rewrite before simplification unfolds the bundled quotient morphisms.
@[simp↓]
theorem mapCenter_mkQuotient (f : H ⟶ K) (hf : Function.Injective f.hom) (x : H) :
    (mapCenter f hf).hom ((mkQuotient H (centerDefiningIdeal H)).hom x) =
      (mkQuotient K (centerDefiningIdeal K)).hom (f.hom x) := by
  have h := congrArg (fun g ↦ g.hom x) (mkQuotient_comp_mapCenter f hf)
  simpa only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] using h

/-- A morphism of centers is determined by compatibility with the ambient homomorphism. -/
theorem mapCenter_unique (f : H ⟶ K) (hf : Function.Injective f.hom)
    (g : quotient H (centerDefiningIdeal H) ⟶ quotient K (centerDefiningIdeal K))
    (hg : mkQuotient H (centerDefiningIdeal H) ≫ g =
      f ≫ mkQuotient K (centerDefiningIdeal K)) :
    g = mapCenter f hf := by
  apply (cancel_epi (mkQuotient H (centerDefiningIdeal H))).mp
  rw [hg, mkQuotient_comp_mapCenter]

/-- The identity homomorphism restricts to the identity on the represented center. -/
@[simp]
theorem mapCenter_id :
    mapCenter (𝟙 H) Function.injective_id = 𝟙 _ := by
  symm
  apply mapCenter_unique
  simp

/-- Restricting a composite of dominant homomorphisms to centers commutes with composition. -/
@[simp]
theorem mapCenter_comp (f : H ⟶ K) (g : K ⟶ L)
    (hf : Function.Injective f.hom) (hg : Function.Injective g.hom) :
    mapCenter (f ≫ g) (hg.comp hf) = mapCenter f hf ≫ mapCenter g hg := by
  symm
  apply mapCenter_unique
  simp

/-- A dominant homomorphism with central kernel and centerless target has kernel exactly the
full scheme-theoretic source center. This applies, in particular, to central isogenies onto
adjoint semisimple groups, including those with nonreduced kernels. -/
theorem kernelHopfIdeal_eq_centerDefiningIdeal_of_injective (f : H ⟶ K)
    (hf : Function.Injective f.hom) (hcentral : (kernelHopfIdeal f).IsCentral)
    (hH : centerDefiningIdeal H = HopfIdeal.augmentation k H) :
    kernelHopfIdeal f = centerDefiningIdeal K := by
  apply le_antisymm
  · rw [kernelHopfIdeal_def, HopfIdeal.map_le_iff]
    have hle := centerDefiningIdeal_le_comap f hf
    rw [hH] at hle
    intro x hx
    exact HopfIdeal.mem_comap.mp (hle hx)
  · exact (centerDefiningIdeal_le_iff K _).mpr hcentral

/-- **A composite of homomorphisms with central kernel has central kernel**, provided that the
inverse image of the center under the first homomorphism is central. In coordinates `f : H ⟶ K` and
`g : K ⟶ L`, the first homomorphism is the one given by `g`, from the group of `L` to the group of
`K`. -/
theorem isCentral_kernelHopfIdeal_comp {R : Type u} [CommRing R]
    {H K L : _root_.CommHopfAlgCat.{v} R} [Module.Projective R K] [Module.Projective R L]
    (f : H ⟶ K) (hf : (kernelHopfIdeal f).IsCentral)
    (g : K ⟶ L) (hg : centerDefiningIdeal L ≤ (centerDefiningIdeal K).map g.hom) :
    (kernelHopfIdeal (f ≫ g)).IsCentral := by
  rw [← centerDefiningIdeal_le_iff, kernelHopfIdeal_comp]
  exact hg.trans (HopfIdeal.map_mono _ ((centerDefiningIdeal_le_iff _ _).mpr hf))

end TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v

open TauCeti.CommHopfAlgCat

/-- **The center of a normal subgroup is normal.** Let `N` be a normal closed subgroup of the affine
group `G`, cut out by `I`, with projective coordinate algebra. Then the center of `N`, as a closed
subgroup of `G`, is normal in `G`. -/
theorem IsNormal.comapOfSurjective_centerDefiningIdeal {R : Type u} [CommRing R]
    {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H} (hI : I.IsNormal)
    [Module.Projective R (quotient H I)] :
    ((centerDefiningIdeal (quotient H I)).comapOfSurjective (mkQuotient H I).hom
      (mkQuotient_surjective H I)).IsNormal := by
  have hmem := (mkQuotient H I).hom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
    (mkQuotient_surjective H I) (centerDefiningIdeal (quotient H I))
  refine (isNormal_iff_quotientPointsSubgroup_normal H _).mpr fun A ↦ ⟨fun n hn g ↦ ?_⟩
  -- A point of the center of `N` is a point `m` of `N`, and it is central there.
  obtain ⟨m, rfl⟩ := (H.range_mapDomain_mkQuotient I).ge
    (quotientPointsSubgroup_le_of_le H (le_comapOfSurjective_mkQuotient _) A hn)
  have hm := (mem_centerPointsSubgroup_iff _ A m).mp ((hmem A m).mp hn)
  -- So its conjugate by `g`, a point of `N`, is central in `N`.
  have hconj : BialgHom.mapDomain (mkQuotient H I).hom (hI.conjPoints A g m) =
      g * BialgHom.mapDomain (mkQuotient H I).hom m * g⁻¹ := by
    rw [hom_mkQuotient, hI.mapDomain_conjPoints]
  exact hconj ▸ (hmem A _).mpr
    ((mem_centerPointsSubgroup_iff _ A _).mpr (hI.isCentralPoint_conjPoints g hm))

end TauCeti.HopfIdeal
