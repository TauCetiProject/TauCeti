/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Comap
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap

/-!
# Points of kernel quotients

For a surjective morphism of Hopf algebras `f : H →ₐc[R] K`, the quotient by the Hopf-ideal
kernel is bialgebra-equivalent to `K`. This file transports that first isomorphism theorem to
functors of points: for every commutative `R`-algebra `A`, the convolution group of `A`-points
of `H ⧸ kerOfSurjective f` is multiplicatively equivalent to the convolution group of
`A`-points of `K`.

The characteristic compatibility says that including an `A`-point of
`H ⧸ kerOfSurjective f` back into the ambient `H`-points is the same as first identifying
it with a `K`-point and then pre-composing along `f`. This compatibility with the
closed-subgroup inclusion assumes the source Hopf algebra `H` is commutative.

## Main declarations

* `TauCeti.HopfIdeal.quotientKerPointsMulEquiv`: the equivalence between points of the
  kernel quotient and points of the codomain.
* `TauCeti.HopfIdeal.quotientKerPointsMulEquiv_apply`: its action by pre-composition with the
  inverse quotient-kernel equivalence.
* `TauCeti.HopfIdeal.quotientKerPointsMulEquiv_symm_apply`: its inverse action by
  pre-composition with the kernel quotient equivalence.
* `TauCeti.HopfIdeal.quotientKerPointsMulEquiv_mapValue`: naturality in the value algebra.
* `TauCeti.HopfIdeal.mapValue_quotientKerPointsMulEquiv_symm_apply`: inverse naturality in the
  value algebra.
* `TauCeti.HopfIdeal.quotientPointsHom_quotientKerPointsMulEquiv_symm_apply`: compatibility of
  the inverse equivalence with the quotient-points inclusion.
* `TauCeti.HopfIdeal.quotientPointsHom_quotientKerPointsMulEquiv_apply`: the corresponding
  compatibility for an arbitrary point of the kernel quotient.
* `TauCeti.HopfIdeal.quotientPointsHom_quotientKerPointsMulEquiv_symm_apply_apply` and
  `TauCeti.HopfIdeal.quotientPointsHom_quotientKerPointsMulEquiv_apply_apply`: the pointwise
  forms of these two compatibilities.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range`: the subgroup cut out by
  the kernel consists exactly of points obtained by pre-composition with the morphism.
* `TauCeti.HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range_mapPointsFunctor`: its form
  for morphisms of bundled commutative Hopf algebras.
* `BialgHom.quotientPointsSubgroup_kerOfSurjective_comp_eq_map`: the image on points
  when the map to the quotient by the subgroup ideal is surjective.
* `BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map`: the pullback formula for
  a surjective homomorphism of Hopf algebras over a commutative base.
* `TauCeti.HopfIdeal.map_quotientPointsSubgroup` and
  `TauCeti.HopfIdeal.quotientPointsSubgroup_comap_eq_map`: the image of the points of a closed
  subgroup under a homomorphism, and the points of its image.

## References

This is the kernels part of the dictionary between Hopf ideals and closed subgroup schemes. It
uses the first isomorphism theorem `TauCeti.HopfIdeal.kerLiftBialgEquiv` and the
contravariant points functoriality `BialgEquiv.mapDomainMulEquiv`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u v w x

namespace HopfIdeal

variable {R : Type u} [CommRing R]
variable {H : Type v} {K : Type w}

section RingSource

variable [Ring H] [Ring K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- The points of the quotient by the Hopf-ideal kernel of a surjective Hopf algebra
morphism are the points of its codomain.

Contravariantly, this is induced by the bialgebra equivalence
`H ⧸ kerOfSurjective f ≃ₐc[R] K` from the Hopf-algebra first isomorphism theorem. -/
noncomputable def quotientKerPointsMulEquiv (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R) :
    WithConv (H ⧸ (kerOfSurjective f hf).toIdeal →ₐ[R] A) ≃* WithConv (K →ₐ[R] A) :=
  (BialgEquiv.mapDomainMulEquiv (A := A) (kerLiftBialgEquiv f hf)).symm

/-- The quotient-kernel point equivalence acts by pre-composition with the inverse
bialgebra equivalence `K ≃ₐc[R] H ⧸ kerOfSurjective f`. -/
theorem quotientKerPointsMulEquiv_apply (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (g : WithConv (H ⧸ (kerOfSurjective f hf).toIdeal →ₐ[R] A)) :
    quotientKerPointsMulEquiv f hf A g =
      BialgHom.mapDomain (A := A)
        (kerLiftBialgEquiv f hf).symm.toBialgHom g := by
  rw [quotientKerPointsMulEquiv, BialgEquiv.mapDomainMulEquiv_symm_apply]

/-- The inverse quotient-kernel point equivalence acts by pre-composition with the
bialgebra equivalence `H ⧸ kerOfSurjective f ≃ₐc[R] K`. -/
theorem quotientKerPointsMulEquiv_symm_apply (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (g : WithConv (K →ₐ[R] A)) :
    (quotientKerPointsMulEquiv f hf A).symm g =
      BialgHom.mapDomain (A := A)
        (kerLiftBialgEquiv f hf).toBialgHom g := by
  rw [quotientKerPointsMulEquiv, MulEquiv.symm_symm, BialgEquiv.mapDomainMulEquiv_apply]

/-- The quotient-kernel point equivalence is natural in the value algebra. -/
theorem quotientKerPointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B]
    (f : H →ₐc[R] K) (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (χ : A →ₐ[R] B) (g : WithConv (H ⧸ (kerOfSurjective f hf).toIdeal →ₐ[R] A)) :
    quotientKerPointsMulEquiv f hf (CommAlgCat.of R B)
        (AlgHom.mapValue (H := H ⧸ (kerOfSurjective f hf).toIdeal) χ g) =
      AlgHom.mapValue (H := K) χ (quotientKerPointsMulEquiv f hf A g) := by
  rw [quotientKerPointsMulEquiv_apply, quotientKerPointsMulEquiv_apply]
  exact DFunLike.congr_fun
    (BialgHom.mapValue_mapDomain
      (kerLiftBialgEquiv f hf).symm.toBialgHom χ) g

/-- The inverse quotient-kernel point equivalence is natural in the value algebra. -/
theorem mapValue_quotientKerPointsMulEquiv_symm_apply {B : Type*} [CommRing B] [Algebra R B]
    (f : H →ₐc[R] K) (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (χ : A →ₐ[R] B) (g : WithConv (K →ₐ[R] A)) :
    AlgHom.mapValue (H := H ⧸ (kerOfSurjective f hf).toIdeal) χ
        ((quotientKerPointsMulEquiv f hf A).symm g) =
      (quotientKerPointsMulEquiv f hf (CommAlgCat.of R B)).symm
        (AlgHom.mapValue (H := K) χ g) := by
  rw [quotientKerPointsMulEquiv_symm_apply, quotientKerPointsMulEquiv_symm_apply]
  exact (DFunLike.congr_fun
    (BialgHom.mapValue_mapDomain
      (kerLiftBialgEquiv f hf).toBialgHom χ) g).symm

end RingSource

section CommSource

variable [CommRing H] [Ring K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- Including the quotient point attached to a `K`-point back into ambient `H`-points is
pre-composition along the original surjective Hopf algebra morphism. -/
theorem quotientPointsHom_quotientKerPointsMulEquiv_symm_apply (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (g : HopfAlgebra.points (R := R) (H := K) A) :
    CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (kerOfSurjective f hf) A
        ((quotientKerPointsMulEquiv f hf A).symm g) =
      BialgHom.mapDomain f g := by
  ext h
  rw [CommHopfAlgCat.quotientPointsHom_apply_apply, quotientKerPointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply_apply, kerLiftBialgEquiv_toBialgHom, Ideal.Quotient.mkₐ_eq_mk,
    kerLiftBialgHom_mk, BialgHom.mapDomain_apply_apply]

/-- Pointwise form of `quotientPointsHom_quotientKerPointsMulEquiv_symm_apply`. -/
theorem quotientPointsHom_quotientKerPointsMulEquiv_symm_apply_apply
    (f : H →ₐc[R] K) (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (g : HopfAlgebra.points (R := R) (H := K) A) (h : H) :
    (CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (kerOfSurjective f hf) A
        ((quotientKerPointsMulEquiv f hf A).symm g)).ofConv h = g.ofConv (f h) := by
  rw [quotientPointsHom_quotientKerPointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply]

/-- For an arbitrary point of `H ⧸ kerOfSurjective f`, the quotient-points inclusion agrees
with first identifying it as a `K`-point and then pre-composing along `f`. -/
theorem quotientPointsHom_quotientKerPointsMulEquiv_apply (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (g : HopfAlgebra.points (R := R) (H := H ⧸ (kerOfSurjective f hf).toIdeal) A) :
    CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (kerOfSurjective f hf) A g =
      BialgHom.mapDomain f (quotientKerPointsMulEquiv f hf A g) := by
  convert quotientPointsHom_quotientKerPointsMulEquiv_symm_apply f hf A
    (quotientKerPointsMulEquiv f hf A g)
  exact (MulEquiv.symm_apply_apply (quotientKerPointsMulEquiv f hf A) g).symm

/-- Pointwise form of `quotientPointsHom_quotientKerPointsMulEquiv_apply`. -/
theorem quotientPointsHom_quotientKerPointsMulEquiv_apply_apply (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R)
    (g : HopfAlgebra.points (R := R) (H := H ⧸ (kerOfSurjective f hf).toIdeal) A) (h : H) :
    (CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (kerOfSurjective f hf) A g).ofConv h =
      (quotientKerPointsMulEquiv f hf A g).ofConv (f h) := by
  rw [quotientPointsHom_quotientKerPointsMulEquiv_apply, BialgHom.mapDomain_apply_apply]

/-- The closed subgroup cut out by the kernel of a surjective Hopf-algebra morphism has, on
every value algebra, exactly the points obtained by pre-composition with that morphism. -/
theorem quotientPointsSubgroup_kerOfSurjective_eq_range (f : H →ₐc[R] K)
    (hf : Function.Surjective f) (A : CommAlgCat.{x} R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
        (kerOfSurjective f hf) A =
      (BialgHom.mapDomain (A := A) f).range := by
  ext g
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨quotientKerPointsMulEquiv f hf A q,
      (quotientPointsHom_quotientKerPointsMulEquiv_apply f hf A q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(quotientKerPointsMulEquiv f hf A).symm q,
      quotientPointsHom_quotientKerPointsMulEquiv_symm_apply f hf A q⟩

/-- The bundled form of `quotientPointsSubgroup_kerOfSurjective_eq_range`: the points cut out by
the kernel of a surjective morphism are the range of its point map. -/
theorem quotientPointsSubgroup_kerOfSurjective_eq_range_mapPointsFunctor
    {H K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) (hf : Function.Surjective f.hom)
    (A : CommAlgCat.{x} R) :
    CommHopfAlgCat.quotientPointsSubgroup H (kerOfSurjective f.hom hf) A =
      ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A).hom.range :=
  quotientPointsSubgroup_kerOfSurjective_eq_range f.hom hf A

/-- The image of the points of the closed subgroup `Spec L → Spec K`, for a surjective coordinate
morphism `g : K ⟶ L`, under the homomorphism `Spec K → Spec H` represented by `f : H ⟶ K`. -/
theorem map_quotientPointsSubgroup_kerOfSurjective {H K L : _root_.CommHopfAlgCat.{v} R}
    (f : H ⟶ K) (g : K ⟶ L) (hg : Function.Surjective g.hom) (A : CommAlgCat.{x} R) :
    (CommHopfAlgCat.quotientPointsSubgroup K (kerOfSurjective g.hom hg) A).map
        (BialgHom.mapDomain (A := A) f.hom) =
      (BialgHom.mapDomain (A := A) (f ≫ g).hom).range :=
  (congrArg (Subgroup.map (BialgHom.mapDomain (A := A) f.hom))
    (quotientPointsSubgroup_kerOfSurjective_eq_range g.hom hg A)).trans
    ((MonoidHom.map_range _ _).trans (congrArg MonoidHom.range
      (by rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp])))

/-- The image of the points of a closed subgroup under a homomorphism, as the range of the
restriction of the homomorphism to the subgroup. -/
theorem map_quotientPointsSubgroup {H K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K)
    (J : HopfIdeal R K) (A : CommAlgCat.{x} R) :
    (CommHopfAlgCat.quotientPointsSubgroup K J A).map (BialgHom.mapDomain (A := A) f.hom) =
      (BialgHom.mapDomain (A := A) (f ≫ CommHopfAlgCat.mkQuotient K J).hom).range := by
  rw [← map_quotientPointsSubgroup_kerOfSurjective f _ (CommHopfAlgCat.mkQuotient_surjective K J)]
  simp only [CommHopfAlgCat.hom_mkQuotient, kerOfSurjective_mkBialgHom]

end CommSource

section Image

variable [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- If the restriction of a group morphism to a closed subgroup is a closed immersion,
the points of its scheme-theoretic image are precisely the images of its points.
Only the composite to the quotient Hopf algebra needs to be surjective. -/
theorem _root_.BialgHom.quotientPointsSubgroup_kerOfSurjective_comp_eq_map
    (f : H →ₐc[R] K) (J : HopfIdeal R K)
    (hJ : Function.Surjective ((Bialgebra.Quotient.mkBialgHom J.toIdeal).comp f))
    (A : CommAlgCat.{x} R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
        (kerOfSurjective ((Bialgebra.Quotient.mkBialgHom J.toIdeal).comp f) hJ) A =
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R K) J A).map
        (BialgHom.mapDomain (A := A) f) := by
  rw [quotientPointsSubgroup_kerOfSurjective_eq_range, BialgHom.mapDomain_comp,
    ← MonoidHom.map_range,
    ← quotientPointsSubgroup_kerOfSurjective_eq_range _
      (Bialgebra.Quotient.mkBialgHom_surjective J.toIdeal),
    kerOfSurjective_mkBialgHom]

/-- For a closed immersion of affine groups, the inverse image of a Hopf ideal
cuts out the image of the corresponding subgroup on points. -/
theorem _root_.BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map
    (f : H →ₐc[R] K) (hf : Function.Surjective f) (J : HopfIdeal R K)
    (A : CommAlgCat.{x} R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
        (J.comapOfSurjective f hf) A =
      (CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R K) J A).map
        (BialgHom.mapDomain (A := A) f) := by
  rw [comapOfSurjective_eq_kerOfSurjective]
  exact f.quotientPointsSubgroup_kerOfSurjective_comp_eq_map J _ A

end Image

/-- **Points of an image.** If a homomorphism `Spec K → Spec H`, represented by `f : H ⟶ K`,
restricts to a closed immersion on the closed subgroup cut out by `J`, then the points of the image
of this subgroup, cut out by `J.comap f`, are the images of its points. -/
theorem quotientPointsSubgroup_comap_eq_map {k : Type u} [CommRing k]
    {H K : _root_.CommHopfAlgCat.{v} k} (f : H ⟶ K) (J : HopfIdeal k K)
    [Module.Flat k (K ⧸ J.toIdeal)]
    [Module.Flat k (H ⧸ Ideal.comap (f.hom : H →+* K) J.toIdeal)]
    (hJ : Function.Surjective (f ≫ CommHopfAlgCat.mkQuotient K J).hom) (A : CommAlgCat.{x} k) :
    CommHopfAlgCat.quotientPointsSubgroup H (J.comap f.hom) A =
      (CommHopfAlgCat.quotientPointsSubgroup K J A).map (BialgHom.mapDomain (A := A) f.hom) := by
  rw [← CommHopfAlgCat.kerOfSurjective_comp_mkQuotient f J hJ]
  exact f.hom.quotientPointsSubgroup_kerOfSurjective_comp_eq_map J hJ A

end HopfIdeal

end TauCeti
