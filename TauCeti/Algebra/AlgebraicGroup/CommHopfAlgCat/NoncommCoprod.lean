/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SectionProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic

/-!
# The product of two commuting homomorphisms

Let `X`, `Y` and `G` be affine group schemes over a commutative ring `R`, and let `f : X → G` and
`g : Y → G` be homomorphisms. If the values of `f` commute with those of `g`, then
`(x, y) ↦ f(x) g(y)` is a homomorphism `X × Y → G`. This file constructs its coordinate morphism.

It is enough that the values commute at the universal pair of points, the two projections of
`X × Y`. This holds in particular if `f` is central, by
`TauCeti.HopfAlgebra.IsCentralPoint.commute_mapDomain`. The underlying algebra map is
`CommHopfAlgCat.Hom.sectionProductAlgHom`, the coordinate map of `(x, y) ↦ f(x) g(y)` as a morphism
of schemes; it is a homomorphism of bialgebras because the values commute. The name is that of
Mathlib's `MonoidHom.noncommCoprod`, the same construction for groups.

## Main declarations

* `CommHopfAlgCat.Hom.noncommCoprod`: the coordinate morphism of `(x, y) ↦ f(x) g(y)`.
* `CommHopfAlgCat.Hom.noncommCoprod_hom_toAlgHom`: its underlying algebra map.
* `CommHopfAlgCat.Hom.mapDomain_noncommCoprod`: its effect on points.
* `CommHopfAlgCat.Hom.isCentralPoint_of_mapDomain_noncommCoprod_eq_one`: the points of its kernel
  are central if `X` is commutative and `g` is a closed immersion;
  `CommHopfAlgCat.Hom.isCentral_kernelHopfIdeal_noncommCoprod` is the same for the kernel as a
  subgroup scheme.

## References

* J. S. Milne, *Algebraic Groups* (2017), for homomorphisms of affine group schemes as natural
  homomorphisms of their groups of points.
-/

public section

open CategoryTheory TensorProduct WithConv
open TauCeti TauCeti.CommHopfAlgCat TauCeti.AffineGroup.Product

universe u w

namespace CommHopfAlgCat.Hom

variable {R : Type u} [CommRing R] {H K L : CommHopfAlgCat.{u} R} (f : H ⟶ K) (g : H ⟶ L)

private theorem toConv_comp_sectionProductAlgHom_eq {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K ⊗[R] L →ₐ[R] A)) :
    toConv (x.ofConv.comp (f.sectionProductAlgHom g.hom.toAlgHom)) =
      BialgHom.mapDomain f.hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain g.hom (pointsMulEquiv x).2 := by
  rw [toConv_comp_sectionProductAlgHom, pointsMulEquiv_apply]
  simp only [BialgHom.mapDomain_apply, Bialgebra.TensorProduct.includeLeft_toAlgHom,
    Bialgebra.TensorProduct.includeRight_toAlgHom]

variable {f g}

/-- **Commuting can be tested at the universal pair of points**: if the values of `f` and `g` at the
two projections of `X × Y` commute, then so do all their values. -/
theorem commute_mapDomain_of_includeLeft_includeRight
    (hfg : Commute
      (BialgHom.mapDomain f.hom
        (toConv (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] L)))
      (BialgHom.mapDomain g.hom
        (toConv (Algebra.TensorProduct.includeRight : L →ₐ[R] K ⊗[R] L))))
    {A : Type w} [CommRing A] [Algebra R A] (x : WithConv (K →ₐ[R] A)) (y : WithConv (L →ₐ[R] A)) :
    Commute (BialgHom.mapDomain f.hom x) (BialgHom.mapDomain g.hom y) := by
  have h := hfg.map
    (AlgHom.mapValue (H := H) (Algebra.TensorProduct.productMap x.ofConv y.ofConv))
  rwa [← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_mapValue_apply,
    AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right,
    toConv_ofConv, toConv_ofConv] at h

variable (f g)
variable
  (hfg : Commute
    (BialgHom.mapDomain f.hom (toConv (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] L)))
    (BialgHom.mapDomain g.hom (toConv (Algebra.TensorProduct.includeRight : L →ₐ[R] K ⊗[R] L))))

/-- **The coordinate morphism of the product of two homomorphisms**: for `f : X → G` and
`g : Y → G` whose values commute, in coordinates `O(G) ⟶ O(X)` and `O(G) ⟶ O(Y)`, the homomorphism
`X × Y → G`, `(x, y) ↦ f(x) g(y)`. -/
noncomputable def noncommCoprod : H ⟶ CommHopfAlgCat.of R (K ⊗[R] L) :=
  CommHopfAlgCat.ofHom <| .ofAlgHom (f.sectionProductAlgHom g.hom.toAlgHom)
    (toConv_injective <| by
      rw [← Bialgebra.ofConv_one_eq_counitAlgHom, toConv_comp_sectionProductAlgHom_eq,
        ← Bialgebra.ofConv_one_eq_counitAlgHom, toConv_ofConv]
      simp only [map_one, Prod.fst_one, Prod.snd_one, mul_one])
    (AlgHom.map_comp_comulAlgHom_of_mul _ fun x y ↦ by
      simp only [toConv_comp_sectionProductAlgHom_eq, map_mul, Prod.fst_mul, Prod.snd_mul]
      exact (commute_mapDomain_of_includeLeft_includeRight hfg _ _).mul_mul_mul_comm _ _)

/-- The algebra map underlying the coordinate morphism of `(x, y) ↦ f(x) g(y)` is the one attached
to the same morphism of schemes. -/
@[simp]
theorem noncommCoprod_hom_toAlgHom :
    (f.noncommCoprod g hfg).hom.toAlgHom = f.sectionProductAlgHom g.hom.toAlgHom :=
  (rfl)

/-- **The product of two homomorphisms on points**, with values in an `R`-algebra in any universe:
the point `(x, y)` goes to `f(x) g(y)`. -/
theorem mapDomain_noncommCoprod {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K ⊗[R] L →ₐ[R] A)) :
    BialgHom.mapDomain (f.noncommCoprod g hfg).hom x =
      BialgHom.mapDomain f.hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain g.hom (pointsMulEquiv x).2 := by
  rw [BialgHom.mapDomain_apply, noncommCoprod_hom_toAlgHom, toConv_comp_sectionProductAlgHom_eq]

/-- The value of the product homomorphism at a pair of points. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_noncommCoprod_pointsMulEquiv_symm {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K →ₐ[R] A)) (y : WithConv (L →ₐ[R] A)) :
    BialgHom.mapDomain (f.noncommCoprod g hfg).hom (pointsMulEquiv.symm (x, y)) =
      BialgHom.mapDomain f.hom x * BialgHom.mapDomain g.hom y := by
  rw [mapDomain_noncommCoprod, MulEquiv.apply_symm_apply]

/-- **The kernel of `(x, y) ↦ f(x) g(y)` is central** if `X` is commutative and `g` is a closed
immersion. -/
theorem isCentralPoint_of_mapDomain_noncommCoprod_eq_one [Coalgebra.IsCocomm R K]
    (hg : Function.Surjective g.hom) {A : Type w} [CommRing A] [Algebra R A]
    {x : WithConv (K ⊗[R] L →ₐ[R] A)}
    (hx : BialgHom.mapDomain (f.noncommCoprod g hfg).hom x = 1) :
    HopfAlgebra.IsCentralPoint x := by
  rw [HopfAlgebra.isCentralPoint_tensorProduct_iff]
  refine ⟨HopfAlgebra.isCentralPoint_of_isCocomm _, ?_⟩
  rw [mapDomain_noncommCoprod, pointsMulEquiv_apply, mul_eq_one_iff_eq_inv'] at hx
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  refine Commute.of_map (f := BialgHom.mapDomain g.hom)
    (BialgHom.mapDomain_injective_of_surjective _ hg) ?_
  rw [BialgHom.mapDomain_mapValue_apply, hx, map_inv, ← BialgHom.mapDomain_mapValue_apply]
  exact (commute_mapDomain_of_includeLeft_includeRight hfg _ _).inv_left

/-- **The kernel of `(x, y) ↦ f(x) g(y)` is a central subgroup scheme** if `X` is commutative and
`g` is a closed immersion. -/
theorem isCentral_kernelHopfIdeal_noncommCoprod [Coalgebra.IsCocomm R K]
    (hg : Function.Surjective g.hom) : (kernelHopfIdeal (f.noncommCoprod g hfg)).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A x hx
  refine isCentralPoint_of_mapDomain_noncommCoprod_eq_one f g hfg hg ?_
  exact (BialgHom.mapDomain_apply _ _).trans ((mapPointsFunctor_app_eq_one_iff _ A x).mpr hx)

/-- The product of `f` and `g`, restricted along isomorphisms `X' ≅ X` and `Y' ≅ Y`, is the product
of the restrictions of `f` and `g`. -/
@[reassoc (attr := simp)]
theorem noncommCoprod_comp_tensorProductCongr_hom {K' L' : CommHopfAlgCat.{u} R}
    (e₁ : K ≅ K') (e₂ : L ≅ L') :
    f.noncommCoprod g hfg ≫ (CommHopfAlgCat.tensorProductCongr e₁ e₂).hom =
      (f ≫ e₁.hom).noncommCoprod (g ≫ e₂.hom) (by
        rw [hom_comp, hom_comp, BialgHom.mapDomain_comp, BialgHom.mapDomain_comp]
        exact commute_mapDomain_of_includeLeft_includeRight hfg _ _) := by
  refine hom_ext_of_apply_points (fun _ ↦ id) (fun _ ↦ Function.injective_id) fun A x ↦ ?_
  simp only [id_eq, ← BialgHom.mapDomain_apply]
  rw [CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    mapDomain_noncommCoprod, mapDomain_noncommCoprod, pointsMulEquiv_apply, pointsMulEquiv_apply]
  simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.tensorProductCongr_hom_hom, Bialgebra.TensorProduct.map_comp_includeLeft,
    Bialgebra.TensorProduct.map_comp_includeRight, BialgHom.comp_assoc]

end CommHopfAlgCat.Hom
