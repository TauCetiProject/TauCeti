/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The product of a central homomorphism and a homomorphism

Let `X`, `Y` and `G` be affine group schemes over a commutative ring `R`, and let `f : X → G` and
`g : Y → G` be homomorphisms. If `f` is central, then `(x, y) ↦ f(x) g(y)` is a homomorphism
`X × Y → G`. This file constructs its coordinate morphism.

Centrality of `f` is the condition `TauCeti.HopfAlgebra.IsCentralPoint` on the point of `G` with
values in the coordinate ring of `X` which is given by `f`. The morphism is determined by its effect
on points with values in `R`-algebras in the universe of `R`, and has the same effect on points with
values in an `R`-algebra in any universe.

## Main declarations

* `TauCeti.HopfAlgebra.IsCentralPoint.commute_mapDomain`: the values of a central homomorphism
  commute with all points.
* `TauCeti.CommHopfAlgCat.centralProduct`: the coordinate morphism of `(x, y) ↦ f(x) g(y)`.
* `TauCeti.CommHopfAlgCat.mapDomain_centralProduct`: its effect on points.
* `TauCeti.CommHopfAlgCat.isCentralPoint_of_mapDomain_centralProduct_eq_one`: the points of its
  kernel are central if `X` is commutative and `g` is a closed immersion.

## References

* J. S. Milne, *Algebraic Groups* (2017), for homomorphisms of affine group schemes as natural
  homomorphisms of their groups of points.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe u w

/-- **The values of a central homomorphism commute with all points.** -/
theorem HopfAlgebra.IsCentralPoint.commute_mapDomain {R H K : Type*} [CommRing R] [Ring H]
    [_root_.Bialgebra R H] [CommRing K] [_root_.Bialgebra R K] {f : H →ₐc[R] K}
    (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom)) {A : Type*} [CommRing A] [Algebra R A]
    (x : WithConv (K →ₐ[R] A)) (y : WithConv (H →ₐ[R] A)) :
    Commute (BialgHom.mapDomain f x) y := by
  simpa only [AlgHom.mapValue_apply, ofConv_toConv, ← BialgHom.mapDomain_apply] using
    hf.commute_mapValue x.ofConv y

namespace CommHopfAlgCat

open AffineGroup.Product

variable {R : Type u} [CommRing R] {H K L : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) (g : H ⟶ L)
  (hf : HopfAlgebra.IsCentralPoint (toConv f.hom.toAlgHom))

/-- The homomorphism `(x, y) ↦ f(x) g(y)` on points, for `f` central. -/
private noncomputable def centralProductPoints (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (K ⊗[R] L →ₐ[R] A) →* WithConv (H →ₐ[R] A) :=
  ((BialgHom.mapDomain f.hom).noncommCoprod (BialgHom.mapDomain g.hom) fun x _ ↦
    hf.commute_mapDomain x _).comp pointsMulEquiv.toMonoidHom

private theorem centralProductPoints_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K ⊗[R] L →ₐ[R] A)) :
    centralProductPoints f g hf A x =
      BialgHom.mapDomain f.hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain g.hom (pointsMulEquiv x).2 :=
  rfl

private theorem centralProductPoints_mapValue {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (x : WithConv (K ⊗[R] L →ₐ[R] A))
    (y : WithConv (H →ₐ[R] A)) (h : centralProductPoints f g hf A x = y) :
    centralProductPoints f g hf B (AlgHom.mapValue φ x) = AlgHom.mapValue φ y := by
  rw [← h, centralProductPoints_apply, centralProductPoints_apply, pointsMulEquiv_mapValue, map_mul,
    BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply]

/-- **The coordinate morphism of the product of two homomorphisms**: for `f : X → G` central and
`g : Y → G`, in coordinates `O(G) ⟶ O(X)` and `O(G) ⟶ O(Y)`, the homomorphism `X × Y → G`,
`(x, y) ↦ f(x) g(y)`. -/
noncomputable def centralProduct : H ⟶ _root_.CommHopfAlgCat.of R (K ⊗[R] L) :=
  homOfPoints (fun A ↦ HopfAlgebra.points (R := R) (H := H) A)
    (fun A ↦ (centralProductPoints f g hf A).toMulHom) (fun _ ↦ MulEquiv.refl _)
    fun φ ↦ centralProductPoints_mapValue f g hf φ.hom

/-- **The product of two homomorphisms on points**, with values in an `R`-algebra in any universe:
the point `(x, y)` goes to `f(x) g(y)`. -/
theorem mapDomain_centralProduct {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K ⊗[R] L →ₐ[R] A)) :
    BialgHom.mapDomain (centralProduct f g hf).hom x =
      BialgHom.mapDomain f.hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain g.hom (pointsMulEquiv x).2 := by
  rw [BialgHom.mapDomain_apply, ← centralProductPoints_apply f g hf]
  unfold centralProduct
  exact apply_comp_homOfPoints (H := _root_.CommHopfAlgCat.of R (K ⊗[R] L)) (K := H)
    (A := CommAlgCat.of R A) _ _ _ (fun φ ↦ centralProductPoints_mapValue f g hf φ.hom)
    (centralProductPoints f g hf A) id (fun _ φ ↦ centralProductPoints_mapValue f g hf φ) x

/-- The value of the product homomorphism at a pair of points. -/
theorem mapDomain_centralProduct_pointsMulEquiv_symm {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K →ₐ[R] A)) (y : WithConv (L →ₐ[R] A)) :
    BialgHom.mapDomain (centralProduct f g hf).hom (pointsMulEquiv.symm (x, y)) =
      BialgHom.mapDomain f.hom x * BialgHom.mapDomain g.hom y := by
  rw [mapDomain_centralProduct, MulEquiv.apply_symm_apply]

/-- **The kernel of `(x, y) ↦ f(x) g(y)` is central** if `X` is commutative and `g` is a closed
immersion. -/
theorem isCentralPoint_of_mapDomain_centralProduct_eq_one [Coalgebra.IsCocomm R K]
    (hg : Function.Surjective g.hom) {A : Type w} [CommRing A] [Algebra R A]
    {x : WithConv (K ⊗[R] L →ₐ[R] A)}
    (hx : BialgHom.mapDomain (centralProduct f g hf).hom x = 1) :
    HopfAlgebra.IsCentralPoint x := by
  rw [HopfAlgebra.isCentralPoint_tensorProduct_iff]
  refine ⟨HopfAlgebra.isCentralPoint_of_isCocomm _, ?_⟩
  rw [mapDomain_centralProduct, pointsMulEquiv_apply, mul_eq_one_iff_eq_inv'] at hx
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  refine Commute.of_map (f := BialgHom.mapDomain g.hom)
    (BialgHom.mapDomain_injective_of_surjective _ hg) ?_
  rw [BialgHom.mapDomain_mapValue_apply, hx, map_inv, ← BialgHom.mapDomain_mapValue_apply]
  exact (hf.commute_mapDomain _ _).inv_left

end CommHopfAlgCat

end TauCeti
