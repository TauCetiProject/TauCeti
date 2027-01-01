/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic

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

* `TauCeti.CommHopfAlgCat.noncommCoprod`: the coordinate morphism of `(x, y) ↦ f(x) g(y)`.
* `TauCeti.CommHopfAlgCat.mapDomain_noncommCoprod`: its effect on points.
* `TauCeti.CommHopfAlgCat.isCentralPoint_of_mapDomain_noncommCoprod_eq_one`: the points of its
  kernel are central if `X` is commutative and `g` is a closed immersion;
  `TauCeti.CommHopfAlgCat.isCentral_kernelHopfIdeal_noncommCoprod` is the same for the kernel as a
  subgroup scheme.

## References

* J. S. Milne, *Algebraic Groups* (2017), for homomorphisms of affine group schemes as natural
  homomorphisms of their groups of points.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe u w

namespace CommHopfAlgCat

open AffineGroup.Product

variable {R : Type u} [CommRing R] {H K L : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) (g : H ⟶ L)
  (hf : HopfAlgebra.IsCentralPoint (toConv f.hom.toAlgHom))

/-- The homomorphism `(x, y) ↦ f(x) g(y)` on points, for `f` central. -/
private noncomputable def noncommCoprodPoints (A : Type w) [CommRing A] [Algebra R A] :
    WithConv (K ⊗[R] L →ₐ[R] A) →* WithConv (H →ₐ[R] A) :=
  ((BialgHom.mapDomain f.hom).noncommCoprod (BialgHom.mapDomain g.hom) fun x _ ↦
    hf.commute_mapDomain x _).comp pointsMulEquiv.toMonoidHom

private theorem noncommCoprodPoints_apply {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K ⊗[R] L →ₐ[R] A)) :
    noncommCoprodPoints f g hf A x =
      BialgHom.mapDomain f.hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain g.hom (pointsMulEquiv x).2 :=
  rfl

private theorem noncommCoprodPoints_mapValue {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (x : WithConv (K ⊗[R] L →ₐ[R] A))
    (y : WithConv (H →ₐ[R] A)) (h : noncommCoprodPoints f g hf A x = y) :
    noncommCoprodPoints f g hf B (AlgHom.mapValue φ x) = AlgHom.mapValue φ y := by
  rw [← h, noncommCoprodPoints_apply, noncommCoprodPoints_apply, pointsMulEquiv_mapValue, map_mul,
    BialgHom.mapDomain_mapValue_apply, BialgHom.mapDomain_mapValue_apply]

/-- **The coordinate morphism of the product of two homomorphisms**: for `f : X → G` central and
`g : Y → G`, in coordinates `O(G) ⟶ O(X)` and `O(G) ⟶ O(Y)`, the homomorphism `X × Y → G`,
`(x, y) ↦ f(x) g(y)`. -/
noncomputable def noncommCoprod : H ⟶ _root_.CommHopfAlgCat.of R (K ⊗[R] L) :=
  homOfPoints (fun A ↦ HopfAlgebra.points (R := R) (H := H) A)
    (fun A ↦ (noncommCoprodPoints f g hf A).toMulHom) (fun _ ↦ MulEquiv.refl _)
    fun φ ↦ noncommCoprodPoints_mapValue f g hf φ.hom

/-- **The product of two homomorphisms on points**, with values in an `R`-algebra in any universe:
the point `(x, y)` goes to `f(x) g(y)`. -/
theorem mapDomain_noncommCoprod {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K ⊗[R] L →ₐ[R] A)) :
    BialgHom.mapDomain (noncommCoprod f g hf).hom x =
      BialgHom.mapDomain f.hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain g.hom (pointsMulEquiv x).2 := by
  rw [BialgHom.mapDomain_apply, ← noncommCoprodPoints_apply f g hf]
  unfold noncommCoprod
  exact apply_comp_homOfPoints (H := _root_.CommHopfAlgCat.of R (K ⊗[R] L)) (K := H)
    (A := CommAlgCat.of R A) _ _ _ (fun φ ↦ noncommCoprodPoints_mapValue f g hf φ.hom)
    (noncommCoprodPoints f g hf A) id (fun _ φ ↦ noncommCoprodPoints_mapValue f g hf φ) x

/-- The value of the product homomorphism at a pair of points. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_noncommCoprod_pointsMulEquiv_symm {A : Type w} [CommRing A] [Algebra R A]
    (x : WithConv (K →ₐ[R] A)) (y : WithConv (L →ₐ[R] A)) :
    BialgHom.mapDomain (noncommCoprod f g hf).hom (pointsMulEquiv.symm (x, y)) =
      BialgHom.mapDomain f.hom x * BialgHom.mapDomain g.hom y := by
  rw [mapDomain_noncommCoprod, MulEquiv.apply_symm_apply]

/-- **The kernel of `(x, y) ↦ f(x) g(y)` is central** if `X` is commutative and `g` is a closed
immersion. -/
theorem isCentralPoint_of_mapDomain_noncommCoprod_eq_one [Coalgebra.IsCocomm R K]
    (hg : Function.Surjective g.hom) {A : Type w} [CommRing A] [Algebra R A]
    {x : WithConv (K ⊗[R] L →ₐ[R] A)}
    (hx : BialgHom.mapDomain (noncommCoprod f g hf).hom x = 1) :
    HopfAlgebra.IsCentralPoint x := by
  rw [HopfAlgebra.isCentralPoint_tensorProduct_iff]
  refine ⟨HopfAlgebra.isCentralPoint_of_isCocomm _, ?_⟩
  rw [mapDomain_noncommCoprod, pointsMulEquiv_apply, mul_eq_one_iff_eq_inv'] at hx
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  refine Commute.of_map (f := BialgHom.mapDomain g.hom)
    (BialgHom.mapDomain_injective_of_surjective _ hg) ?_
  rw [BialgHom.mapDomain_mapValue_apply, hx, map_inv, ← BialgHom.mapDomain_mapValue_apply]
  exact (hf.commute_mapDomain _ _).inv_left

/-- **The kernel of `(x, y) ↦ f(x) g(y)` is a central subgroup scheme** if `X` is commutative and
`g` is a closed immersion. -/
theorem isCentral_kernelHopfIdeal_noncommCoprod [Coalgebra.IsCocomm R K]
    (hg : Function.Surjective g.hom) : (kernelHopfIdeal (noncommCoprod f g hf)).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A x hx
  refine isCentralPoint_of_mapDomain_noncommCoprod_eq_one f g hf hg ?_
  exact (BialgHom.mapDomain_apply _ _).trans ((mapPointsFunctor_app_eq_one_iff _ A x).mpr hx)

/-- The product of `f` and `g`, restricted along an isomorphism `Y' ≅ Y`, is the product of `f` and
the restriction of `g`. -/
@[reassoc (attr := simp)]
theorem noncommCoprod_comp_tensorProductCongr_refl_hom {L' : _root_.CommHopfAlgCat.{u} R}
    (e : L ≅ L') :
    noncommCoprod f g hf ≫ (_root_.CommHopfAlgCat.tensorProductCongr (Iso.refl K) e).hom =
      noncommCoprod f (g ≫ e.hom) hf := by
  refine hom_ext_of_apply_points (fun _ ↦ id) (fun _ ↦ Function.injective_id) fun A x ↦ ?_
  simp only [id_eq, ← BialgHom.mapDomain_apply]
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    mapDomain_noncommCoprod, mapDomain_noncommCoprod, pointsMulEquiv_apply, pointsMulEquiv_apply]
  simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, _root_.CommHopfAlgCat.hom_comp,
    _root_.CommHopfAlgCat.tensorProductCongr_hom_hom, Bialgebra.TensorProduct.map_comp_includeLeft,
    Bialgebra.TensorProduct.map_comp_includeRight, Iso.refl_hom, BialgHom.comp_assoc,
    CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.comp_id]

end CommHopfAlgCat

end TauCeti
