/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import TauCeti.Algebra.AlgebraicGroup.Hopf.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.CategoryTheory.Aut.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation

/-!
# Inner conjugation in Hopf coordinates

An `R`-valued point `g` of an affine group acts on all algebra-valued points by inner
conjugation. This file packages `HopfAlgebra.pointConjugationBialgEquiv` as an isomorphism
in the category of commutative Hopf algebras and identifies its action on the functor of points.

The coordinate morphism is characterized both on arbitrary algebra-valued points and as an
algebra map. The latter is evaluation of the universal conjugation morphism at `g` in its first
factor:

```text
H --conj#--> H ⊗ H --(g ⊗ id)--> H.
```

## Main declarations

* `CommHopfAlgCat.innerConjugationIso`: the corresponding coordinate Hopf-algebra
  automorphism.
* `CommHopfAlgCat.innerConjugationIso_hom_toAlgHom`: its explicit coordinate formula, and
  `CommHopfAlgCat.innerConjugationIso_hom_hom`: its underlying bialgebra morphism.
* `CommHopfAlgCat.innerConjugationIso_eq_refl_iff`: conjugation by a point is trivial exactly when
  the point is central. In particular, inner automorphisms of a commutative group are trivial
  (`CommHopfAlgCat.innerConjugationIso_eq_refl`).
* `CommHopfAlgCat.innerConjugationIso_hom_comp_self_eq_id_iff`: conjugation by a point is an
  involution exactly when the square of the point is central.
* `CommHopfAlgCat.innerAut`: the action of the group of `R`-valued points by inner automorphisms.
  By `CommHopfAlgCat.innerAut_eq_one_iff` the central points are those that act trivially, and
  by `TauCeti.CommHopfAlgCat.normal_range_innerAut` its range is normal in the automorphism group.
* `CategoryTheory.Iso.conjAut_mem_range_innerAut_iff`: transport along an isomorphism of affine
  groups preserves these inner automorphisms.
* `CommHopfAlgCat.Hom.innerConjugationIso_hom_comp`: naturality in the coordinate algebra,
  from `BialgHom.comp_pointConjugationAlgHom_mapDomain`.
* `TauCeti.CommHopfAlgCat.trans_innerConjugationIso` and `TauCeti.CommHopfAlgCat.conjAut_innerAut`:
  an isomorphism of affine groups carries inner automorphisms to inner automorphisms.
* `TauCeti.CommHopfAlgCat.mapDomain_innerConjugationIso_hom`: its action on algebra-valued points in
  terms of `BialgHom.mapDomain`.
* `CommHopfAlgCat.innerConjugationIso_tensorProduct`: inner conjugation on a product group is
  the product of the inner conjugations on the factors.
* `CommHopfAlgCat.mapPointsFunctor_innerConjugationIso_hom`: its natural action on
  algebra-valued points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§3.5 and 10.20.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.
* The Tau Ceti contributors, prior formalization of inner conjugation,
  [TauCeti#5490](https://github.com/TauCetiProject/TauCeti/pull/5490),
  commit `8419e7ceed8e87e7a14be030b7a0dda52aea2d41`.
-/

public section

open CategoryTheory TauCeti

universe u v

variable {R : Type u} [CommRing R]

namespace CommHopfAlgCat

variable (H : _root_.CommHopfAlgCat.{u} R)

/-- The coordinate Hopf-algebra automorphism representing conjugation by an `R`-valued point.

Contravariance means that its underlying coordinate map is the pullback of the pointwise inner
automorphism. -/
noncomputable def innerConjugationIso
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) : H ≅ H :=
  _root_.CommHopfAlgCat.isoMk (HopfAlgebra.pointConjugationBialgEquiv g)

/-- The coordinate algebra map of inner conjugation is the point-conjugation algebra map. -/
@[simp]
theorem innerConjugationIso_hom_toAlgHom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (innerConjugationIso H g).hom.hom.toAlgHom =
      HopfAlgebra.pointConjugationAlgHom g := by
  simp only [innerConjugationIso, _root_.CommHopfAlgCat.isoMk_hom,
    _root_.CommHopfAlgCat.hom_ofHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]

/-- Evaluating the pullback of a function by inner conjugation at a point gives
its value at the conjugated point. -/
@[simp]
theorem innerConjugationIso_hom_apply (g y : WithConv (H →ₐ[R] R)) (a : H) :
    y.ofConv ((H.innerConjugationIso g).hom a) = (g * y * g⁻¹).ofConv a := by
  rw [← BialgHom.coe_toAlgHom, ← AlgHom.comp_apply, innerConjugationIso_hom_toAlgHom]
  exact DFunLike.congr_fun
    (congrArg WithConv.ofConv (HopfAlgebra.comp_pointConjugationAlgHom_self g y)) a

/-- The coordinate bialgebra morphism of inner conjugation is the point-conjugation bialgebra
equivalence. -/
theorem innerConjugationIso_hom_hom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (innerConjugationIso H g).hom.hom =
      (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom :=
  BialgHom.coe_toAlgHom_injective <| by
    rw [innerConjugationIso_hom_toAlgHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]

/-- Conjugation by the identity point is the identity coordinate Hopf-algebra automorphism. -/
@[simp]
theorem innerConjugationIso_one :
    innerConjugationIso H
        (1 : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) =
      Iso.refl H := by
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  simp only [innerConjugationIso_hom_toAlgHom, HopfAlgebra.pointConjugationAlgHom_one,
    Iso.refl_hom, _root_.CommHopfAlgCat.hom_id]

/-- Conjugation by an `R`-valued point is trivial exactly when the point is central, that is, when
it commutes with the points over every `R`-algebra. -/
theorem innerConjugationIso_eq_refl_iff
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    innerConjugationIso H g = Iso.refl H ↔ HopfAlgebra.IsCentralPoint g := by
  refine ⟨fun hg ↦ (HopfAlgebra.isCentralPoint_def g).mpr fun B _ _ φ h ↦ ?_, fun hg ↦ ?_⟩
  · have hid : HopfAlgebra.pointConjugationAlgHom g = AlgHom.id R H := by
      simp only [← innerConjugationIso_hom_toAlgHom, hg, Iso.refl_hom,
        _root_.CommHopfAlgCat.hom_id]
    have hconj := HopfAlgebra.comp_pointConjugationAlgHom g h
    rw [hid, AlgHom.comp_id, WithConv.toConv_ofConv, eq_mul_inv_iff_mul_eq] at hconj
    rw [Subsingleton.elim φ (Algebra.ofId R B)]
    exact hconj.symm
  · apply Iso.ext
    apply _root_.CommHopfAlgCat.hom_ext
    apply BialgHom.coe_toAlgHom_injective
    apply WithConv.toConv_injective
    rw [innerConjugationIso_hom_toAlgHom, HopfAlgebra.toConv_pointConjugationAlgHom,
      (hg.commute_mapValue (Algebra.ofId R H) _).eq, mul_inv_cancel_right]
    simp only [Iso.refl_hom, _root_.CommHopfAlgCat.hom_id]

/-- Inner automorphisms of a commutative group, for example of a torus, are trivial. -/
@[simp]
theorem innerConjugationIso_eq_refl [Coalgebra.IsCocomm R H]
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    innerConjugationIso H g = Iso.refl H :=
  (innerConjugationIso_eq_refl_iff H g).mpr (HopfAlgebra.isCentralPoint_of_isCocomm g)

/-- Coordinate pullback reverses the pointwise composition order: the coordinate automorphism for
conjugation by `g * h` is the composite for `g` followed by the one for `h`. -/
@[simp]
theorem innerConjugationIso_mul
    (g h : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    innerConjugationIso H (g * h) =
      (innerConjugationIso H g).trans (innerConjugationIso H h) := by
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  simp only [innerConjugationIso_hom_toAlgHom, HopfAlgebra.pointConjugationAlgHom_mul,
    Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom]

/-- The coordinate automorphism for conjugation by an inverse point is the inverse coordinate
automorphism. -/
@[simp]
theorem innerConjugationIso_inv_point
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    innerConjugationIso H g⁻¹ = (innerConjugationIso H g).symm := by
  apply Iso.ext
  apply (cancel_mono (innerConjugationIso H g).hom).mp
  rw [Iso.symm_hom, Iso.inv_hom_id]
  rw [← Iso.trans_hom, ← innerConjugationIso_mul, inv_mul_cancel,
    innerConjugationIso_one, Iso.refl_hom]

/-- Conjugation by a point is an involution exactly when the square of the point is central. -/
theorem innerConjugationIso_hom_comp_self_eq_id_iff
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (innerConjugationIso H g).hom ≫ (innerConjugationIso H g).hom = 𝟙 H ↔
      HopfAlgebra.IsCentralPoint (g * g) := by
  rw [← innerConjugationIso_eq_refl_iff, innerConjugationIso_mul, Iso.ext_iff, Iso.trans_hom,
    Iso.refl_hom]

/-- The action of the group `G(R)` on the coordinate ring by inner automorphisms. On points, `g`
acts by `x ↦ g x g⁻¹`, see
`TauCeti.CommHopfAlgCat.pointsAction_innerAut`. -/
noncomputable def innerAut : WithConv (H →ₐ[R] R) →* Aut H where
  toFun g := .of (H.innerConjugationIso g⁻¹)
  map_one' := by
    ext1
    rw [inv_one]
    exact H.innerConjugationIso_one
  map_mul' g h := by
    ext1
    rw [mul_inv_rev]
    exact H.innerConjugationIso_mul h⁻¹ g⁻¹

/-- The isomorphism of `innerAut g` is the pullback along the conjugation with `g⁻¹`. -/
@[simp]
theorem innerAut_asIso (g : WithConv (H →ₐ[R] R)) :
    (H.innerAut g).asIso = H.innerConjugationIso g⁻¹ :=
  (rfl)

/-- A point acts trivially by inner automorphisms exactly when it is central. -/
@[simp]
theorem innerAut_eq_one_iff (g : WithConv (H →ₐ[R] R)) :
    H.innerAut g = 1 ↔ HopfAlgebra.IsCentralPoint g := by
  rw [Aut.ext_iff, innerAut_asIso, Aut.one_asIso, innerConjugationIso_eq_refl_iff]
  exact ⟨fun h ↦ inv_inv g ▸ h.inv, HopfAlgebra.IsCentralPoint.inv⟩

/-- The inverse coordinate algebra map is point conjugation by the inverse point. -/
theorem innerConjugationIso_inv_toAlgHom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (innerConjugationIso H g).inv.hom.toAlgHom =
      HopfAlgebra.pointConjugationAlgHom g⁻¹ := by
  rw [← Iso.symm_hom, ← innerConjugationIso_inv_point, innerConjugationIso_hom_toAlgHom]

/-- A coordinate Hopf-algebra morphism intertwines inner conjugation by a ground-ring point
with inner conjugation by its image on points. -/
@[reassoc]
theorem Hom.innerConjugationIso_hom_comp {K L : CommHopfAlgCat.{u} R}
    (f : K ⟶ L) (g : HopfAlgebra.points (R := R) (H := L) (CommAlgCat.of R R)) :
    (K.innerConjugationIso (f.mapPointsFunctor.app (CommAlgCat.of R R) g)).hom ≫ f =
      f ≫ (L.innerConjugationIso g).hom := by
  apply hom_ext
  apply BialgHom.coe_toAlgHom_injective
  have hg : f.mapPointsFunctor.app (CommAlgCat.of R R) g = BialgHom.mapDomain f.hom g :=
    (Hom.mapPointsFunctor_app_apply f _ g).trans (BialgHom.mapDomain_apply f.hom g).symm
  rw [hg]
  simpa only [hom_comp, BialgHom.comp_toAlgHom,
    innerConjugationIso_hom_toAlgHom] using f.hom.comp_pointConjugationAlgHom_mapDomain g

/-- The coordinate inner automorphism induces natural inner conjugation on points over
commutative value algebras in any universe. -/
@[simp]
theorem mapPointsFunctor_innerConjugationIso_hom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, v} (innerConjugationIso H g).hom =
      (HopfAlgebra.innerConjugationPointNatIso H g).hom := by
  apply HopfAlgebra.pointsFunctor_hom_ext
  intro A x
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, innerConjugationIso_hom_toAlgHom,
    HopfAlgebra.comp_pointConjugationAlgHom, HopfAlgebra.innerConjugationPointNatIso_hom_app_apply]
  rw [HopfAlgebra.extendPoint_apply H A g, AlgHom.mapValue_apply]

/-- The inverse coordinate inner automorphism induces the inverse natural inner conjugation
on points over commutative value algebras in any universe. -/
@[simp]
theorem mapPointsFunctor_innerConjugationIso_inv
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, v} (innerConjugationIso H g).inv =
      (HopfAlgebra.innerConjugationPointNatIso H g).inv := by
  rw [← Iso.symm_hom, ← innerConjugationIso_inv_point,
    mapPointsFunctor_innerConjugationIso_hom,
    HopfAlgebra.innerConjugationPointNatIso_inv_point, Iso.symm_hom]

open TensorProduct in
/-- **Inner conjugation on a product.** Conjugation of `G₁ × G₂` by a point `g` is the product of
the conjugations by the two components of `g`. -/
theorem innerConjugationIso_tensorProduct (H K : CommHopfAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := of R (H ⊗[R] K)) (CommAlgCat.of R R)) :
    (of R (H ⊗[R] K)).innerConjugationIso g =
      tensorProductCongr
        (H.innerConjugationIso ((includeLeft H K).mapPointsFunctor.app (CommAlgCat.of R R) g))
        (K.innerConjugationIso
          ((includeRight H K).mapPointsFunctor.app (CommAlgCat.of R R) g)) := by
  apply Iso.ext
  apply tensorProduct_hom_ext
  · rw [← (includeLeft H K).innerConjugationIso_hom_comp g,
      includeLeft_comp_tensorProductCongr_hom]
  · rw [← (includeRight H K).innerConjugationIso_hom_comp g,
      includeRight_comp_tensorProductCongr_hom]

end CommHopfAlgCat

open CategoryTheory WithConv
open _root_.CommHopfAlgCat (innerAut innerAut_asIso)

namespace TauCeti.CommHopfAlgCat

universe w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Monoid Θ]

/-- **Inner automorphisms along an isomorphism of affine groups.** Let `e : H ≅ L` be an isomorphism
of coordinate rings. Then `e` followed by the conjugation by a point `g` of `Spec L` is the
conjugation by the image of `g` in `Spec H` followed by `e`. -/
theorem trans_innerConjugationIso {L : _root_.CommHopfAlgCat.{u} R} (e : H ≅ L)
    (g : WithConv (L →ₐ[R] R)) :
    e ≪≫ L.innerConjugationIso g =
      H.innerConjugationIso (BialgHom.mapDomain e.hom.hom g) ≪≫ e := by
  have hg : BialgHom.mapDomain e.hom.hom g =
      e.hom.mapPointsFunctor.app (CommAlgCat.of R R) g :=
    (BialgHom.mapDomain_apply _ g).trans
      (e.hom.mapPointsFunctor_app_apply (CommAlgCat.of R R) g).symm
  ext1
  rw [Iso.trans_hom, Iso.trans_hom, hg]
  exact (e.hom.innerConjugationIso_hom_comp g).symm

/-- Conjugation by an isomorphism `e` of coordinate rings carries the inner automorphism of a point
to the inner automorphism of its image. -/
@[simp]
theorem conjAut_innerAut {L : _root_.CommHopfAlgCat.{u} R} (e : H ≅ L) (g : WithConv (H →ₐ[R] R)) :
    e.conjAut (H.innerAut g) = L.innerAut (BialgHom.mapDomain e.inv.hom g) := by
  have h : e.symm ≪≫ H.innerConjugationIso g⁻¹ =
      L.innerConjugationIso (BialgHom.mapDomain e.inv.hom g)⁻¹ ≪≫ e.symm := by
    simpa only [Iso.symm_hom, map_inv] using trans_innerConjugationIso e.symm g⁻¹
  ext1
  rw [Iso.conjAut_apply, innerAut_asIso, ← Iso.trans_assoc, h]
  simp only [innerAut_asIso, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- The conjugate of an inner automorphism with an automorphism `σ` is the inner automorphism of the
image of the point under `σ`. -/
@[simp]
theorem mul_innerAut_mul_inv (σ : Aut H) (g : WithConv (H →ₐ[R] R)) :
    σ * H.innerAut g * σ⁻¹ = H.innerAut (BialgHom.mapDomain σ.asIso.inv.hom g) := by
  rw [← Aut.asIso_conjAut, conjAut_innerAut]

/-- The coordinate isomorphism of conjugation by `g` induces conjugation by `g` on points. -/
theorem mapDomain_innerConjugationIso_hom (A : Type w') [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (H.innerConjugationIso g).hom.hom x =
      AlgHom.mapValue (Algebra.ofId R A) g * x * (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  rw [H.innerConjugationIso_hom_hom, HopfAlgebra.mapDomain_pointConjugationBialgEquiv]

/-- The inverse of the coordinate isomorphism of conjugation by `g` induces conjugation by `g⁻¹` on
points. -/
theorem mapDomain_innerConjugationIso_inv (A : Type w') [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] R)) (x : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (H.innerConjugationIso g).inv.hom x =
      (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ * x * AlgHom.mapValue (Algebra.ofId R A) g := by
  rw [← Iso.symm_hom, ← H.innerConjugationIso_inv_point, mapDomain_innerConjugationIso_hom, map_inv,
    inv_inv]

/-- The inner automorphism of `g` acts on points by conjugation with `g`. -/
@[simp]
theorem pointsAction_innerAut (A : Type w') [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] R))
    (x : WithConv (H →ₐ[R] A)) :
    pointsAction H.innerAut A g x =
      AlgHom.mapValue (Algebra.ofId R A) g * x * (AlgHom.mapValue (Algebra.ofId R A) g)⁻¹ := by
  rw [pointsAction_apply, ← map_inv H.innerAut, innerAut_asIso, inv_inv,
    mapDomain_innerConjugationIso_hom]

/-- Transport along an isomorphism of affine groups preserves the inner automorphisms given by
rational points. -/
theorem _root_.CategoryTheory.Iso.conjAut_mem_range_innerAut_iff {H' : _root_.CommHopfAlgCat.{u} R}
    (e : H ≅ H') {a : Aut H} : e.conjAut a ∈ H'.innerAut.range ↔ a ∈ H.innerAut.range := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ hg ▸ ⟨_, (conjAut_innerAut e g).symm⟩⟩
  rintro ⟨g, hg⟩
  exact ⟨_, (conjAut_innerAut e.symm g).symm.trans <| by
    rw [hg, ← Iso.conjAut_symm_apply, MulEquiv.symm_apply_apply]⟩

/-- The inner automorphism of the point `θ g` is the conjugate with `θ` of the inner automorphism
of `g`. -/
theorem innerAut_pointsAction (ρ : Θ →* Aut H) (θ : Θ) (g : WithConv (H →ₐ[R] R)) :
    H.innerAut (pointsAction ρ R θ g) * ρ θ = ρ θ * H.innerAut g := by
  rw [pointsAction_apply, Aut.inv_asIso, Iso.symm_hom, ← mul_innerAut_mul_inv, inv_mul_cancel_right]

/-- The inner automorphisms given by rational points form a normal subgroup of the automorphism
group. -/
instance normal_range_innerAut : H.innerAut.range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ σ
    exact ⟨_, (mul_innerAut_mul_inv σ g).symm⟩

end TauCeti.CommHopfAlgCat
