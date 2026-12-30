/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer

/-!
# Affine groups that represent the `σ`-centralizer functor

Let `R` be a commutative ring, `L` a commutative `R`-algebra with an endomorphism `σ`, `G = Spec H`
an affine group over `R` and `b ∈ G(L)`. Suppose that an affine group `Spec J` over `R` represents
the functor

`J_b : A ↦ {g ∈ G(A ⊗[R] L) | g b = b σ(g)}`,

through an isomorphism `α` from its functor of points to `AlgHom.twistedCentralizerFunctor σ b`.

If `c = g b σ(g)⁻¹` for some `g ∈ G(L)`, and `Spec J'` represents `J_c`, then `Spec J` and `Spec J'`
are isomorphic as affine groups over `R`, by conjugation with `g` on points. The isomorphisms are
compatible with products and inverses of the elements `g`. So the affine group `J_b` depends only on
the `σ`-conjugacy class of `b`, up to these isomorphisms.

A point of `Spec J` is determined by its images in `G(B)` for the `L`-algebras `B`, under the
homomorphism `J_b(B) → G(B)` given by the multiplication `B ⊗[R] L → B`.

## Main definitions and results

* `CategoryTheory.Iso.isoOfTwistedConj`: the isomorphism between affine groups that represent
  `J_b` and `J_c`, for `c = g b σ(g)⁻¹`.
* `CategoryTheory.Iso.coe_hom_app_mapDomain_isoOfTwistedConj_hom`: on points it is conjugation
  by the image of `g`.
* `CategoryTheory.Iso.isoOfTwistedConj_one`, `CategoryTheory.Iso.isoOfTwistedConj_mul` and
  `CategoryTheory.Iso.isoOfTwistedConj_symm`: compatibility with the group structure of `G(L)`.
* `CategoryTheory.Iso.eq_of_mapValue_productMap_eq_twistedCentralizer`: a point of `Spec J`
  is determined by its images in `G(B)` for the `L`-algebras `B`.
* `CategoryTheory.Iso.bialgHom_ext_of_mapValue_productMap_twistedCentralizer`: a homomorphism
  to `Spec J` is determined by its composite with `J_b → G` over `L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.3.
-/

public section

open CategoryTheory WithConv TauCeti TauCeti.CommHopfAlgCat
open AlgHom (mapValue twistedCentralizerFunctor twistedCentralizerFunctorIso)
open Algebra.TensorProduct (includeLeft includeRight productMap)
open scoped TensorProduct

namespace CategoryTheory.Iso

universe u w

variable {R L H : Type u} [CommRing R] [CommSemiring L] [Algebra R L] [Semiring H]
  [HopfAlgebra R H] {σ : L →ₐ[R] L} {b c d : WithConv (H →ₐ[R] L)}
  {J J' J'' : _root_.CommHopfAlgCat.{u} R}
  (α : HopfAlgebra.pointsFunctor (R := R) (H := J) ≅
    twistedCentralizerFunctor.{u, u, u} σ b)
  (α' : HopfAlgebra.pointsFunctor (R := R) (H := J') ≅
    twistedCentralizerFunctor.{u, u, u} σ c)
  (α'' : HopfAlgebra.pointsFunctor (R := R) (H := J'') ≅
    twistedCentralizerFunctor.{u, u, u} σ d)

/-- The identification of the points of `Spec J` with `J_b(A)` is natural in `A`. -/
theorem coe_hom_app_mapValue_twistedCentralizer
    (α : HopfAlgebra.pointsFunctor (R := R) (H := J) ≅ twistedCentralizerFunctor.{u, u, w} σ b)
    {A B : CommAlgCat.{w} R} (φ : A →ₐ[R] B) (x : WithConv (J →ₐ[R] A)) :
    Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ B b)
        (α.hom.app B (mapValue φ x)) =
      mapValue (Algebra.TensorProduct.map φ (AlgHom.id R L))
        (Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ A b)
          (α.hom.app A x)) :=
  -- `GrpCat.comp_apply` does not rewrite the naturality square, because the values of the functors
  -- are groups of points only after unfolding the functors. The term is checked by unfolding them.
  (congrArg Subtype.val
    (ConcreteCategory.congr_hom (α.hom.naturality (CommAlgCat.ofHom φ)) x)).trans
    (AlgHom.coe_twistedCentralizerFunctor_map_apply σ b (CommAlgCat.ofHom φ) (α.hom.app A x))

/-! ### Change of representative -/

/-- **Change of representative for the affine group `J_b`.** Let the affine groups `Spec J` and
`Spec J'` represent the functors `J_b` and `J_c`, where `c = g b σ(g)⁻¹`. This is the isomorphism of
coordinate rings `J' ≅ J` of the isomorphism `Spec J ≅ Spec J'` which on points is conjugation by
the image of `g`. -/
noncomputable def isoOfTwistedConj (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) :
    J' ≅ J :=
  isoOfPointsFunctorIso (α ≪≫ twistedCentralizerFunctorIso σ g h ≪≫ α'.symm)

/-- `isoOfTwistedConj` is the isomorphism that corresponds to the change of representative
`AlgHom.twistedCentralizerFunctorIso` on the functors of points. -/
theorem isoOfTwistedConj_def (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c) :
    α.isoOfTwistedConj α' g h =
      isoOfPointsFunctorIso (α ≪≫ twistedCentralizerFunctorIso σ g h ≪≫ α'.symm) := (rfl)

/-- The change of representative carries a point of `Spec J` with image `x` in `J_b(A)` to the point
of `Spec J'` whose image in `J_c(A)` is the conjugate of `x` by the image of `g`. -/
theorem coe_hom_app_mapDomain_isoOfTwistedConj_hom (g : WithConv (H →ₐ[R] L))
    (h : g * b * (mapValue σ g)⁻¹ = c) (A : CommAlgCat.{u} R) (x : WithConv (J →ₐ[R] A)) :
    Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ A c)
        (α'.hom.app A (BialgHom.mapDomain (α.isoOfTwistedConj α' g h).hom.hom x)) =
      mapValue (includeRight : L →ₐ[R] A ⊗[R] L) g *
        Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ A b) (α.hom.app A x) *
        (mapValue (includeRight : L →ₐ[R] A ⊗[R] L) g)⁻¹ := by
  refine Eq.trans (congrArg Subtype.val ?_)
    (AlgHom.coe_twistedCentralizerFunctorIso_hom_app_apply σ g h A (α.hom.app A x))
  rw [isoOfTwistedConj_def, isoOfPointsFunctorIso_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc]
  -- `GrpCat.comp_apply` does not rewrite the component of the composite, because the values of the
  -- functors are groups of points only after unfolding the functors. `exact` unfolds them.
  exact α'.hom_app_mapDomain_homOfPointsMap_comp_inv
    (α.hom ≫ (twistedCentralizerFunctorIso σ g h).hom) A x

/-- The inverse of the change of representative is conjugation by the image of `g⁻¹` on points. -/
theorem coe_hom_app_mapDomain_isoOfTwistedConj_inv (g : WithConv (H →ₐ[R] L))
    (h : g * b * (mapValue σ g)⁻¹ = c) (A : CommAlgCat.{u} R) (x : WithConv (J' →ₐ[R] A)) :
    Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ A b)
        (α.hom.app A (BialgHom.mapDomain (α.isoOfTwistedConj α' g h).inv.hom x)) =
      (mapValue (includeRight : L →ₐ[R] A ⊗[R] L) g)⁻¹ *
        Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ A c) (α'.hom.app A x) *
        mapValue (includeRight : L →ₐ[R] A ⊗[R] L) g := by
  refine Eq.trans (congrArg Subtype.val ?_)
    (AlgHom.coe_twistedCentralizerFunctorIso_inv_app_apply σ g h A (α'.hom.app A x))
  rw [isoOfTwistedConj_def, isoOfPointsFunctorIso_inv, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv]
  -- As in the previous proof, `exact` unfolds the component of the composite.
  exact α.hom_app_mapDomain_homOfPointsMap_comp_inv
    (α'.hom ≫ (twistedCentralizerFunctorIso σ g h).inv) A x

/-- The change of representative by `1` is the identity. -/
@[simp]
theorem isoOfTwistedConj_one (h : 1 * b * (mapValue σ 1)⁻¹ = b) :
    α.isoOfTwistedConj α 1 h = Iso.refl J := by
  ext1
  simp [isoOfTwistedConj_def]

/-- The change of representative by `g' * g` is the one by `g` followed by the one by `g'`. The
order is reversed on coordinate rings. -/
theorem isoOfTwistedConj_mul (g g' : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g' * c * (mapValue σ g')⁻¹ = d) (h'' : g' * g * b * (mapValue σ (g' * g))⁻¹ = d) :
    α.isoOfTwistedConj α'' (g' * g) h'' =
      α'.isoOfTwistedConj α'' g' h' ≪≫ α.isoOfTwistedConj α' g h := by
  ext1
  rw [Iso.trans_hom, isoOfTwistedConj_def, isoOfTwistedConj_def, isoOfTwistedConj_def,
    isoOfPointsFunctorIso_hom, isoOfPointsFunctorIso_hom, isoOfPointsFunctorIso_hom,
    ← homOfPointsMap_comp, AlgHom.twistedCentralizerFunctorIso_mul σ g g' h h' h'']
  simp

/-- The change of representative by `g⁻¹` is the inverse of the one by `g`. -/
theorem isoOfTwistedConj_symm (g : WithConv (H →ₐ[R] L)) (h : g * b * (mapValue σ g)⁻¹ = c)
    (h' : g⁻¹ * c * (mapValue σ g⁻¹)⁻¹ = b) :
    (α.isoOfTwistedConj α' g h).symm = α'.isoOfTwistedConj α g⁻¹ h' := by
  ext1
  rw [Iso.symm_hom, isoOfTwistedConj_def, isoOfTwistedConj_def, isoOfPointsFunctorIso_inv,
    isoOfPointsFunctorIso_hom, ← AlgHom.twistedCentralizerFunctorIso_symm σ g h h']
  simp

/-! ### The homomorphism to the group over `L` -/

section Descent

variable {L : Type u} [CommRing L] [Algebra R L] {σ : L →ₐ[R] L} {b : WithConv (H →ₐ[R] L)}

/-- **Two points of an affine group that represents `J_b` are equal if their images in `G(B)` agree
for all `L`-algebras `B`.** Here `φ : A →ₐ[R] B` is any homomorphism, and `J_b(B) → G(B)` is given
by the multiplication `B ⊗[R] L → B`. -/
theorem eq_of_mapValue_productMap_eq_twistedCentralizer
    (α : HopfAlgebra.pointsFunctor (R := R) (H := J) ≅
      twistedCentralizerFunctor.{u, u, max u w} σ b)
    {A : CommAlgCat.{max u w} R} {x y : WithConv (J →ₐ[R] A)}
    (hxy : ∀ (B : CommAlgCat.{max u w} R) [Algebra L B] [IsScalarTower R L B] (φ : A →ₐ[R] B),
      mapValue (productMap (AlgHom.id R B) (IsScalarTower.toAlgHom R L B))
          (Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ B b)
            (α.hom.app B (mapValue φ x))) =
        mapValue (productMap (AlgHom.id R B) (IsScalarTower.toAlgHom R L B))
          (Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ B b)
            (α.hom.app B (mapValue φ y)))) : x = y := by
  -- Take for `B` the `L`-algebra `A ⊗[R] L`. The composite `A ⊗[R] L → B ⊗[R] L → B` is the
  -- identity, so the image of `x` in `G(B)` is the element of `J_b(A)` that corresponds to `x`.
  let B : CommAlgCat.{max u w} R := CommAlgCat.of R (A ⊗[R] L)
  let _ : Algebra L B := Algebra.TensorProduct.rightAlgebra
  have hB : (productMap (AlgHom.id R B) (IsScalarTower.toAlgHom R L B)).comp
      (Algebra.TensorProduct.map (includeLeft : A →ₐ[R] A ⊗[R] L) (AlgHom.id R L)) =
        AlgHom.id R (A ⊗[R] L) := by
    ext a
    · simp
    · simp [B, Algebra.TensorProduct.right_algebraMap_apply]
  have key (z : WithConv (J →ₐ[R] A)) :
      mapValue (productMap (AlgHom.id R B) (IsScalarTower.toAlgHom R L B))
          (Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ B b)
            (α.hom.app B (mapValue (includeLeft : A →ₐ[R] A ⊗[R] L) z))) =
        Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ A b)
          (α.hom.app A z) := by
    rw [α.coe_hom_app_mapValue_twistedCentralizer (B := B) includeLeft z,
      AlgHom.mapValue_mapValue, hB, AlgHom.mapValue_id, MonoidHom.id_apply]
  refine (ConcreteCategory.bijective_of_isIso (α.hom.app A)).1 (Subtype.ext ?_)
  exact (key x).symm.trans ((hxy B includeLeft).trans (key y))

/-- **A homomorphism to an affine group that represents `J_b` is determined by its composite with
`J_b → G` over `L`.** Let `Spec K` be an affine monoid. The homomorphisms `Spec K → Spec J` given by
`f` and `g` are equal if they have the same effect on points with values in `L`-algebras `B`, after
composition with the homomorphism `J_b(B) → G(B)` given by the multiplication `B ⊗[R] L → B`. -/
theorem bialgHom_ext_of_mapValue_productMap_twistedCentralizer
    (α : HopfAlgebra.pointsFunctor (R := R) (H := J) ≅
      twistedCentralizerFunctor.{u, u, max u w} σ b)
    {K : Type (max u w)} [CommRing K] [Bialgebra R K] {f g : J →ₐc[R] K}
    (hfg : ∀ (B : CommAlgCat.{max u w} R) [Algebra L B] [IsScalarTower R L B]
      (z : WithConv (K →ₐ[R] B)),
      mapValue (productMap (AlgHom.id R B) (IsScalarTower.toAlgHom R L B))
          (Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ B b)
            (α.hom.app B (BialgHom.mapDomain f z))) =
        mapValue (productMap (AlgHom.id R B) (IsScalarTower.toAlgHom R L B))
          (Subtype.val (p := fun y ↦ y ∈ AlgHom.twistedCentralizerBaseChange σ B b)
            (α.hom.app B (BialgHom.mapDomain g z)))) : f = g := by
  refine α.bialgHom_ext_of_pointsIso fun A x ↦ congrArg (α.hom.app A) ?_
  refine α.eq_of_mapValue_productMap_eq_twistedCentralizer fun B _ _ φ ↦ ?_
  rw [← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_mapValue_apply]
  exact hfg B (mapValue φ x)

end Descent

end CategoryTheory.Iso
