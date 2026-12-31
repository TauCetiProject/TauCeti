/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corepresentable
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# The gauge coaction on the coordinate ring of crossed cocycles

Let a monoid `Q` act on a group functor `N` on commutative `k`-algebras, and let `η : Δ →* Q` be a
homomorphism. Suppose that the functor of crossed cocycles of `Δ` with values in `N` is represented
by an affine scheme `Spec A`. The group functor `N` acts on this scheme by gauge transformations. An
affine group `Spec H` with a homomorphism `ν` to `N` then acts through `ν`. This file constructs the
coaction `A → A ⊗[k] H` of this action. The main case is `N` the functor of points of `Spec H`, and
`ν` the identity.

The gauge action is a left action. The right action which gives the coaction is
`c · g = (ν g)⁻¹ • c`.

## Main definitions

* `TauCeti.crossedCocycleFunctor.gaugeAction`: the gauge action on the coordinate ring of the
  crossed cocycles. Its comodule algebra is `(gaugeAction …).toComoduleAlgebra`.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_hom_homEquiv_id_apply`: the point of a
  crossed cocycle on the coordinates of the universal crossed cocycle.
* `TauCeti.crossedCocycleFunctor.homEquiv_gaugeAction_act` and
  `TauCeti.crossedCocycleFunctor.gaugeAction_act_homEquiv_symm`: the action on points is
  `c · g = (ν g)⁻¹ • c`, for a crossed cocycle that is given by a point of `Spec A`, and for a point
  that is given by a crossed cocycle.
* `CategoryTheory.Functor.CorepresentableBy.pointAct_homEquiv_symm_eq_iff_inv_smul_eq`: a point `g`
  moves the point of `c` to the point of `d` if and only if `(ν g)⁻¹ • c = d`.
* `CategoryTheory.Functor.CorepresentableBy.exists_pointAct_homEquiv_symm_eq_iff`: the point of `d`
  is a translate of the point of `c` if and only if `ν g • c = d` for some `g`.
* `TauCeti.crossedCocycleFunctor.gaugeAction_coactAlgHom_of_homEquiv_symm_eq_id`: the coaction
  classifies the gauge transform of the universal crossed cocycle by the inverse of the universal
  point.
* `TauCeti.crossedCocycleFunctor.map_coactAlgHom_of_homEquiv_symm_eq_id`: the value of the
  coaction on a value of the universal crossed cocycle.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Section 3.
-/

public section

open CategoryTheory WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u v w a b

namespace TauCeti.crossedCocycleFunctor

section Coordinates

variable {k : Type u} [CommRing k] {H : Type a} [Semiring H] [_root_.HopfAlgebra k H]
  {Δ : Type w} [Monoid Δ]
  {ψ : ∀ R, Δ →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R)}
  {hψ : ∀ ⦃R T : CommAlgCat.{b} k⦄ (g : R ⟶ T) (δ : Δ)
    (n : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map g (ψ R δ n) =
      ψ T δ ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map g n)}
  {D : CommAlgCat.{b} k}
  (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) ψ
    hψ).CorepresentableBy D)

/-- The point of a crossed cocycle `c` with values in `R` sends the coordinate `x` of the universal
crossed cocycle at `δ` to the coordinate `x` of `c δ`. -/
@[simp]
theorem _root_.CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_hom_homEquiv_id_apply
    {R : CommAlgCat.{b} k} (c : CrossedCocycle (ψ R)) (δ : Δ) (x : H) :
    ((e.homEquiv (Y := R)).symm c).hom (WithConv.ofConv (A := H →ₐ[k] D)
        (DFunLike.coe (F := CrossedCocycle (ψ D)) (e.homEquiv (𝟙 D)) δ) x) =
      WithConv.ofConv (A := H →ₐ[k] R) (c δ) x := by
  obtain ⟨p, rfl⟩ := (e.homEquiv (Y := R)).surjective c
  rw [Equiv.symm_apply_apply]
  refine (HopfAlgebra.pointsFunctor_map_apply_apply p _ x).symm.trans ?_
  refine congrArg (fun y : WithConv (H →ₐ[k] R) ↦ y.ofConv x) ?_
  have h := homEquiv_comp_apply _ ψ hψ e (𝟙 D) p δ
  rw [Category.id_comp] at h
  exact h.symm

end Coordinates

open ComoduleAlgebra

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  {Δ : Type w} [Monoid Δ] (η : Δ →* Q) {A : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)

/-- The image in `N` of the inverse of a point of `Spec H` is natural in the algebra. -/
private theorem map_inv_app {S T : CommAlgCat.{a} k} (f : S ⟶ T) (g : WithConv (H →ₐ[k] S)) :
    (N.map f).hom ((ν.app S).hom g)⁻¹ = ((ν.app T).hom (AlgHom.mapValue f.hom g))⁻¹ := by
  have h : (N.map f).hom ((ν.app S).hom g) = (ν.app T).hom (AlgHom.mapValue f.hom g) :=
    (NatTrans.naturality_apply ν f g).symm.trans
      (congrArg (ν.app T).hom (HopfAlgebra.pointsFunctor_map_eq_mapValue f g))
  exact (map_inv (N.map f).hom _).trans (congrArg (fun n : N.obj T ↦ n⁻¹) h)

/-- The gauge transform by the inverse of a point is natural in the algebra. -/
private theorem map_inv_smul {S T : CommAlgCat.{a} k} (f : S ⟶ T)
    (c : CrossedCocycle ((φ S).comp η)) (g : WithConv (H →ₐ[k] S)) :
    (crossedCocycleFunctor N (fun R ↦ (φ R).comp η) fun _ _ f δ n ↦ hφ f (η δ) n).map f
        (((ν.app S).hom g)⁻¹ • c) =
      letI d : CrossedCocycle ((φ T).comp η) :=
        (crossedCocycleFunctor N (fun R ↦ (φ R).comp η) fun _ _ f δ n ↦ hφ f (η δ) n).map f c
      ((ν.app T).hom (AlgHom.mapValue f.hom g))⁻¹ • d := by
  rw [crossedCocycleFunctor_map_eq_map, crossedCocycleFunctor_map_eq_map, CrossedCocycle.map_smul,
    map_inv_app]

/-- **The gauge action on the scheme of crossed cocycles.** Let `ν` be a homomorphism from the
points of `Spec H` to the group functor `N`, and let `Spec A` represent the crossed cocycles with
values in `N`. A point `g` moves the crossed cocycle `c` to `(ν g)⁻¹ • c`. -/
noncomputable def gaugeAction : NaturalAction k H A :=
  .ofCorepresentableBy e
    (fun S (c : CrossedCocycle ((φ S).comp η)) g ↦ ((ν.app S).hom g)⁻¹ • c)
    -- `m` is `ν` on the convolution group of points, which is the value of `pointsFunctor`.
    (fun S (c : CrossedCocycle ((φ S).comp η)) ↦ by
      let m : WithConv (H →ₐ[k] S) →* N.obj S := (ν.app S).hom
      have h1 : (m 1)⁻¹ • c = c := by simp
      exact h1)
    (fun S (c : CrossedCocycle ((φ S).comp η)) g h ↦ by
      let m : WithConv (H →ₐ[k] S) →* N.obj S := (ν.app S).hom
      have hm : (m (g * h))⁻¹ • c = (m h)⁻¹ • (m g)⁻¹ • c := by
        simp only [map_mul, mul_inv_rev, mul_smul]
      exact hm)
    fun {_ _} f c g ↦ map_inv_smul N φ hφ ν η f c g

/-- The crossed cocycle of the point `p · g` is the gauge transform of the crossed cocycle of `p` by
the inverse of `ν g`. -/
@[simp]
theorem homEquiv_gaugeAction_act {S : CommAlgCat.{a} k} (p : A ⟶ S) (g : WithConv (H →ₐ[k] S)) :
    e.homEquiv (CommAlgCat.ofHom ((gaugeAction N φ hφ ν η e).act p.hom g)) =
      -- The value of the functor is seen as its type of crossed cocycles, on which `N` acts.
      letI c : CrossedCocycle ((φ S).comp η) := e.homEquiv p
      ((ν.app S).hom g)⁻¹ • c :=
  NaturalAction.homEquiv_ofCorepresentableBy_act e _ _ _
    (fun {_ _} f c g ↦ map_inv_smul N φ hφ ν η f c g) p g

/-- A point `g` of `Spec H` moves the point of `Spec A` of a crossed cocycle `c` to the point of
`(ν g)⁻¹ • c`. -/
@[simp]
theorem gaugeAction_act_homEquiv_symm {S : CommAlgCat.{a} k} (c : CrossedCocycle ((φ S).comp η))
    (g : WithConv (H →ₐ[k] S)) :
    (gaugeAction N φ hφ ν η e).act ((e.homEquiv (Y := S)).symm c).hom g =
      ((e.homEquiv (Y := S)).symm (((ν.app S).hom g)⁻¹ • c)).hom :=
  congrArg CommAlgCat.Hom.hom <| (Equiv.eq_symm_apply (e.homEquiv (Y := S))).2 <|
    (homEquiv_gaugeAction_act N φ hφ ν η e _ g).trans <|
      congrArg (fun d : CrossedCocycle ((φ S).comp η) ↦ ((ν.app S).hom g)⁻¹ • d)
        ((e.homEquiv (Y := S)).apply_symm_apply c)

variable {N φ hφ ν η} in
/-- **Translates of points and gauge transforms.** For the comodule algebra of the gauge action, the
translate by `g` of the point of `c` is the point of `d` if and only if the gauge transform of `c`
by `(ν g)⁻¹` is `d`. -/
theorem _root_.CategoryTheory.Functor.CorepresentableBy.pointAct_homEquiv_symm_eq_iff_inv_smul_eq
    {S : CommAlgCat.{a} k} {c d : CrossedCocycle ((φ S).comp η)} {g : WithConv (H →ₐ[k] S)} :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    ((e.homEquiv (Y := S)).symm c).hom.pointAct g = ((e.homEquiv (Y := S)).symm d).hom ↔
      ((ν.app S).hom g)⁻¹ • c = d := by
  rw [NaturalAction.pointAct_toComoduleAlgebra, gaugeAction_act_homEquiv_symm]
  exact CommAlgCat.hom_ext_iff.symm.trans (e.homEquiv (Y := S)).symm.injective.eq_iff

variable {N φ hφ ν η} in
/-- The point of `d` is a translate of the point of `c` if and only if `d` is the gauge transform of
`c` by the image `ν g` of a point `g` of `Spec H`. -/
theorem _root_.CategoryTheory.Functor.CorepresentableBy.exists_pointAct_homEquiv_symm_eq_iff
    {S : CommAlgCat.{a} k} {c d : CrossedCocycle ((φ S).comp η)} :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    (∃ g : WithConv (H →ₐ[k] S),
      ((e.homEquiv (Y := S)).symm c).hom.pointAct g = ((e.homEquiv (Y := S)).symm d).hom) ↔
        ∃ g : WithConv (H →ₐ[k] S), (ν.app S).hom g • c = d := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  refine (Equiv.inv _).exists_congr fun g ↦ e.pointAct_homEquiv_symm_eq_iff_inv_smul_eq.trans ?_
  rw [Equiv.inv_apply]
  exact iff_of_eq (congrArg (fun n : N.obj S ↦ n • c = d) (map_inv (ν.app S).hom g).symm)

/-- Let `c` be the universal crossed cocycle, whose point is the identity of `A`. The coaction is
the point of `Spec A` with values in `A ⊗[k] H` of the crossed cocycle `(ν g)⁻¹ • c`, where `g` is
the universal point of `Spec H`. -/
theorem gaugeAction_coactAlgHom_of_homEquiv_symm_eq_id {c : CrossedCocycle ((φ A).comp η)}
    (hc : (e.homEquiv (Y := A)).symm c = 𝟙 A) :
    (gaugeAction N φ hφ ν η e).coactAlgHom =
      ((e.homEquiv (Y := .of k (A ⊗[k] H))).symm
        (((ν.app (.of k (A ⊗[k] H))).hom (toConv includeRight))⁻¹ •
          c.map (N.map (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H))).hom
            fun δ n ↦ hφ _ (η δ) n)).hom := by
  have h := e.homEquiv_symm_comp c (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H))
  rw [hc, Category.id_comp, crossedCocycleFunctor_map_eq_map] at h
  rw [NaturalAction.coactAlgHom_def]
  exact (congrArg (fun p : A ⟶ .of k (A ⊗[k] H) ↦
    (gaugeAction N φ hφ ν η e).act p.hom (toConv includeRight)) h).trans
      (gaugeAction_act_homEquiv_symm N φ hφ ν η e _ _)

/-- Let `c` be the universal crossed cocycle and `g` the universal point of `Spec H`. The coaction
moves the value `c δ` to `(ν g)⁻¹ * c δ * φ (η δ) (ν g)`. -/
theorem map_coactAlgHom_of_homEquiv_symm_eq_id {c : CrossedCocycle ((φ A).comp η)}
    (hc : (e.homEquiv (Y := A)).symm c = 𝟙 A) (δ : Δ) :
    (N.map (CommAlgCat.ofHom (gaugeAction N φ hφ ν η e).coactAlgHom)).hom (c δ) =
      ((ν.app (.of k (A ⊗[k] H))).hom (toConv includeRight))⁻¹ *
        (N.map (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H))).hom (c δ) *
        φ (.of k (A ⊗[k] H)) (η δ) ((ν.app (.of k (A ⊗[k] H))).hom (toConv includeRight)) := by
  let B : CommAlgCat.{a} k := .of k (A ⊗[k] H)
  let h : N.obj B := (ν.app B).hom (toConv includeRight)
  let α : A ⟶ B := CommAlgCat.ofHom (gaugeAction N φ hφ ν η e).coactAlgHom
  let i : A ⟶ B := CommAlgCat.ofHom includeLeft
  let d : CrossedCocycle ((φ B).comp η) :=
    h⁻¹ • c.map (α' := (φ B).comp η) (N.map i).hom fun δ n ↦ hφ i (η δ) n
  have hd : c.map (α' := (φ B).comp η) (N.map α).hom (fun δ n ↦ hφ α (η δ) n) = d := by
    apply (e.homEquiv (Y := B)).symm.injective
    refine (congrArg e.homEquiv.symm (crossedCocycleFunctor_map_eq_map N (fun R ↦ (φ R).comp η)
      (fun _ _ f δ n ↦ hφ f (η δ) n) α c).symm).trans ?_
    refine (e.homEquiv_symm_comp _ _).symm.trans ?_
    rw [hc, Category.id_comp]
    exact CommAlgCat.hom_ext (gaugeAction_coactAlgHom_of_homEquiv_symm_eq_id N φ hφ ν η e hc)
  have h1 := congrArg (fun x : CrossedCocycle ((φ B).comp η) ↦ x δ) hd
  simp only [d, CrossedCocycle.smul_apply, CrossedCocycle.map_apply, MonoidHom.comp_apply,
    map_inv, inv_inv] at h1
  exact h1

end TauCeti.crossedCocycleFunctor
