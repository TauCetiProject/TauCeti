/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing

/-!
# Crossed cocycles of a group with two generators and one relator

Let `G = Spec H` be an affine group over a commutative ring `k`, and let `Γ` be a group that acts on
`G` by automorphisms. Let `Γ` be presented by two generators and one relator `r`, by a surjection
`f` from the free group on `Bool` whose kernel is the normal closure of `r`. A crossed cocycle of
`Γ` is determined by its values at the generators, so the scheme of crossed cocycles is a closed
subscheme of `G × G`. It is the locus where one point of `G` over `G × G` is the identity: the value
at `r` of the crossed cocycle of the free group whose values at the generators are the two
projections. This file proves this for each algebra `A` that corepresents the crossed cocycles of
`Γ`.

The closed immersion is a presentation of `A` by the coordinate ring of `G × G`. If `G` is smooth,
it is a smooth presentation, so it computes the naive cotangent complex of `A`. The tame group of a
local field has two generators and one relator.

This is the case of `TauCeti.crossedCocycleFunctor.ker_comapHom`, for a set of relators, in which
the algebra for the free group is the tensor product `H ⊗[k] H`, whose differentials are known.

## Main definitions

* `TauCeti.CrossedCocycle.pairPointEquiv`: a point of `G × G` as the pair of its two components.
* `TauCeti.CrossedCocycle.relatorPoint`: the value of a word at the universal pair of points.
* `TauCeti.CrossedCocycle.presentationHom`: the point of `G × G` of a crossed cocycle.

## Main results

* `TauCeti.CrossedCocycle.ker_presentationHom` and
  `TauCeti.CrossedCocycle.presentationHom_surjective`: the scheme of crossed cocycles is the locus
  in `G × G` where the relator has the value one.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory TensorProduct WithConv TauCeti.CommHopfAlgCat

noncomputable section

universe u v

namespace TauCeti.CrossedCocycle

section Points

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Group Γ]
  {f : FreeGroup Bool →* Γ} {ρ : Γ →* Aut H} {B : Type*} [CommRing B] [Algebra k B]

/-- The components of a point of `G × G`: the first one at `false` and the second one at `true`.
This is `TauCeti.AffineGroup.Product.pointsMulEquiv` with the two factors indexed by `Bool`, as the
generators are. -/
def pairPointEquiv : (H ⊗[k] H →ₐ[k] B) ≃ (Bool → WithConv (H →ₐ[k] B)) :=
  (WithConv.equiv _).symm.trans <|
    (AffineGroup.Product.pointsMulEquiv (R := k) (H₁ := H) (H₂ := H)).toEquiv.trans
      (Equiv.boolArrowEquivProd _).symm

theorem pairPointEquiv_apply_false (φ : H ⊗[k] H →ₐ[k] B) :
    pairPointEquiv φ false = (AffineGroup.Product.pointsMulEquiv (toConv φ)).1 :=
  (rfl)

theorem pairPointEquiv_apply_true (φ : H ⊗[k] H →ₐ[k] B) :
    pairPointEquiv φ true = (AffineGroup.Product.pointsMulEquiv (toConv φ)).2 :=
  (rfl)

@[simp]
theorem ofConv_pairPointEquiv_false (φ : H ⊗[k] H →ₐ[k] B) :
    (pairPointEquiv φ false).ofConv = φ.comp Algebra.TensorProduct.includeLeft := by
  simp [pairPointEquiv_apply_false, BialgHom.mapDomain_apply]

@[simp]
theorem ofConv_pairPointEquiv_true (φ : H ⊗[k] H →ₐ[k] B) :
    (pairPointEquiv φ true).ofConv = φ.comp Algebra.TensorProduct.includeRight := by
  simp [pairPointEquiv_apply_true, BialgHom.mapDomain_apply]

/-- The components of a point are natural in the algebra of values. -/
theorem pairPointEquiv_comp {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C)
    (φ : H ⊗[k] H →ₐ[k] B) (b : Bool) :
    pairPointEquiv (g.comp φ) b = AlgHom.mapValue g (pairPointEquiv φ b) := by
  have h : toConv (g.comp φ) = AlgHom.mapValue g (toConv φ) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
  cases b
  · rw [pairPointEquiv_apply_false, pairPointEquiv_apply_false, h,
      AffineGroup.Product.pointsMulEquiv_mapValue_fst]
  · rw [pairPointEquiv_apply_true, pairPointEquiv_apply_true, h,
      AffineGroup.Product.pointsMulEquiv_mapValue_snd]

variable (f ρ) in
/-- The value of the word `r` at the universal pair of points: the value at `r` of the crossed
cocycle of the free group whose values at the generators are the two projections `G × G → G`. -/
def relatorPoint (r : FreeGroup Bool) : WithConv (H →ₐ[k] H ⊗[k] H) :=
  ofFreeGroup (α := (pointsAction ρ (H ⊗[k] H)).comp f) (pairPointEquiv (.id k _)) r

/-- At a point `φ` of `G × G`, the value of the word `r` at the universal pair of points is the
value at `r` of the crossed cocycle of the free group whose values at the generators are the
components of `φ`. -/
theorem mapValue_relatorPoint {φ : H ⊗[k] H →ₐ[k] B}
    {c : CrossedCocycle ((pointsAction ρ B).comp f)} (hc : ∀ b, c (.of b) = pairPointEquiv φ b)
    (r : FreeGroup Bool) : AlgHom.mapValue φ (relatorPoint f ρ r) = c r := by
  have h : (ofFreeGroup (α := (pointsAction ρ (H ⊗[k] H)).comp f) (pairPointEquiv (.id k _))).map
      (AlgHom.mapValue φ) (α' := (pointsAction ρ B).comp f)
        (fun w x ↦ by simp only [MonoidHom.comp_apply, mapValue_pointsAction]) = c :=
    ext_freeGroup fun b ↦ by
      rw [map_apply, ofFreeGroup_of, hc, ← pairPointEquiv_comp, AlgHom.comp_id]
  rw [← h, map_apply, relatorPoint]

variable (f) in
/-- The point of `G × G` whose components are the values of a crossed cocycle at the two
generators. -/
def presentationHom (c : CrossedCocycle (pointsAction ρ B)) : H ⊗[k] H →ₐ[k] B :=
  pairPointEquiv.symm fun b ↦ c (f (.of b))

@[simp]
theorem pairPointEquiv_presentationHom (c : CrossedCocycle (pointsAction ρ B)) (b : Bool) :
    pairPointEquiv (presentationHom f c) b = c (f (.of b)) := by
  rw [presentationHom, Equiv.apply_symm_apply]

theorem presentationHom_eq_iff {c : CrossedCocycle (pointsAction ρ B)} {φ : H ⊗[k] H →ₐ[k] B} :
    presentationHom f c = φ ↔ ∀ b, c (f (.of b)) = pairPointEquiv φ b := by
  rw [presentationHom, Equiv.symm_apply_eq, funext_iff]

/-- The point of `G × G` of a crossed cocycle is natural in the algebra of values. -/
theorem presentationHom_map {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C)
    (c : CrossedCocycle (pointsAction ρ B)) :
    presentationHom f (c.map _ (mapValue_pointsAction ρ g)) = g.comp (presentationHom f c) :=
  presentationHom_eq_iff.2 fun b ↦ by
    rw [pairPointEquiv_comp, pairPointEquiv_presentationHom, map_apply]

/-- The value of the word `r` at the pair of values of a crossed cocycle `c` of `Γ` is the value of
`c` at the image of `r`. -/
theorem mapValue_presentationHom_relatorPoint (c : CrossedCocycle (pointsAction ρ B))
    (r : FreeGroup Bool) : AlgHom.mapValue (presentationHom f c) (relatorPoint f ρ r) = c (f r) :=
  (mapValue_relatorPoint (c := c.comap f) (fun b ↦ by
    rw [comap_apply, pairPointEquiv_presentationHom]) r).trans (comap_apply ..)

end Points

section Universal

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*} [Group Γ]
  {f : FreeGroup Bool →* Γ} {ρ : Γ →* Aut H}

variable (f ρ) in
/-- The coordinate ring of `G × G` corepresents the crossed cocycles of the free group on two
generators: a point of `G × G` corresponds to the crossed cocycle whose values at the generators are
its components. -/
private def corepresentableByTensorProduct :
    (crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H))
      (fun X ↦ (pointsAction ρ X).comp f)
        fun _ _ g w x ↦ mapValue_pointsAction ρ g.hom (f w) x).CorepresentableBy
      (.of k (H ⊗[k] H)) where
  homEquiv {X} := ConcreteCategory.homEquiv.trans <|
    pairPointEquiv.trans (freeGroupEquiv (α := (pointsAction ρ X).comp f)).symm
  homEquiv_comp {X Y} g φ := by
    refine (freeGroupEquiv_symm_apply (α := (pointsAction ρ Y).comp f) _).trans <|
      ext_freeGroup fun b ↦ (ofFreeGroup_of _ b).trans ?_
    -- The functor of crossed cocycles maps by change of coefficients along `AlgHom.mapValue g.hom`.
    refine .trans ?_ (map_apply _ _ _ _).symm
    refine (pairPointEquiv_comp g.hom φ.hom b).trans (congrArg (AlgHom.mapValue g.hom) ?_)
    exact ((DFunLike.congr_fun (freeGroupEquiv_symm_apply (α := (pointsAction ρ X).comp f) _)
      _).trans (ofFreeGroup_of _ b)).symm

/-- A point of `G × G` classifies the crossed cocycle whose values at the generators are its
components. -/
private theorem corepresentableByTensorProduct_homEquiv {X : CommAlgCat.{u} k}
    (φ : .of k (H ⊗[k] H) ⟶ X) :
    (corepresentableByTensorProduct f ρ).homEquiv φ =
      (ofFreeGroup (pairPointEquiv φ.hom) : CrossedCocycle ((pointsAction ρ X).comp f)) :=
  freeGroupEquiv_symm_apply _

variable {A : CommAlgCat.{u} k} (e : (cocycleFunctor ρ).CorepresentableBy A)
  {c : CrossedCocycle (pointsAction ρ A)} (hc : e.homEquiv (𝟙 A) = c)

include hc in
/-- The point of `G × G` of the universal crossed cocycle is the map of coordinate rings that
restriction along `f` gives. -/
private theorem ofHom_presentationHom :
    CommAlgCat.ofHom (presentationHom f c) =
      crossedCocycleFunctor.comapHom (corepresentableByTensorProduct f ρ) e f fun _ ↦ rfl := by
  refine (corepresentableByTensorProduct f ρ).homEquiv.injective <|
    (corepresentableByTensorProduct_homEquiv _).trans <| ext_freeGroup fun b ↦ ?_
  refine .trans ?_ (crossedCocycleFunctor.homEquiv_comapHom_apply _ e f _ _).symm
  rw [hc, ofFreeGroup_of]
  exact pairPointEquiv_presentationHom c b

variable (hf : Function.Surjective f)

include e hc hf

/-- **The scheme of crossed cocycles is an identity locus.** Let `A` corepresent the crossed
cocycles of a group with two generators and one relator `r`. The kernel of the map from the
coordinate ring of `G × G` to `A` is the ideal of the locus where `r` has the value one. -/
theorem ker_presentationHom {r : FreeGroup Bool} (hr : f.ker = Subgroup.normalClosure {r}) :
    RingHom.ker (presentationHom f c : H ⊗[k] H →+* A) = (relatorPoint f ρ r).identityIdeal := by
  let E := corepresentableByTensorProduct f ρ
  refine (congrArg (fun g : .of k (H ⊗[k] H) ⟶ A ↦ RingHom.ker (g.hom : H ⊗[k] H →+* A))
    (ofHom_presentationHom e hc)).trans <| (crossedCocycleFunctor.ker_comapHom _ _ _
      (HopfAlgebra.pointsCorepresentableBy H) hf E hr e).trans ?_
  refine (crossedCocycleFunctor.relatorIdeal_pointsFunctor _ _ _ E
    (Algebra.adjoin_univ k H)).trans ?_
  rw [identityIdeal_def]
  have h : E.homEquiv (𝟙 _) = ofFreeGroup (pairPointEquiv (.id k _)) :=
    corepresentableByTensorProduct_homEquiv _
  simp only [h, relatorPoint, Set.mem_singleton_iff, exists_eq_left, Set.mem_univ, true_and]
  -- The two sides differ only in the coercion of `CommAlgCat.of k (H ⊗[k] H)` to `H ⊗[k] H`.
  rfl

/-- The scheme of crossed cocycles of a group with two generators is a closed subscheme of
`G × G`. -/
theorem presentationHom_surjective : Function.Surjective (presentationHom f c) := by
  have h := crossedCocycleFunctor.surjective_of_homEquiv_apply_eq _ _ _ _ _
    (corepresentableByTensorProduct f ρ) e
    (crossedCocycleFunctor.homEquiv_comapHom_apply _ e f fun _ ↦ rfl)
    (fun _ _ _ hg ↦ AlgHom.mapValue_injective hg) hf
  exact (congrArg (fun g : .of k (H ⊗[k] H) ⟶ A ↦ Function.Surjective g.hom)
    (ofHom_presentationHom e hc)).mpr h

end Universal

end TauCeti.CrossedCocycle
