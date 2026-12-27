/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
import TauCeti.Logic.Function.Extend

/-!
# Reindexing finite products of affine groups

Let `G k`, for `k : κ`, be a finite family of affine groups with coordinate Hopf algebras `H k`. A
map of finite sets `f : ι → κ` gives a homomorphism `∏ k, G k ⟶ ∏ i, G (f i)` that sends a tuple
`(g k)` to the tuple `(g (f i))`. This file constructs this homomorphism on the coordinate Hopf
algebras. For a constant family, it is the homomorphism `G ^ κ ⟶ G ^ ι`. It is the diagonal
if `κ` has one element.

Restriction along these homomorphisms relates the representations of the powers of the dual group
for different sets of legs. Fargues and Scholze use it for the fusion of excursion operators.

## Main definitions

* `CommHopfAlgCat.iteratedTensorProductReindex`: the morphism of coordinate Hopf algebras.

## Main results

* `CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_reindex`: on points it sends `(g k)` to
  `(g (f i))`.
* `CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_symm_reindex_apply`: the value of a reindexed
  function at the tuple `(g k)` is the value of the function at `(g (f i))`.
* `CommHopfAlgCat.iteratedTensorProductReindex_id`,
  `CommHopfAlgCat.iteratedTensorProductReindex_comp`: the functoriality in `f`.
* `CommHopfAlgCat.surjective_iteratedTensorProductReindex`: if `f` is surjective, the morphism is
  surjective. So the diagonal of an affine group is a closed subgroup.
* `CommHopfAlgCat.injective_iteratedTensorProductReindex`: if `f` is injective, the morphism is
  injective.
* `MonoidHom.mapDomain_reindex_pointPower`: the points of tuples that
  `MonoidHom.pointPower` gives are compatible with reindexing.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u w v

variable (R : Type u) [CommRing R] {ι κ μ : Type*} [Finite ι] [Finite κ] [Finite μ]

/-- For a map `f : ι → κ` of finite sets, the morphism of coordinate Hopf algebras of the
homomorphism `∏ k, G k ⟶ ∏ i, G (f i)` that sends `(g k)` to `(g (f i))`. It sends the factor `i` to
the factor `f i`. -/
noncomputable def iteratedTensorProductReindex (H : κ → CommHopfAlgCat.{max u w} R) (f : ι → κ) :
    iteratedTensorProduct R (fun i ↦ H (f i)) ⟶ iteratedTensorProduct R H :=
  iteratedTensorProductDesc R _ fun i ↦ includeFactor R H (f i)

/-- The restriction of the reindexing morphism to the factor `i` is the inclusion of the factor
`f i`. -/
@[reassoc (attr := simp)]
theorem includeFactor_iteratedTensorProductReindex (H : κ → CommHopfAlgCat.{max u w} R)
    (f : ι → κ) (i : ι) :
    includeFactor R (fun i ↦ H (f i)) i ≫ iteratedTensorProductReindex R H f =
      includeFactor R H (f i) :=
  includeFactor_iteratedTensorProductDesc R _ _ i

/-- Reindexing along the identity is the identity. -/
@[simp]
theorem iteratedTensorProductReindex_id (H : κ → CommHopfAlgCat.{max u w} R) :
    iteratedTensorProductReindex R H id = 𝟙 (iteratedTensorProduct R H) :=
  iteratedTensorProduct_hom_ext R H fun i ↦
    (includeFactor_iteratedTensorProductReindex R H id i).trans (Category.comp_id _).symm

/-- Reindexing, followed by the morphism that a family `φ` gives, is the morphism that the
reindexed family gives. -/
@[reassoc (attr := simp)]
theorem iteratedTensorProductReindex_desc (H : κ → CommHopfAlgCat.{max u w} R) (f : ι → κ)
    {L : CommHopfAlgCat.{max u w} R} (φ : ∀ k, H k ⟶ L) :
    iteratedTensorProductReindex R H f ≫ iteratedTensorProductDesc R H φ =
      iteratedTensorProductDesc R _ fun i ↦ φ (f i) :=
  iteratedTensorProduct_hom_ext R _ fun i ↦ by simp

/-- Reindexing along `f : ι → κ` and then along `g : κ → μ` is reindexing along `g ∘ f`. -/
@[reassoc]
theorem iteratedTensorProductReindex_comp (H : μ → CommHopfAlgCat.{max u w} R) (f : ι → κ)
    (g : κ → μ) :
    iteratedTensorProductReindex R (fun k ↦ H (g k)) f ≫ iteratedTensorProductReindex R H g =
      iteratedTensorProductReindex R H (g ∘ f) :=
  iteratedTensorProductReindex_desc R (fun k ↦ H (g k)) f fun k ↦ includeFactor R H (g k)

/-- **Reindexing on points.** The homomorphism `∏ k, G k ⟶ ∏ i, G (f i)` sends a tuple `(g k)` of
points to the tuple `(g (f i))`. The rule fires before the evaluation of the tuple at `i`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_reindex (A : CommAlgCat.{v} R)
    (H : κ → CommHopfAlgCat.{max u w} R) (f : ι → κ)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    iteratedTensorProductPointsMulEquiv R A (fun i ↦ H (f i))
        (((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map
          (iteratedTensorProductReindex R H f).op).app A p) i =
      iteratedTensorProductPointsMulEquiv R A H p (f i) := by
  refine (iteratedTensorProductPointsMulEquiv_apply R A (fun i ↦ H (f i)) _ i).trans ?_
  refine (TauCeti.CommHopfAlgCat.pointsFunctor_map_comp_app_apply _ _ A p).symm.trans ?_
  rw [includeFactor_iteratedTensorProductReindex]
  exact (iteratedTensorProductPointsMulEquiv_apply R A H p (f i)).symm

/-- **Reindexing at a tuple of points.** The value of the reindexed function at the tuple `g` is the
value of the function at the tuple `(g (f i))`. -/
@[simp]
theorem iteratedTensorProductPointsMulEquiv_symm_reindex_apply (A : CommAlgCat.{v} R)
    (H : κ → CommHopfAlgCat.{max u w} R) (f : ι → κ)
    (g : ∀ k, HopfAlgebra.points (R := R) (H := H k) A)
    (c : iteratedTensorProduct R fun i ↦ H (f i)) :
    ((iteratedTensorProductPointsMulEquiv R A H).symm g).ofConv
        ((iteratedTensorProductReindex R H f).hom c) =
      ((iteratedTensorProductPointsMulEquiv R A fun i ↦ H (f i)).symm fun i ↦ g (f i)).ofConv
        c := by
  let p := (iteratedTensorProductPointsMulEquiv R A H).symm g
  have h : ((TauCeti.CommHopfAlgCat.pointsFunctor (R := R)).map
      (iteratedTensorProductReindex R H f).op).app A p =
      (iteratedTensorProductPointsMulEquiv R A fun i ↦ H (f i)).symm fun i ↦ g (f i) :=
    (MulEquiv.eq_symm_apply _).mpr <| funext fun i ↦
      (iteratedTensorProductPointsMulEquiv_reindex R A H f p i).trans
        (congrFun (MulEquiv.apply_symm_apply _ g) (f i))
  exact (TauCeti.CommHopfAlgCat.pointsFunctor_map_app_apply_apply
    (iteratedTensorProductReindex R H f).op A p c).symm.trans (congrArg (fun q ↦ q.ofConv c) h)

/-- **Diagonals are closed.** If `f : ι → κ` is surjective, then the morphism of coordinate Hopf
algebras is surjective. So `∏ k, G k ⟶ ∏ i, G (f i)` is a closed immersion. -/
theorem surjective_iteratedTensorProductReindex (H : κ → CommHopfAlgCat.{max u w} R) {f : ι → κ}
    (hf : Function.Surjective f) :
    Function.Surjective (iteratedTensorProductReindex R H f).hom := by
  have hg (k : κ) : ∃ g : H k ⟶ iteratedTensorProduct R (fun i ↦ H (f i)),
      g ≫ iteratedTensorProductReindex R H f = includeFactor R H k := by
    obtain ⟨i, rfl⟩ := hf k
    exact ⟨includeFactor R (fun i ↦ H (f i)) i, includeFactor_iteratedTensorProductReindex R H f i⟩
  choose g hg using hg
  refine Hom.surjective_of_comp_eq_id (p := iteratedTensorProductDesc R H g) ?_
  exact iteratedTensorProduct_hom_ext R H fun k ↦ by simp [hg]

/-- If `f : ι → κ` is injective, then the morphism of coordinate Hopf algebras is injective. -/
theorem injective_iteratedTensorProductReindex (H : κ → CommHopfAlgCat.{max u w} R) {f : ι → κ}
    (hf : Function.Injective f) :
    Function.Injective (iteratedTensorProductReindex R H f).hom := by
  -- A left inverse is trivial on the factors outside the range of `f`.
  let g : ∀ k, H k ⟶ iteratedTensorProduct R (fun i ↦ H (f i)) :=
    hf.piExtend (G := fun k ↦ H k ⟶ iteratedTensorProduct R (fun i ↦ H (f i)))
      (fun i ↦ includeFactor R (fun i ↦ H (f i)) i)
      fun k ↦ ofHom ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R (H k)))
  have h : iteratedTensorProductReindex R H f ≫ iteratedTensorProductDesc R H g = 𝟙 _ :=
    iteratedTensorProduct_hom_ext R _ fun i ↦ by
      rw [iteratedTensorProductReindex_desc, includeFactor_iteratedTensorProductDesc,
        Category.comp_id]
      exact hf.piExtend_apply _ _ i
  exact Function.LeftInverse.injective fun x ↦ congr($(h).hom x)

end CommHopfAlgCat

namespace MonoidHom

open CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
  {H : CommHopfAlgCat.{max u w} R} {Γ : Type*} [Monoid Γ] (φ : Γ →* WithConv (H →ₐ[R] A))
  {I J : Type*} [Finite I] [Finite J]

/-- For a map `f : I → J` of finite types, the homomorphism `G^J ⟶ G^I` sends the point of a tuple
`γ : J → Γ` to the point of the tuple `γ ∘ f`. -/
@[simp↓]
theorem mapDomain_reindex_pointPower (f : I → J) (γ : J → Γ) :
    BialgHom.mapDomain (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom (φ.pointPower J γ) =
      φ.pointPower I (γ ∘ f) := by
  rw [pointPower_apply, pointPower_apply]
  refine WithConv.ofConv_injective (AlgHom.ext fun c ↦ ?_)
  exact (BialgHom.mapDomain_apply_apply _ _ c).trans
    (iteratedTensorProductPointsMulEquiv_symm_reindex_apply R (CommAlgCat.of R A)
      (fun _ : J ↦ H) f (fun j ↦ φ (γ j)) c)

end MonoidHom
