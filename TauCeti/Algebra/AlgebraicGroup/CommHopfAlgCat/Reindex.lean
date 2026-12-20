/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct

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
* `CommHopfAlgCat.iteratedTensorProductReindex_id`,
  `CommHopfAlgCat.iteratedTensorProductReindex_comp`: the functoriality in `f`.
* `CommHopfAlgCat.surjective_iteratedTensorProductReindex`: if `f` is surjective, the morphism is
  surjective. So the diagonal of an affine group is a closed subgroup.
* `CommHopfAlgCat.injective_iteratedTensorProductReindex`: if `f` is injective, the morphism is
  injective.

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

/-- Reindexing along `f : ι → κ` and then along `g : κ → μ` is reindexing along `g ∘ f`. -/
@[reassoc]
theorem iteratedTensorProductReindex_comp (H : μ → CommHopfAlgCat.{max u w} R) (f : ι → κ)
    (g : κ → μ) :
    iteratedTensorProductReindex R (fun k ↦ H (g k)) f ≫ iteratedTensorProductReindex R H g =
      iteratedTensorProductReindex R H (g ∘ f) :=
  iteratedTensorProduct_hom_ext R _ fun i ↦
    (includeFactor_iteratedTensorProductReindex_assoc R (fun k ↦ H (g k)) f i _).trans
      ((includeFactor_iteratedTensorProductReindex R H g (f i)).trans
        (includeFactor_iteratedTensorProductReindex R H (g ∘ f) i).symm)

/-- Reindexing, followed by the morphism that a family `φ` gives, is the morphism that the
reindexed family gives. -/
@[reassoc (attr := simp)]
theorem iteratedTensorProductReindex_desc (H : κ → CommHopfAlgCat.{max u w} R) (f : ι → κ)
    {L : CommHopfAlgCat.{max u w} R} (φ : ∀ k, H k ⟶ L) :
    iteratedTensorProductReindex R H f ≫ iteratedTensorProductDesc R H φ =
      iteratedTensorProductDesc R _ fun i ↦ φ (f i) :=
  iteratedTensorProduct_hom_ext R _ fun i ↦ by simp

/-- **Reindexing on points.** The homomorphism `∏ k, G k ⟶ ∏ i, G (f i)` sends a tuple `(g k)` of
points to the tuple `(g (f i))`. -/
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

/-- If `f : ι → κ` is injective, then the morphism of coordinate Hopf algebras has a left inverse,
which is trivial on the factors outside the range of `f`. So it is injective. -/
theorem injective_iteratedTensorProductReindex (H : κ → CommHopfAlgCat.{max u w} R) {f : ι → κ}
    (hf : Function.Injective f) :
    Function.Injective (iteratedTensorProductReindex R H f).hom := by
  have hg (k : κ) : ∃ g : H k ⟶ iteratedTensorProduct R (fun i ↦ H (f i)),
      ∀ (i : ι) (h : f i = k),
        eqToHom (congrArg H h) ≫ g = includeFactor R (fun i ↦ H (f i)) i := by
    by_cases hk : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := hk
      refine ⟨includeFactor R (fun i ↦ H (f i)) i, fun j h ↦ ?_⟩
      obtain rfl := hf h
      exact Category.id_comp _
    · exact ⟨ofHom ((Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R _)),
        fun i h ↦ absurd ⟨i, h⟩ hk⟩
  choose g hg using hg
  have h : iteratedTensorProductReindex R H f ≫ iteratedTensorProductDesc R H g = 𝟙 _ :=
    iteratedTensorProduct_hom_ext R _ fun i ↦ by
      rw [iteratedTensorProductReindex_desc, includeFactor_iteratedTensorProductDesc,
        Category.comp_id]
      exact (Category.id_comp _).symm.trans (hg (f i) i rfl)
  exact Function.LeftInverse.injective fun x ↦ congr($(h).hom x)

end CommHopfAlgCat
