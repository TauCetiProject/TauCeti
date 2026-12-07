/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SingleObj
public import TauCeti.RepresentationTheory.Rep.FunctorCategory

/-!
# Chains on the nerve of a group are inhomogeneous chains

Let `G` be a group and `A` a `k`-linear representation of `G`, viewed as the functor
`A.toFunctor : SingleObj G ⥤ ModuleCat k`. The chain complex `categoryChainComplex A.toFunctor` of
the category `SingleObj G` with coefficients in `A` has a copy of `A` for each `n`-simplex of the
nerve of `SingleObj G`, that is for each string `(g₁, …, gₙ)` of elements of `G`
(`CategoryTheory.SingleObj.composableArrowsEquiv`). Mathlib's complex of inhomogeneous chains
`groupHomology.inhomogeneousChains A`, which computes group homology, has a copy of `A` for each
`n`-tuple of elements of `G`. The two complexes are isomorphic: the isomorphism is the identity of
`A` from the summand at `(g₁, …, gₙ)` to the summand at `(g₁⁻¹, …, gₙ⁻¹)`.

The entries are inverted, but their order is kept. In degree one the category boundary is
`(g, a) ↦ g • a - a`, since the first face of a simplex carries the coefficients along its first
arrow, while the boundary of inhomogeneous chains is `(g, a) ↦ g⁻¹ • a - a`. The inner faces
compose neighbouring entries in `SingleObj G`, where `g ≫ h = h * g`, while inhomogeneous chains
multiply them as `gᵢ * gᵢ₊₁`; inversion exchanges the two orders.

The isomorphism is natural in the representation, so the homology of the category `SingleObj G`
with coefficients in `A` is the group homology of `A`, naturally in `A`.

## Main definitions

* `TauCeti.categoryChainComplexIsoInhomogeneousChains A`: the isomorphism
  `categoryChainComplex A.toFunctor ≅ inhomogeneousChains A`.
* `TauCeti.categoryChainComplexFunctorIsoChainsFunctor k G`: the same isomorphism, natural in `A`.
* `TauCeti.categoryHomologyIsoGroupHomology A n`: the induced isomorphism
  `categoryHomology A.toFunctor n ≅ groupHomology A n`.
* `TauCeti.categoryHomologyFunctorIsoGroupHomologyFunctor k G n`: the same isomorphism, natural
  in `A`.

## Main results

* `TauCeti.ιCategoryChainComplex_categoryChainComplexIsoInhomogeneousChains_hom_f` and
  `TauCeti.lsingle_comp_categoryChainComplexIsoInhomogeneousChains_inv_f`: the isomorphism and its
  inverse on summands.
* `TauCeti.categoryChainComplexIsoInhomogeneousChains_hom_naturality`: its naturality in `A`.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Application 3.4.2
  and (3.5), p. IV.28.
-/

public section

noncomputable section

open CategoryTheory Limits groupHomology

universe u

namespace TauCeti

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- The component in degree `n` of the comparison map: the summand at a string `σ` of arrows goes
to the summand at the inverses of its arrows. -/
private def toInhomogeneousChains (n : ℕ) :
    (categoryChainComplex A.toFunctor).X n ⟶ (inhomogeneousChains A).X n :=
  descCategoryChainComplex _ fun σ ↦
    ModuleCat.ofHom (Finsupp.lsingle (SingleObj.composableArrowsEquiv G n σ)⁻¹)

@[reassoc]
private lemma ιCategoryChainComplex_toInhomogeneousChains (n : ℕ)
    (σ : ComposableArrows (SingleObj G) n) :
    ιCategoryChainComplex A.toFunctor σ ≫ toInhomogeneousChains A n =
      ModuleCat.ofHom (Finsupp.lsingle (SingleObj.composableArrowsEquiv G n σ)⁻¹) :=
  ιCategoryChainComplex_desc _ _ σ

/-- The inverse of `toInhomogeneousChains A n`. -/
private def ofInhomogeneousChains (n : ℕ) :
    (inhomogeneousChains A).X n ⟶ (categoryChainComplex A.toFunctor).X n :=
  (ModuleCat.finsuppCoconeIsColimit k A (Fin n → G)).desc <| Cofan.mk _ fun g ↦
    ιCategoryChainComplex A.toFunctor ((SingleObj.composableArrowsEquiv G n).symm g⁻¹)

@[reassoc]
private lemma lsingle_ofInhomogeneousChains (n : ℕ) (g : Fin n → G) :
    ModuleCat.ofHom (Finsupp.lsingle g) ≫ ofInhomogeneousChains A n =
      ιCategoryChainComplex A.toFunctor ((SingleObj.composableArrowsEquiv G n).symm g⁻¹) :=
  (ModuleCat.finsuppCoconeIsColimit k A (Fin n → G)).fac _ ⟨g⟩

/-- The comparison isomorphism in degree `n`. -/
private def xIso (n : ℕ) :
    (categoryChainComplex A.toFunctor).X n ≅ (inhomogeneousChains A).X n where
  hom := toInhomogeneousChains A n
  inv := ofInhomogeneousChains A n
  hom_inv_id := categoryChainComplex_hom_ext fun σ ↦ by
    -- `simp` cannot rewrite `σ` inside `ιCategoryChainComplex A.toFunctor σ`, whose type depends
    -- on `σ`, so write `σ` as the string of arrows of an inverted tuple first.
    obtain ⟨g, rfl⟩ : ∃ g, (SingleObj.composableArrowsEquiv G n).symm g⁻¹ = σ :=
      ⟨(SingleObj.composableArrowsEquiv G n σ)⁻¹, by simp⟩
    simp [lsingle_ofInhomogeneousChains, ιCategoryChainComplex_toInhomogeneousChains_assoc]
  inv_hom_id := inhomogeneousChains.ext fun g ↦ by
    simp [lsingle_ofInhomogeneousChains_assoc, ιCategoryChainComplex_toInhomogeneousChains]

/-- `ιCategoryChainComplex_toInhomogeneousChains` at a face of a simplex, which is a term of
`(nerve (SingleObj G)) _⦋n⦌` rather than of `ComposableArrows (SingleObj G) n`, as it appears in
`ιCategoryChainComplex_d`. -/
private lemma ιCategoryChainComplex_δ_toInhomogeneousChains (n : ℕ) (j : Fin (n + 2))
    (σ : ComposableArrows (SingleObj G) (n + 1)) :
    ιCategoryChainComplex A.toFunctor ((nerve (SingleObj G)).δ j σ) ≫ toInhomogeneousChains A n =
      ModuleCat.ofHom (Finsupp.lsingle
        (SingleObj.composableArrowsEquiv G n ((nerve (SingleObj G)).δ j σ))⁻¹) :=
  ιCategoryChainComplex_toInhomogeneousChains A n _

/-- The comparison maps commute with the differentials. -/
private lemma toInhomogeneousChains_comp_d (n : ℕ) :
    toInhomogeneousChains A (n + 1) ≫ (inhomogeneousChains A).d (n + 1) n =
      (categoryChainComplex A.toFunctor).d (n + 1) n ≫ toInhomogeneousChains A n := by
  refine categoryChainComplex_hom_ext fun σ ↦ ?_
  have hinv (j : Fin (n + 1)) :
      (Fin.contractNth j (fun a b ↦ b * a) (SingleObj.composableArrowsEquiv G (n + 1) σ))⁻¹ =
        Fin.contractNth j (· * ·) (SingleObj.composableArrowsEquiv G (n + 1) σ)⁻¹ :=
    Fin.comp_contractNth (f := fun x : G ↦ x⁻¹) _ _ (fun x y ↦ mul_inv_rev y x) j _
  -- `σ.map' 0 1` unfolds to the first arrow `σ.map (homOfLE _)` of `ιCategoryChainComplex_d`.
  have h0 : SingleObj.composableArrowsEquiv G (n + 1) σ 0 =
      σ.map (homOfLE (Fin.zero_le (Fin.succ 0))) := SingleObj.composableArrowsEquiv_apply σ 0
  -- `Fin.tail` is precomposition with `Fin.succ`, the form in which `inhomogeneousChains.d` drops
  -- the first entry.
  have htail : (Fin.tail (SingleObj.composableArrowsEquiv G (n + 1) σ))⁻¹ =
      fun i ↦ (SingleObj.composableArrowsEquiv G (n + 1) σ)⁻¹ i.succ := rfl
  rw [inhomogeneousChains.d_def]
  simp only [ιCategoryChainComplex_toInhomogeneousChains_assoc, ιCategoryChainComplex_d_assoc,
    Preadditive.add_comp, Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
    ιCategoryChainComplex_δ_toInhomogeneousChains, SingleObj.composableArrowsEquiv_δ_zero,
    SingleObj.composableArrowsEquiv_δ_succ, hinv]
  ext a : 2
  simp [inhomogeneousChains.d, ← Int.cast_smul_eq_zsmul k, h0, htail]

/-- The chain complex of the category `SingleObj G` with coefficients in a representation `A` is
isomorphic to the complex of inhomogeneous chains of `A`. The summand at a string of arrows
`(g₁, …, gₙ)` goes to the summand at `(g₁⁻¹, …, gₙ⁻¹)` by the identity of `A`. -/
def categoryChainComplexIsoInhomogeneousChains :
    categoryChainComplex A.toFunctor ≅ inhomogeneousChains A :=
  HomologicalComplex.Hom.isoOfComponents (xIso A) (by
    rintro _ n rfl
    exact toInhomogeneousChains_comp_d A n)

/-- The isomorphism `categoryChainComplexIsoInhomogeneousChains A` is the identity of `A` from the
summand at a string `σ` of arrows to the summand at the inverses of its arrows. -/
@[reassoc (attr := simp)]
lemma ιCategoryChainComplex_categoryChainComplexIsoInhomogeneousChains_hom_f {n : ℕ}
    (σ : ComposableArrows (SingleObj G) n) :
    ιCategoryChainComplex A.toFunctor σ ≫ (categoryChainComplexIsoInhomogeneousChains A).hom.f n =
      ModuleCat.ofHom (Finsupp.lsingle (SingleObj.composableArrowsEquiv G n σ)⁻¹) :=
  ιCategoryChainComplex_toInhomogeneousChains A n σ

/-- The inverse of `categoryChainComplexIsoInhomogeneousChains A` is the identity of `A` from the
summand at `g : Fin n → G` to the summand at the string of arrows `g⁻¹`. -/
@[reassoc (attr := simp)]
lemma lsingle_comp_categoryChainComplexIsoInhomogeneousChains_inv_f {n : ℕ} (g : Fin n → G) :
    ModuleCat.ofHom (Finsupp.lsingle g) ≫ (categoryChainComplexIsoInhomogeneousChains A).inv.f n =
      ιCategoryChainComplex A.toFunctor ((SingleObj.composableArrowsEquiv G n).symm g⁻¹) :=
  lsingle_ofInhomogeneousChains A n g

variable {A} in
/-- `categoryChainComplexIsoInhomogeneousChains` is natural in the representation. -/
@[reassoc]
lemma categoryChainComplexIsoInhomogeneousChains_hom_naturality {B : Rep.{u} k G} (φ : A ⟶ B) :
    categoryChainComplexMap ((Rep.toFunctorCategory k G).map φ) ≫
        (categoryChainComplexIsoInhomogeneousChains B).hom =
      (categoryChainComplexIsoInhomogeneousChains A).hom ≫ chainsMap (MonoidHom.id G) φ := by
  ext n : 1
  refine categoryChainComplex_hom_ext fun σ ↦ ?_
  simp only [HomologicalComplex.comp_f, ιCategoryChainComplex_map_f_assoc,
    ιCategoryChainComplex_categoryChainComplexIsoInhomogeneousChains_hom_f,
    ιCategoryChainComplex_categoryChainComplexIsoInhomogeneousChains_hom_f_assoc,
    lsingle_comp_chainsMap_f]
  ext a : 2
  simp

variable (k G) in
/-- `categoryChainComplexIsoInhomogeneousChains` as a natural isomorphism between the chain complex
functor of `SingleObj G`, on representations, and Mathlib's `groupHomology.chainsFunctor k G`. -/
@[expose, simps! hom_app inv_app]
def categoryChainComplexFunctorIsoChainsFunctor :
    Rep.toFunctorCategory k G ⋙ categoryChainComplexFunctor (SingleObj G) (ModuleCat.{u} k) ≅
      chainsFunctor k G :=
  NatIso.ofComponents categoryChainComplexIsoInhomogeneousChains
    categoryChainComplexIsoInhomogeneousChains_hom_naturality

/-- The homology of the category `SingleObj G` with coefficients in a representation `A` is the
group homology of `A`. -/
@[expose, simps! hom inv]
def categoryHomologyIsoGroupHomology (n : ℕ) :
    categoryHomology A.toFunctor n ≅ groupHomology A n :=
  HomologicalComplex.homologyMapIso (categoryChainComplexIsoInhomogeneousChains A) n

variable (k G) in
/-- `categoryHomologyIsoGroupHomology` as a natural isomorphism between the homology functor of
`SingleObj G`, on representations, and Mathlib's `groupHomology.functor k G n`. -/
@[expose, simps! hom_app inv_app]
def categoryHomologyFunctorIsoGroupHomologyFunctor (n : ℕ) :
    Rep.toFunctorCategory k G ⋙ categoryHomologyFunctor (SingleObj G) (ModuleCat.{u} k) n ≅
      groupHomology.functor k G n :=
  NatIso.ofComponents (fun A ↦ categoryHomologyIsoGroupHomology A n) fun φ ↦ by
    simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, groupHomology.functor_map,
      categoryHomologyIsoGroupHomology_hom, ← HomologicalComplex.homologyMap_comp]
    rw [categoryChainComplexIsoInhomogeneousChains_hom_naturality]

end TauCeti
