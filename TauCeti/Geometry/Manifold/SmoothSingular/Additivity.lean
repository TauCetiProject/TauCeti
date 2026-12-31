/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.CategoryTheory.Subfunctor.Coproduct

/-!
# Additivity of smooth singular chains over disjoint open sets

Let `s i` be pairwise disjoint open subsets of a manifold `M`. A smooth singular simplex of the
union `⨆ i, s i` has connected image, so it lies in exactly one `s i`. Read in `s i`, it is still
smooth, because smoothness into an open submanifold is smoothness into the ambient manifold
(`TauCeti.smoothSingularSubcomplex_preimage_inclusion`). Restricting the coproduct decomposition
of singular simplicial sets (`CategoryTheory.Subfunctor.isColimitCofanOfPreimageLE`), the smooth
singular subcomplex of the union is the coproduct of the smooth singular subcomplexes of the
`s i`, with the maps induced by the inclusions as the cofan legs
(`TauCeti.isColimitCofanSmoothSingularOpens`). Hence in each degree the smooth singular simplices
of the union are the disjoint union of those of the `s i`
(`TauCeti.smoothSingularSubcomplexMap_inclusion_app_bijective`).

Since the simplicial chain complex functor preserves coproducts, the smooth singular chain
complex of the union is the coproduct of the smooth singular chain complexes of the `s i`
(`TauCeti.isColimitCofanSmoothSingularChainComplexOpens`), and when coproducts are exact in the
coefficient category, as for modules over a ring, so is smooth singular homology in every degree
(`TauCeti.isColimitCofanSmoothSingularHomologyOpens`). Ordinary singular chains and homology
decompose in the same way (`TauCeti.isColimitCofanSingularChainComplexOpens`).

If coproducts indexed by `ι` are exact in the coefficient category and the inclusion of smooth
chains into singular chains is a quasi-isomorphism on every `s i`, then it is one on the union. This
is a case of `TauCeti.quasiIso_chainComplexMap_preimage_subtypeVal_ι_iSup`, which holds under the
same condition for every subcomplex of the singular simplices of `M`.

The index type lives in the universe of `M`, as for the additivity of singular chains.

## Main results

* `TauCeti.smoothSingularSubcomplexMap_inclusion_app_bijective`: in each degree, the smooth
  singular simplices of `⨆ i, s i` are those of the `s i`.
* `TauCeti.isColimitCofanSmoothSingularOpens`: the smooth singular subcomplex of `⨆ i, s i` is the
  coproduct of those of the `s i`.
* `TauCeti.isColimitCofanSmoothSingularChainComplexOpens`,
  `TauCeti.isColimitCofanSmoothSingularHomologyOpens`: the same for smooth singular chains and,
  under exactness of coproducts, smooth singular homology.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, proof of Theorem 18.7 (the
  disjoint-union step of the comparison of smooth and singular homology).
-/

public section

noncomputable section

open CategoryTheory Limits Function Set TopologicalSpace TopCat
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type u} (s : ι → Opens M)

variable (I) in
/-- The smooth singular subcomplex of a union of pairwise disjoint open sets `s i` is the
coproduct of the smooth singular subcomplexes of the `s i`, with the maps induced by the
inclusions as the cofan legs. -/
def isColimitCofanSmoothSingularOpens (hs : Pairwise (Disjoint on s)) :
    IsColimit (Cofan.mk (smoothSingularSubcomplex I ↥(⨆ i, s i) : SSet)
      (fun i ↦ smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s i))
        (contMDiff_inclusion _)) :
      Cofan fun i ↦ (smoothSingularSubcomplex I (s i) : SSet)) :=
  Subfunctor.isColimitCofanOfPreimageLE _ _ (isColimitCofanToSSetOpens s hs) _
    (fun i ↦ by
      rw [← SSet.Subcomplex.preimage_eq_subfunctor_preimage]
      exact (smoothSingularSubcomplex_preimage_inclusion (le_iSup s i)).le) _
    (fun i ↦ smoothSingularSubcomplexMap_ι (contMDiff_inclusion (le_iSup s i)))

variable (I) in
/-- In each degree, the smooth singular simplices of a union of pairwise disjoint open sets `s i`
are exactly the smooth singular simplices of the members: such a simplex lies in a unique `s i`,
and it comes from a unique smooth singular simplex there. -/
theorem smoothSingularSubcomplexMap_inclusion_app_bijective (hs : Pairwise (Disjoint on s))
    (n : SimplexCategoryᵒᵖ) : Function.Bijective
      (fun p : Σ i, (smoothSingularSubcomplex I (s i) : SSet).obj n ↦
        (smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s p.1))
          (contMDiff_inclusion _)).app n p.2) :=
  (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).1
    ⟨isColimitMapCoconeCofanMkEquiv ((evaluation _ _).obj n) _ _
      (isColimitOfPreserves ((evaluation _ _).obj n) (isColimitCofanSmoothSingularOpens I s hs))⟩

section Chains

variable (C : Type v) [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] (R : C)

variable (I) in
/-- **Additivity of smooth singular chains over disjoint open sets.** The smooth singular chain
complex of a union of pairwise disjoint open sets `s i`, with coefficients in `R`, is the coproduct
of the smooth singular chain complexes of the `s i`, with the maps induced by the inclusions as
the cofan legs. -/
def isColimitCofanSmoothSingularChainComplexOpens (hs : Pairwise (Disjoint on s)) :
    IsColimit (Cofan.mk ((smoothSingularSubcomplex I ↥(⨆ i, s i) : SSet).chainComplex R)
      (fun i ↦ SSet.chainComplexMap (smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s i))
        (contMDiff_inclusion _)) R) :
      Cofan fun i ↦ (smoothSingularSubcomplex I (s i) : SSet).chainComplex R) :=
  isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor C).obj R) _ _
    (isColimitCofanSmoothSingularOpens I s hs)

end Chains

section Homology

variable (C : Type v) [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  [HasExactColimitsOfShape (Discrete ι) C] (R : C) (k : ℕ)

variable (I) in
/-- **Additivity of smooth singular homology over disjoint open sets.** If coproducts indexed by
`ι` are exact in `C`, then in every degree the smooth singular homology of a union of pairwise
disjoint open sets `s i`, with coefficients in `R`, is the coproduct of the smooth singular
homologies of the `s i`, with the maps induced by the inclusions as the cofan legs. -/
def isColimitCofanSmoothSingularHomologyOpens (hs : Pairwise (Disjoint on s)) :
    IsColimit (Cofan.mk ((smoothSingularSubcomplex I ↥(⨆ i, s i) : SSet).homology R k)
      (fun i ↦ SSet.homologyMap (smoothSingularSubcomplexMap (Opens.inclusion (le_iSup s i))
        (contMDiff_inclusion _)) R k) :
      Cofan fun i ↦ (smoothSingularSubcomplex I (s i) : SSet).homology R k) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor C _ k) _ _
    (isColimitCofanSmoothSingularChainComplexOpens I s C R hs)

end Homology

end TauCeti
