/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Additivity of singular chains with local coefficients

For a local coefficient system on a disjoint union, twisted singular chains are the coproduct
of the chains of the summands with the restricted systems. The coproduct inclusions are the
chain maps induced by the inclusions of spaces. The degreewise decomposition is compatible
with the differentials, including the coefficient transport on the first face.

A singular simplex of a disjoint union lies in exactly one summand. Reindexing the coproduct
of its coefficient fibres therefore identifies it with an iterated coproduct over summands
and their singular simplices. Exactness of coproducts of modules gives the corresponding
decomposition of twisted homology in every degree. This chain decomposition also gives the
product decomposition of cochains with local coefficients after applying `Hom(-, M)`.

## References

* A. Hatcher, *Algebraic Topology*, Sections 2.1 and 3.H.

The simplex decomposition is `TauCeti.toSSet_map_sigmaι_app_bijective`. The construction uses
Mathlib's `sigmaSigmaIso` and `Sigma.whiskerEquiv` to reindex coproducts, and follows the
ordinary additivity construction in `TauCeti.AlgebraicTopology.Singular.Additivity`.
-/

public section

noncomputable section

open CategoryTheory Limits TopCat
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

section Coproduct

variable {R : Type u} [Ring R] {ι : Type v} (X : ι → TopCat.{v})
  {Y : TopCat.{v}} (f : ∀ i, X i ⟶ Y)
  (L : LocalCoefficientSystem.{u, v, max v w} R Y)

variable (n : ℕ) (h : Function.Bijective
  (fun p : Σ i, (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦ (TopCat.toSSet.map (f p.1)).app _ p.2))

/-- Reindex the coefficient fibres by the unique source simplex in the family. -/
private def coproductTwistedChainsIso :
    (∐ fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n) ≅
      L.twistedChainComplex.X n :=
  (Sigma.mapIso fun i ↦ eqToIso (twistedChainComplex_X ((pullback (f i).hom).obj L) n)) ≪≫
    (sigmaSigmaIso (fun i ↦ (TopCat.toSSet.obj (X i)) _⦋n⦌)
      (fun i σ ↦ ((pullback (f i).hom).obj L).obj (initialVertex σ))) ≪≫
    (Sigma.whiskerEquiv (g := fun σ ↦ L.obj (initialVertex σ))
      (Equiv.ofBijective _ h)
      (fun _ ↦ Iso.refl _)) ≪≫
    (eqToIso (twistedChainComplex_X L n)).symm

private lemma ι_coproductTwistedChainsIso_hom (i : ι) :
    Sigma.ι (fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n) i ≫
        (coproductTwistedChainsIso X f L n h).hom =
      (twistedChainComplexMap (f i) L).f n := by
  apply twistedChainComplex_hom_ext
  intro σ
  rw [ιTwistedChainComplex_twistedChainComplexMap_f]
  -- The pulled-back fibre and the fibre of the included simplex coincide at default
  -- transparency; this is the coefficient identification used to construct the reindexing.
  erw [coproductTwistedChainsIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    eqToIso.inv, Sigma.ι_mapIso_hom_assoc, eqToIso.hom,
    ιTwistedChainComplex_eqToHom_assoc, sigmaSigmaIso_hom, Sigma.ι_comp_desc_assoc,
    Sigma.ι_comp_desc_assoc, Sigma.whiskerEquiv_hom, Sigma.ι_comp_map'_assoc, Category.id_comp,
    ← ιTwistedChainComplex_eqToHom L n ((TopCat.toSSet.map (f i)).app _ σ), Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- If every singular `n`-simplex of `Y` comes from exactly one member of a family of maps,
then twisted `n`-chains of `Y` are the coproduct of the twisted `n`-chains of that family,
with coefficient systems pulled back along those maps. -/
def isColimitCofanTwistedChainComplexXOfBijective :
    IsColimit (Cofan.mk (L.twistedChainComplex.X n)
      (fun i ↦ (twistedChainComplexMap (f i) L).f n) :
      Cofan fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n) :=
  IsColimit.ofIsoColimit
    (coproductIsCoproduct
      (fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n))
    (Cocone.ext (coproductTwistedChainsIso X f L n h) (fun ⟨i⟩ ↦
      ι_coproductTwistedChainsIso_hom X f L n h i))

end Coproduct

variable {R : Type u} [Ring R] {ι : Type v} (X : ι → TopCat.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R (TopCat.of (Σ i, X i)))

/-- Twisted singular chains of a disjoint union are the coproduct of the twisted chains of
its summands, with coefficient systems pulled back along the summand inclusions. -/
def isColimitCofanTwistedChainComplex :
    IsColimit (Cofan.mk L.twistedChainComplex
      (fun i ↦ twistedChainComplexMap (sigmaι X i) L) :
      Cofan fun i ↦ ((pullback (sigmaι X i).hom).obj L).twistedChainComplex) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  exact (isColimitMapCoconeCofanMkEquiv
    (HomologicalComplex.eval (ModuleCat.{max v w} R) (ComplexShape.down ℕ) n) _ _).symm
      (isColimitCofanTwistedChainComplexXOfBijective X (sigmaι X) L n
        (toSSet_map_sigmaι_app_bijective X (Opposite.op ⦋n⦌)))

/-- Twisted singular homology of a disjoint union is the coproduct of the twisted homologies
of its summands. The coproduct legs are the maps induced by the actual inclusions. -/
def isColimitCofanTwistedHomology (k : ℕ) :
    IsColimit (Cofan.mk (L.twistedHomology k)
      (fun i ↦ twistedHomologyMap (sigmaι X i) L k) :
      Cofan fun i ↦ ((pullback (sigmaι X i).hom).obj L).twistedHomology k) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor _ _ k) _ _
    (isColimitCofanTwistedChainComplex X L)

end TauCeti.LocalCoefficientSystem
