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

/-- Expand each summand's twisted `n`-chains into the coproduct of its simplex fibres. -/
private def coproductTwistedChainsExpandIso :
    (∐ fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n) ≅
      ∐ fun i ↦ ∐ fun σ : (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦
        ((pullback (f i).hom).obj L).obj (initialVertex σ) :=
  Sigma.mapIso fun i ↦ eqToIso (twistedChainComplex_X ((pullback (f i).hom).obj L) n)

@[reassoc]
private lemma ι_coproductTwistedChainsExpandIso_hom (i : ι) (σ : (TopCat.toSSet.obj (X i)) _⦋n⦌) :
    ιTwistedChainComplex ((pullback (f i).hom).obj L) n σ ≫
        Sigma.ι (fun j ↦ (((pullback (f j).hom).obj L).twistedChainComplex).X n) i ≫
          (coproductTwistedChainsExpandIso X f L n).hom =
      Sigma.ι (fun τ : (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦
          ((pullback (f i).hom).obj L).obj (initialVertex τ)) σ ≫
        Sigma.ι (fun j ↦ ∐ fun τ : (TopCat.toSSet.obj (X j)) _⦋n⦌ ↦
          ((pullback (f j).hom).obj L).obj (initialVertex τ)) i := by
  simp only [coproductTwistedChainsExpandIso, Sigma.ι_mapIso_hom, eqToIso.hom,
    ιTwistedChainComplex_eqToHom_assoc]

/-- Reindex the iterated coproduct of simplex fibres along the simplex bijection `h`. -/
private def coproductTwistedChainsReindexIso :
    (∐ fun i ↦ ∐ fun σ : (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦
        ((pullback (f i).hom).obj L).obj (initialVertex σ)) ≅
      ∐ fun σ : (TopCat.toSSet.obj Y) _⦋n⦌ ↦ L.obj (initialVertex σ) :=
  (sigmaSigmaIso (fun i ↦ (TopCat.toSSet.obj (X i)) _⦋n⦌)
      (fun i σ ↦ ((pullback (f i).hom).obj L).obj (initialVertex σ))) ≪≫
    (Sigma.whiskerEquiv (g := fun σ ↦ L.obj (initialVertex σ))
      (Equiv.ofBijective _ h)
      (fun _ ↦ Iso.refl _))

@[reassoc]
private lemma ι_coproductTwistedChainsReindexIso_hom (i : ι)
    (σ : (TopCat.toSSet.obj (X i)) _⦋n⦌) :
    Sigma.ι (fun τ : (TopCat.toSSet.obj (X i)) _⦋n⦌ ↦
        ((pullback (f i).hom).obj L).obj (initialVertex τ)) σ ≫
      Sigma.ι (fun j ↦ ∐ fun τ : (TopCat.toSSet.obj (X j)) _⦋n⦌ ↦
        ((pullback (f j).hom).obj L).obj (initialVertex τ)) i ≫
        (coproductTwistedChainsReindexIso X f L n h).hom =
      Sigma.ι (fun τ : (TopCat.toSSet.obj Y) _⦋n⦌ ↦ L.obj (initialVertex τ))
        ((TopCat.toSSet.map (f i)).app _ σ) := by
  -- The pulled-back fibre and the fibre of the included simplex coincide at default
  -- transparency; this is the coefficient identification used to construct the reindexing.
  erw [coproductTwistedChainsReindexIso, Iso.trans_hom, sigmaSigmaIso_hom, Sigma.ι_comp_desc_assoc,
    Sigma.ι_comp_desc_assoc, Sigma.whiskerEquiv_hom, Sigma.ι_comp_map', Category.id_comp]
  rfl

private lemma ι_eqToIso_twistedChainComplex_X_inv (τ : (TopCat.toSSet.obj Y) _⦋n⦌) :
    Sigma.ι (fun σ : (TopCat.toSSet.obj Y) _⦋n⦌ ↦ L.obj (initialVertex σ)) τ ≫
        (eqToIso (twistedChainComplex_X L n)).inv =
      ιTwistedChainComplex L n τ := by
  rw [← ιTwistedChainComplex_eqToHom_assoc]
  simp

/-- Reindex the coefficient fibres by the unique source simplex in the family. -/
private def coproductTwistedChainsIso :
    (∐ fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n) ≅
      L.twistedChainComplex.X n :=
  coproductTwistedChainsExpandIso X f L n ≪≫
    coproductTwistedChainsReindexIso X f L n h ≪≫
    (eqToIso (twistedChainComplex_X L n)).symm

private lemma ι_coproductTwistedChainsIso_hom (i : ι) :
    Sigma.ι (fun i ↦ (((pullback (f i).hom).obj L).twistedChainComplex).X n) i ≫
        (coproductTwistedChainsIso X f L n h).hom =
      (twistedChainComplexMap (f i) L).f n := by
  apply twistedChainComplex_hom_ext
  intro σ
  simp only [coproductTwistedChainsIso, Iso.trans_hom, Iso.symm_hom,
    ι_coproductTwistedChainsExpandIso_hom_assoc, ι_coproductTwistedChainsReindexIso_hom_assoc,
    ιTwistedChainComplex_twistedChainComplexMap_f]
  exact ι_eqToIso_twistedChainComplex_X_inv L n _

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
