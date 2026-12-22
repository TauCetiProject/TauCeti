/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences of filtered spaces

A map `f : Y ⟶ Y'` of spaces filtered by increasing families of subsets `X q` and `X' q` which is a
weak homotopy equivalence `Y ⟶ Y'` and `X q ⟶ X' q` for every `q` induces quasi-isomorphisms on all
pieces of the filtrations of singular chains, with coefficients in any module in the universe of the
spaces. Hence it induces an isomorphism of the spectral objects of the two filtered spaces, and so
of their spectral sequences on every page and of their abutments. No homotopy inverse preserving the
filtrations is needed.

## Main results

* `TauCeti.quasiIso_chainFiltrationMap_app_of_isWeakHomotopyEquivalence`: the map is a
  quasi-isomorphism on every piece of the filtrations of singular chains.
* `TauCeti.isIso_spectralObjectMap_chainFiltrationMap_of_isWeakHomotopyEquivalence`: the map
  induces an isomorphism of spectral objects.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.21.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2.
-/

public section

open CategoryTheory Set AlgebraicTopology

universe w u

namespace TauCeti

variable {A : Type w} [Ring A] (M : ModuleCat.{u} A) {Y Y' : TopCat.{u}} {X : ℤ → Set Y}
  {X' : ℤ → Set Y'} (hX : Monotone X) (hX' : Monotone X') {f : Y ⟶ Y'}
  (hf : ∀ q, MapsTo f (X q) (X' q))

/-- A map of filtered spaces which is a weak homotopy equivalence on the spaces and on every piece
of the filtrations induces quasi-isomorphisms on all pieces of the filtrations of singular chains,
including those at `⊥` and `⊤`. -/
theorem quasiIso_chainFiltrationMap_app_of_isWeakHomotopyEquivalence
    (h : f.hom.IsWeakHomotopyEquivalence)
    (hq : ∀ q, (⟨(hf q).restrict, f.hom.continuous.restrict (hf q)⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) (a : EInt) :
    QuasiIso ((chainFiltrationMap (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M))
      hX hX' f hf).app a) := by
  rw [chainFiltrationMap_def]
  have : QuasiIso (((singularChainComplexFunctor (ModuleCat.{u} A)).obj M).map f) :=
    h.quasiIso_chainComplexMap M
  have : QuasiIso (((singularChainComplexFunctor (ModuleCat.{u} A)).obj M).map f ≫
      (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M) : _ ⟶ _).app Y') := by
    rw [NatTrans.id_app, Category.comp_id]
    infer_instance
  refine CochainComplex.quasiIso_filtrationFunctorMap_app _ _ (fun q ↦ ?_) a
  -- On the stage at `q`, identified with the chains of `X q`, the map is that of `X q ⟶ X' q`.
  have e := chainFiltrationMap_app_comp_filtrationFunctorObjIsoOfEqMk_hom
    (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M)) hX hX' f hf q
  have : QuasiIso (((singularChainComplexFunctor (ModuleCat.{u} A)).obj M).map
      (TopPair.Hom.snd (TopPair.ofSubsetMap f (hf q)))) := by
    have hs : TopPair.Hom.snd (TopPair.ofSubsetMap f (hf q)) =
        TopCat.ofHom ⟨(hf q).restrict, f.hom.continuous.restrict (hf q)⟩ := by
      ext x
      exact Subtype.ext (TopPair.ofSubsetMap_snd_apply f (hf q) x)
    rw [hs]
    exact (hq q).quasiIso_chainComplexMap M
  rw [NatTrans.id_app, Category.comp_id, ← Iso.eq_comp_inv, chainFiltrationMap_def] at e
  rw [e]
  infer_instance

/-- A map of filtered spaces which is a weak homotopy equivalence on the spaces and on every piece
of the filtrations induces an isomorphism of the spectral objects of the filtered spaces. -/
theorem isIso_spectralObjectMap_chainFiltrationMap_of_isWeakHomotopyEquivalence
    (h : f.hom.IsWeakHomotopyEquivalence)
    (hq : ∀ q, (⟨(hf q).restrict, f.hom.continuous.restrict (hf q)⟩ :
      C(X q, X' q)).IsWeakHomotopyEquivalence) :
    IsIso (CochainComplex.spectralObjectMap
      (chainFiltrationMap (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} A)).obj M))
        hX hX' f hf)) := by
  have := quasiIso_chainFiltrationMap_app_of_isWeakHomotopyEquivalence M hX hX' hf h hq
  infer_instance

end TauCeti
