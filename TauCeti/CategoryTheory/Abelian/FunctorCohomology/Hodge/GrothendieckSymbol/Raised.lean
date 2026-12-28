/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol.Ideal
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Raised
import TauCeti.Algebra.Homology.Ext.Map.Universe

/-!
# Grothendieck's symbol with raised coefficients

Excision for Hodge cohomology holds with coefficients raised to the universe of Hodge pairs
(`CategoryTheory.Functor.RaisedHodgeCohomology`), so the classes built from Grothendieck's symbol
by excision, such as the classes of rational points, live there. This file raises the symbol, and
defines the symbol `[dg/g]` of a `d`-tuple `g` in a commutative `k`-algebra `R` as its pull-back
along the map `Spec R ⟶ 𝔸^d` given by `g`.

## Main definitions

* `TauCeti.CommAlgCat.HodgePair.raisedSymbolClass d`: the raised symbol `[dT/T]`.
* `TauCeti.CommAlgCat.HodgePair.tupleSymbol g hV`: the symbol `[dg/g]` relative to a part `V` of
  `Spec R` on which `g` is unimodular.

## Main results

* `TauCeti.CommAlgCat.HodgePair.raiseHodgeCohomology_symbolClass`: the raised symbol does not
  depend on the universe in which the symbol is formed.
* `TauCeti.CommAlgCat.HodgePair.tupleSymbol_eq_of_span_eq`: the symbol of a tuple only depends on
  the ideal it generates.
* `TauCeti.CommAlgCat.HodgePair.raisedHodgeCohomologyPullback_tupleSymbol`: symbols of tuples pull
  back to symbols of tuples.

## References

* R. Hartshorne, *Residues and Duality*, Lecture Notes in Math. 20, Springer, 1966, III.9.
* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`; Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Limits Opposite Abelian TauCeti.Abelian TauCeti.FunctorOfPoints

universe t t' u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]

/-- Grothendieck's symbol `[dT/T] ∈ H^d_Hdg(𝔸^d, 𝔸^d ∖ 0)` with raised coefficients: the raise of
`symbolClass d`, which does not depend on the universe in which `symbolClass d` is formed
(`TauCeti.CommAlgCat.HodgePair.raiseHodgeCohomology_symbolClass`). -/
noncomputable def raisedSymbolClass (d : ℕ) :
    (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι
      AddCommGrpCat.free)).RaisedHodgeCohomology.{t'} d :=
  letI := HasExt.standard (HodgePair.{u} k ⥤ AddCommGrpCat.{u})
  Functor.raiseHodgeCohomology.{_, t'} _ d (symbolClass d)

/-- Raising the coefficients of `symbolClass d`, formed in any universe, gives
`raisedSymbolClass d`. -/
@[simp]
lemma raiseHodgeCohomology_symbolClass [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] (d : ℕ) :
    Functor.raiseHodgeCohomology.{t, t'} _ d (symbolClass.{t} (k := k) d) =
      raisedSymbolClass.{t'} d := by
  let := HasExt.standard (HodgePair.{u} k ⥤ AddCommGrpCat.{u})
  apply (ExtWithAction.toExt _).injective
  rw [raisedSymbolClass, Functor.toExt_raiseHodgeCohomology, Functor.toExt_raiseHodgeCohomology,
    toExt_symbolClass, toExt_symbolClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀,
    ← Witnessed.mapExactFunctor_id_cocycleClass.{t, u + 1},
    Ext.mapExactFunctor_mapExactFunctor_id]

variable {R : _root_.CommAlgCat.{u} k} {d : ℕ}

/-- The symbol `[dg/g]` of a `d`-tuple `g` in `R`: the pull-back of Grothendieck's symbol along the
map `Spec R ⟶ 𝔸^d` given by `g`, relative to a part `V` of `Spec R` on which `g` is unimodular. -/
noncomputable def tupleSymbol (g : Fin d → R) {V : Subfunctor (uliftCoyoneda.{0}.obj (op R))}
    (hV : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm g)) :
    (cokernel (Functor.whiskerRight V.ι AddCommGrpCat.free)).RaisedHodgeCohomology.{t'} d :=
  NatTrans.raisedHodgeCohomologyPullback (V.relativeFreeMap _ _ hV) d (raisedSymbolClass d)

/-- The definition of `tupleSymbol` as a pull-back of Grothendieck's symbol. -/
lemma tupleSymbol_def (g : Fin d → R) {V : Subfunctor (uliftCoyoneda.{0}.obj (op R))}
    (hV : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm g)) :
    tupleSymbol.{t'} g hV =
      NatTrans.raisedHodgeCohomologyPullback (V.relativeFreeMap _ _ hV) d (raisedSymbolClass d) :=
  (rfl)

/-- Two `d`-tuples in `R` that generate the same ideal have the same symbol, when `R` has formally
étale coordinates. -/
theorem tupleSymbol_eq_of_span_eq {ι : Type*} [Finite ι]
    {x : ι → R} (hx : (MvPolynomial.aeval (R := k) x).toRingHom.FormallyEtale) {f g : Fin d → R}
    (hfg : Ideal.span (Set.range f) = Ideal.span (Set.range g))
    {V : Subfunctor (uliftCoyoneda.{0}.obj (op R))}
    (hf : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm f))
    (hg : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm g)) :
    tupleSymbol.{t'} f hf = tupleSymbol.{t'} g hg := by
  let := HasExt.standard (HodgePair.{u} k ⥤ AddCommGrpCat.{u})
  simp only [tupleSymbol, raisedSymbolClass,
    NatTrans.raisedHodgeCohomologyPullback_raiseHodgeCohomology,
    hodgeCohomologyPullback_symbolClass_eq_of_span_eq hx hfg hf hg]

/-- The symbol of `g` relative to `V` restricts to the symbol of `g` relative to a smaller `W`. -/
lemma raisedHodgeCohomologyPullback_id_tupleSymbol (g : Fin d → R)
    {V W : Subfunctor (uliftCoyoneda.{0}.obj (op R))}
    (hV : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm g))
    (hW : W ≤ V.preimage (𝟙 _)) :
    NatTrans.raisedHodgeCohomologyPullback (W.relativeFreeMap V (𝟙 _) hW) d
        (tupleSymbol.{t'} g hV) =
      tupleSymbol.{t'} g (hW.trans (V.preimage_id.le.trans hV)) := by
  rw [tupleSymbol, tupleSymbol, ← NatTrans.raisedHodgeCohomologyPullback_comp_apply,
    Subfunctor.relativeFreeMap_comp]
  simp only [Category.id_comp]

/-- The symbol of `g` pulls back along `φ : R ⟶ S` to the symbol of the image of `g` in `S`. -/
lemma raisedHodgeCohomologyPullback_tupleSymbol {S : _root_.CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : Fin d → R) {V : Subfunctor (uliftCoyoneda.{0}.obj (op R))}
    (hV : V ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm g))
    {W : Subfunctor (uliftCoyoneda.{0}.obj (op S))}
    (hW : W ≤ V.preimage (uliftCoyoneda.{0}.map φ.op))
    (hW' : W ≤ (unimodular.{u, 0, u} k (Fin d)).preimage (uliftCoyonedaEquiv.{0}.symm
      (φ.hom ∘ g))) :
    NatTrans.raisedHodgeCohomologyPullback (W.relativeFreeMap V _ hW) d (tupleSymbol.{t'} g hV) =
      tupleSymbol.{t'} (φ.hom ∘ g) hW' := by
  have h : uliftCoyoneda.{0}.map φ.op ≫ (uliftCoyonedaEquiv.{0} (X := op R)
      (F := opOp _ ⋙ affineSpaceFunctor k (Fin d))).symm g = uliftCoyonedaEquiv.symm (φ.hom ∘ g) :=
    (uliftCoyonedaEquiv_symm_map (F := opOp _ ⋙ affineSpaceFunctor k (Fin d)) φ g).symm
  rw [tupleSymbol, tupleSymbol, ← NatTrans.raisedHodgeCohomologyPullback_comp_apply,
    Subfunctor.relativeFreeMap_comp]
  simp only [h]

end TauCeti.CommAlgCat.HodgePair
