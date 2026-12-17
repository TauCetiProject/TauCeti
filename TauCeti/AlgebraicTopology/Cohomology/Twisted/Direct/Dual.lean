/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Hom

/-!
# Cochains with values in the dual system are linear forms on twisted chains

Let `L` be a local system of modules over a commutative ring `R` on a space `X`, and `L^∨` its dual
system (`TauCeti.LocalCoefficientSystem.dual`), with fibre `Hom_R(L(x), R)` at `x`. A singular
`n`-cochain with values in `L^∨` (`TauCeti.LocalCoefficientSystem.cochainComplex`) assigns to every
singular `n`-simplex `σ` a linear form on the fibre of `L` at the initial vertex of `σ`. The twisted
`n`-chains of `L` are the direct sum of these fibres, so such a family is the same as one linear
form on the twisted chains. The dual system is the Hom system `Hom_R(L, R)`
(`TauCeti.LocalCoefficientSystem.dualIsoHomSystem`), so this is the case `M = R` of the
identification of cochains with values in `Hom_R(L, M)` with the twisted cochains
(`TauCeti.LocalCoefficientSystem.cochainComplexHomSystemIso`), compatible with the differentials.
So the cochains with values in `L^∨` are the complex `Hom_R(C_*(X; L), R)` of
`TauCeti.LocalCoefficientSystem.twistedCochainComplex`
(`TauCeti.LocalCoefficientSystem.cochainComplexDualIso`), and

`Hⁿ(X; L^∨) ≅ Hⁿ(Hom_R(C_*(X; L), R))`

(`TauCeti.LocalCoefficientSystem.cohomologyDualIso`). No finiteness or reflexivity of the fibres
of `L` is needed. Recovering `L` itself from `L^∨` by a double dual is a separate matter, which
requires the fibres to be reflexive.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexDualIso`: the isomorphism of cochain complexes
  `C^*(X; L^∨) ≅ Hom_R(C_*(X; L), R)`.
* `TauCeti.LocalCoefficientSystem.cohomologyDualIso`: the induced isomorphism on cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} R X)

/-- **Cochains with values in the dual system are linear forms on twisted chains.** The singular
cochains of `X` with values in the dual `L^∨` of a local system `L` form the complex
`Hom_R(C_*(X; L), R)` of linear forms on the singular chains twisted by `L`. -/
def cochainComplexDualIso :
    L.dual.cochainComplex ≅ L.twistedCochainComplex R (ModuleCat.of R R) :=
  (cochainComplexFunctor R X).mapIso L.dualIsoHomSystem ≪≫
    L.cochainComplexHomSystemIso (ModuleCat.of R R)

/-- On the summand of a singular simplex `σ`, the linear form associated to a cochain with values
in the dual system is the value of the cochain at `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
@[reassoc]
lemma ιTwistedChainComplex_cochainComplexDualIso_hom_f_apply (n : ℕ) (c : L.dual.cochainComplex.X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ιTwistedChainComplex L n σ ≫ (cochainComplexDualIso L).hom.f n c =
      ModuleCat.ofHom (cochainComplexEval L.dual n σ c) := by
  rw [cochainComplexDualIso, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ιTwistedChainComplex_cochainComplexHomSystemIso_hom_f_apply, Functor.mapIso_hom,
    cochainComplexCoefficientMap_eval]
  -- The value is read in the Hom system, whose fibres are the modules of morphisms only after
  -- unfolding `TauCeti.LocalCoefficientSystem.homSystem`, so the last step is not a rewrite.
  exact dualIsoHomSystem_hom_app_hom_apply L _ _

/-- The cochain with values in the dual system associated to a linear form on the twisted chains
takes at `σ` the value of the form on the summand of `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexEval_cochainComplexDualIso_inv_f_apply (n : ℕ)
    (g : (L.twistedCochainComplex R (ModuleCat.of R R)).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval L.dual n σ ((cochainComplexDualIso L).inv.f n g) =
      (ιTwistedChainComplex L n σ ≫ g).hom := by
  rw [cochainComplexDualIso, Iso.trans_inv, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    Functor.mapIso_inv, cochainComplexCoefficientMap_eval,
    cochainComplexEval_cochainComplexHomSystemIso_inv_f_apply]
  -- As in `ιTwistedChainComplex_cochainComplexDualIso_hom_f_apply`, the last step is not a rewrite.
  exact dualIsoHomSystem_inv_app_hom_apply L _ _

/-- **Cohomology with values in the dual system** is the cohomology of the complex of linear forms
on the singular chains twisted by `L`: `Hⁿ(X; L^∨) ≅ Hⁿ(Hom_R(C_*(X; L), R))`. -/
def cohomologyDualIso (n : ℕ) :
    L.dual.cohomology n ≅ L.twistedCohomology R (ModuleCat.of R R) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainComplexDualIso L)

/-- The isomorphism on cohomology is induced by the isomorphism of cochain complexes. -/
lemma cohomologyDualIso_hom (n : ℕ) :
    (cohomologyDualIso L n).hom =
      HomologicalComplex.homologyMap (cochainComplexDualIso L).hom n :=
  (rfl)

end TauCeti.LocalCoefficientSystem
