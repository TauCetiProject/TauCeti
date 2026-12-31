/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic

/-!
# Twisted homology of a trivialized local system

Let `L` be a local coefficient system on a space `X` with a trivialization, that is, an isomorphism
`e : L ≅ M` with the constant system at a module `M`. Twisted homology with coefficients in `L` is
then ordinary singular homology with coefficients in `M`:

`Hₙ(X; L) ≅ Hₙ(X; M)`

(`TauCeti.LocalCoefficientSystem.twistedHomologyIsoSingularHomology`), naturally in the trivialized
system.

## Main definitions

* `TauCeti.LocalCoefficientSystem.twistedHomologyIsoSingularHomology`: `Hₙ(X; L) ≅ Hₙ(X; M)` for a
  local system `L` with a trivialization `L ≅ M`.

## Main results

* `TauCeti.LocalCoefficientSystem.twistedHomologyIsoSingularHomology_hom_naturality`: a morphism
  `L ⟶ L'` of trivialized local systems, read as a linear map `φ : M ⟶ M'`, acts on `Hₙ(X; M)` by
  the change of coefficients along `φ`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}
  {L L' : LocalCoefficientSystem.{u, v, max v w} R X} {M M' : ModuleCat.{max v w} R}

/-- **Twisted homology of a trivialized local system.** An isomorphism `e` of a local system `L`
with the constant system at `M` identifies the homology of `X` with coefficients in `L` with its
singular homology with coefficients in `M`. -/
def twistedHomologyIsoSingularHomology (e : L ≅ (constantFunctor X).obj M) (n : ℕ) :
    L.twistedHomology n ≅ ((singularHomologyFunctor (ModuleCat.{max v w} R) n).obj M).obj X :=
  twistedHomologyCoefficientIso e n ≪≫ twistedHomologyConstantIso X M n

/-- The identification `Hₙ(X; L) ≅ Hₙ(X; M)` is the change of coefficients along the trivialization
of `L`, followed by the comparison of twisted homology with constant coefficients with singular
homology. -/
lemma twistedHomologyIsoSingularHomology_hom (e : L ≅ (constantFunctor X).obj M) (n : ℕ) :
    (twistedHomologyIsoSingularHomology e n).hom =
      twistedHomologyCoefficientMap e.hom n ≫ (twistedHomologyConstantIso X M n).hom := by
  rw [twistedHomologyIsoSingularHomology, Iso.trans_hom, twistedHomologyCoefficientIso_hom]

/-- **The identification `Hₙ(X; L) ≅ Hₙ(X; M)` is natural in the trivialized local system**: if
`η : L ⟶ L'` corresponds, under trivializations `e : L ≅ M` and `e' : L' ≅ M'`, to the constant
morphism with value `φ : M ⟶ M'`, then the change of coefficients along `η` corresponds to that
along `φ`. -/
@[reassoc]
theorem twistedHomologyIsoSingularHomology_hom_naturality (e : L ≅ (constantFunctor X).obj M)
    (e' : L' ≅ (constantFunctor X).obj M') {η : L ⟶ L'} {φ : M ⟶ M'}
    (h : η ≫ e'.hom = e.hom ≫ (constantFunctor X).map φ) (n : ℕ) :
    twistedHomologyCoefficientMap η n ≫ (twistedHomologyIsoSingularHomology e' n).hom =
      (twistedHomologyIsoSingularHomology e n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{max v w} R) n).map φ).app X := by
  rw [twistedHomologyIsoSingularHomology_hom, twistedHomologyIsoSingularHomology_hom,
    Category.assoc, ← twistedHomologyConstantIso_hom_naturality,
    ← twistedHomologyCoefficientMap_comp_assoc, h, twistedHomologyCoefficientMap_comp_assoc]

end TauCeti.LocalCoefficientSystem
