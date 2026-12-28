/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients.TensorRight
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Trivialization

/-!
# Twisted homology of a trivial local system with flat fibres

Let `L` be a local coefficient system on a space `X` over a commutative ring `R`, and let
`e : L ≅ M` be a trivialization of `L`, that is, an isomorphism with the constant system at a
module `M`.
Twisted homology with coefficients in `L` is then ordinary singular homology with coefficients in
`M` (`TauCeti.LocalCoefficientSystem.twistedHomologyIsoSingularHomology`), and for flat `M` the
universal coefficient isomorphism `Hₙ(X; R) ⊗ M ≅ Hₙ(X; M)`
(`ModuleCat.singularHomologyTensorRightIso`) gives

`Hₙ(X; L) ≅ Hₙ(X; R) ⊗ M`

(`TauCeti.LocalCoefficientSystem.twistedHomologyIsoTensor`). It is natural in the trivialized
system (`TauCeti.LocalCoefficientSystem.twistedHomologyIsoTensor_hom_naturality`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.twistedHomologyIsoTensor`: `Hₙ(X; L) ≅ Hₙ(X; R) ⊗ M` for a
  local system `L` with a trivialization `L ≅ M` with flat fibre `M`.

## Main results

* `TauCeti.LocalCoefficientSystem.twistedHomologyIsoTensor_hom_naturality`: a morphism `L ⟶ L'`
  of trivialized local systems, read as a linear map `φ : M ⟶ M'`, acts on `Hₙ(X; R) ⊗ M` by `φ`
  on the second factor.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.A and 3.H.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory

universe w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type w} [CommRing R] {X : TopCat.{w}} {L L' : LocalCoefficientSystem.{w, w, w} R X}
  {M M' : ModuleCat.{w} R} [Module.Flat R M] [Module.Flat R M']

/-- **Twisted homology of a trivial local system with flat fibres.** A trivialization
`e : L ≅ M` of a local system, with `M` a flat `R`-module, identifies the homology of `X` with
coefficients in `L` with `Hₙ(X; R) ⊗ M`. -/
def twistedHomologyIsoTensor (e : L ≅ (constantFunctor X).obj M) (n : ℕ) :
    L.twistedHomology n ≅
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X ⊗ M :=
  twistedHomologyIsoSingularHomology e n ≪≫
    ((M.singularHomologyTensorRightIso n).app X).symm

/-- The identification `Hₙ(X; L) ≅ Hₙ(X; R) ⊗ M`, followed by the universal coefficient isomorphism
`Hₙ(X; R) ⊗ M ≅ Hₙ(X; M)`, is the identification `Hₙ(X; L) ≅ Hₙ(X; M)` given by the
trivialization. -/
@[reassoc]
lemma twistedHomologyIsoTensor_hom_comp_singularHomologyTensorRightIso_hom_app
    (e : L ≅ (constantFunctor X).obj M) (n : ℕ) :
    (twistedHomologyIsoTensor e n).hom ≫ (M.singularHomologyTensorRightIso n).hom.app X =
      (twistedHomologyIsoSingularHomology e n).hom := by
  simp [twistedHomologyIsoTensor]

/-- **The identification `Hₙ(X; L) ≅ Hₙ(X; R) ⊗ M` is natural in the trivialized local system**:
if `η : L ⟶ L'` corresponds, under trivializations `e : L ≅ M` and `e' : L' ≅ M'`, to the constant
morphism with value `φ : M ⟶ M'`, then the change of coefficients along `η` corresponds to `φ` on
the second factor. -/
@[reassoc]
theorem twistedHomologyIsoTensor_hom_naturality (e : L ≅ (constantFunctor X).obj M)
    (e' : L' ≅ (constantFunctor X).obj M') {η : L ⟶ L'} {φ : M ⟶ M'}
    (h : η ≫ e'.hom = e.hom ≫ (constantFunctor X).map φ) (n : ℕ) :
    twistedHomologyCoefficientMap η n ≫ (twistedHomologyIsoTensor e' n).hom =
      (twistedHomologyIsoTensor e n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X ◁ φ := by
  rw [twistedHomologyIsoTensor, twistedHomologyIsoTensor, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, Iso.app_inv, Iso.app_inv, Category.assoc,
    twistedHomologyIsoSingularHomology_hom_naturality_assoc e e' h,
    ModuleCat.singularHomologyTensorRightIso_inv_app_naturality]

end TauCeti.LocalCoefficientSystem
