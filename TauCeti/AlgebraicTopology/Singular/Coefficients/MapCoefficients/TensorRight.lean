/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import TauCeti.Algebra.Category.ModuleCat.Flat.Homology
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients.Naturality

/-!
# Singular homology with coefficients in a flat module

Let `M` be a flat module over a commutative ring `R`. Tensoring with `M` is an exact functor which
preserves coproducts, so it commutes with singular homology, and it sends the coefficient module `R`
to `R ⊗ M ≅ M`. This is the universal coefficient isomorphism

`Hₙ(X; R) ⊗ M ≅ Hₙ(X; M)`

(`ModuleCat.singularHomologyTensorRightIso`), natural in the space `X` by construction and in the
flat module `M` (`ModuleCat.singularHomologyTensorRightIso_hom_app_naturality`). Flatness is what
makes the `Tor` term of the universal coefficient theorem vanish: over `ℤ`, for the real projective
plane and `M = ℤ/2`, the left-hand side in degree `2` is `0` and the right-hand side is `ℤ/2`.

When `M` is a flat `R`-algebra `S`, the homology `Hₙ(X; S)` is also an `S`-module, and
`S ⊗ Hₙ(X; R) ≅ Hₙ(X; S)` is `S`-linear: see `TauCeti.singularHomologyTensorIso` and
`TopCat.singularHomologyBaseChangeEquiv`.

## Main definitions

* `ModuleCat.singularHomologyTensorRightIso`: `Hₙ(X; R) ⊗ M ≅ Hₙ(X; M)` for a flat module `M`, as an
  isomorphism of functors of `X`.

## Main results

* `ModuleCat.singularHomologyTensorRightIso_hom_app_naturality`,
  `ModuleCat.singularHomologyTensorRightIso_inv_app_naturality`: this isomorphism and its inverse
  are natural in `M`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory

universe w

namespace ModuleCat

variable {R : Type w} [CommRing R]

/-- **The universal coefficient isomorphism for flat coefficients.** For a flat `R`-module `M`,
singular homology with coefficients in `M` is the tensor product with `M` of singular homology with
coefficients in `R`, naturally in the space: `Hₙ(X; R) ⊗ M ≅ Hₙ(X; M)`. -/
def singularHomologyTensorRightIso (M : ModuleCat.{w} R) [Module.Flat R M] (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R) ⋙ tensorRight M ≅
      (singularHomologyFunctor (ModuleCat.{w} R) n).obj M :=
  (tensorRight M).singularHomologyFunctorObjCompIso (𝟙_ (ModuleCat.{w} R)) n ≪≫
    (singularHomologyFunctor (ModuleCat.{w} R) n).mapIso (λ_ M)

/-- At a space `X`, the isomorphism `Hₙ(X; R) ⊗ M ≅ Hₙ(X; M)` is the identification of
`Hₙ(X; R) ⊗ M` with `Hₙ(X; R ⊗ M)`, followed by the change of coefficients along `R ⊗ M ≅ M`. -/
lemma singularHomologyTensorRightIso_hom_app (M : ModuleCat.{w} R) [Module.Flat R M] (n : ℕ)
    (X : TopCat.{w}) :
    (singularHomologyTensorRightIso M n).hom.app X =
      ((tensorRight M).singularHomologyFunctorObjCompIso (𝟙_ (ModuleCat.{w} R)) n).hom.app X ≫
        ((singularHomologyFunctor (ModuleCat.{w} R) n).map (λ_ M).hom).app X :=
  (rfl)

/-- **The universal coefficient isomorphism for flat coefficients is natural in the module**: a
linear map `φ : M ⟶ N` of flat modules acts on `Hₙ(X; R) ⊗ M` through the second factor and on
`Hₙ(X; M)` by change of coefficients. -/
@[reassoc]
theorem singularHomologyTensorRightIso_hom_app_naturality {M N : ModuleCat.{w} R}
    [Module.Flat R M] [Module.Flat R N] (φ : M ⟶ N) (n : ℕ) (X : TopCat.{w}) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X ◁ φ ≫
        (singularHomologyTensorRightIso N n).hom.app X =
      (singularHomologyTensorRightIso M n).hom.app X ≫
        ((singularHomologyFunctor (ModuleCat.{w} R) n).map φ).app X := by
  have h : ((singularHomologyFunctor (ModuleCat.{w} R) n).map (𝟙_ (ModuleCat.{w} R) ◁ φ)).app X ≫
        ((singularHomologyFunctor (ModuleCat.{w} R) n).map (λ_ N).hom).app X =
      ((singularHomologyFunctor (ModuleCat.{w} R) n).map (λ_ M).hom).app X ≫
        ((singularHomologyFunctor (ModuleCat.{w} R) n).map φ).app X := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp, leftUnitor_naturality]
  rw [singularHomologyTensorRightIso_hom_app, singularHomologyTensorRightIso_hom_app,
    Category.assoc, ← h]
  -- The tensoringRight component is _ ◁ φ and the tensor unit is ModuleCat.of R R by definition.
  exact NatTrans.app_comp_singularHomologyFunctorObjCompIso_hom_app_assoc
    ((tensoringRight (ModuleCat.{w} R)).map φ) (𝟙_ (ModuleCat.{w} R)) n X _

/-- The inverse `Hₙ(X; M) ≅ Hₙ(X; R) ⊗ M` of the universal coefficient isomorphism for flat
coefficients is natural in the module. -/
@[reassoc]
theorem singularHomologyTensorRightIso_inv_app_naturality {M N : ModuleCat.{w} R}
    [Module.Flat R M] [Module.Flat R N] (φ : M ⟶ N) (n : ℕ) (X : TopCat.{w}) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).map φ).app X ≫
        (singularHomologyTensorRightIso N n).inv.app X =
      (singularHomologyTensorRightIso M n).inv.app X ≫
        ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X ◁ φ := by
  rw [← Iso.app_inv, ← Iso.app_inv, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
    Iso.app_hom, Iso.app_hom, singularHomologyTensorRightIso_hom_app_naturality]

end ModuleCat
