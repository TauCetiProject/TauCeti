/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.CategoryTheory.Linear.Int

/-!
# Integral singular cohomology does not depend on the presentation of the `ℤ`-linear structure

Singular cohomology `Hⁿ(X; R, M)` with values in an abelian category `C` over a ring `k` takes the
`k`-linear structure of `C` as an instance argument. For `k = ℤ` that structure is unique
(`CategoryTheory.Linear.subsingletonInt`), but it can be presented in ways that are not
definitionally equal. For `C = ModuleCat ℤ` there are two: Mathlib's structure of a category of
modules, `ModuleCat.instLinear`, which results stated over an arbitrary commutative ring carry
when specialized to `ℤ` (slant, cross and cup products, the Künneth theorem), and the structure of
a preadditive category, `CategoryTheory.Linear.preadditiveIntLinear`, which instance search finds
for `ℤ` and which classes defined over `ℤ` carry (Euler and first Chern classes of vector
bundles). The two cohomology modules are canonically isomorphic
(`TopCat.singularCohomologyIntLinearIso`), through the identification `eqToHom` along the
uniqueness of the structure, and the isomorphism commutes with the maps induced by continuous maps
(`TopCat.singularCohomologyMap_comp_singularCohomologyIntLinearIso_hom`). This is how a class of
the second kind is fed to an operation of the first.

## Main definitions and results

* `TopCat.singularCohomologyIntLinearIso`: the isomorphism between the singular cohomology modules
  of a space for two `ℤ`-linear structures of `C`.
* `TopCat.singularCohomologyMap_comp_singularCohomologyIntLinearIso_hom`: its naturality in the
  space.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M : C}
  {L₁ L₂ : Linear ℤ C}

variable (L₁ L₂) in
/-- **Integral singular cohomology does not depend on the `ℤ`-linear structure**: for two
`ℤ`-linear structures `L₁` and `L₂` of `C`, which are equal since such a structure is unique, the
isomorphism `Hⁿ(X; R, M) ≅ Hⁿ(X; R, M)` from the cohomology computed with `L₁` to the cohomology
computed with `L₂`. -/
def singularCohomologyIntLinearIso (X : TopCat.{w}) (n : ℕ) :
    @TopCat.singularCohomology _ _ _ _ R ℤ _ L₁ M X n ≅
      @TopCat.singularCohomology _ _ _ _ R ℤ _ L₂ M X n :=
  eqToIso (congrArg (fun L : Linear ℤ C ↦ @TopCat.singularCohomology _ _ _ _ R ℤ _ L M X n)
    (Subsingleton.elim L₁ L₂))

variable (L₁ L₂) in
/-- The isomorphism `TopCat.singularCohomologyIntLinearIso` is the identification `eqToHom` of the
two cohomology modules along the uniqueness of the `ℤ`-linear structure. -/
lemma singularCohomologyIntLinearIso_hom (X : TopCat.{w}) (n : ℕ) :
    (singularCohomologyIntLinearIso L₁ L₂ X n (R := R) (M := M)).hom =
      eqToHom (congrArg (fun L : Linear ℤ C ↦ @TopCat.singularCohomology _ _ _ _ R ℤ _ L M X n)
        (Subsingleton.elim L₁ L₂)) :=
  (rfl)

variable (L₁ L₂) in
/-- **Naturality of `TopCat.singularCohomologyIntLinearIso`**: changing the `ℤ`-linear structure
commutes with the maps on singular cohomology induced by continuous maps. -/
@[reassoc]
lemma singularCohomologyMap_comp_singularCohomologyIntLinearIso_hom {X Y : TopCat.{w}}
    (f : X ⟶ Y) (n : ℕ) :
    @TopCat.singularCohomologyMap _ _ _ _ R ℤ _ L₁ M X Y f n ≫
        (singularCohomologyIntLinearIso L₁ L₂ X n).hom =
      (singularCohomologyIntLinearIso L₁ L₂ Y n).hom ≫
        @TopCat.singularCohomologyMap _ _ _ _ R ℤ _ L₂ M X Y f n :=
  singularCohomologyMap_comp_eqToHom R M L₁ L₂ (Subsingleton.elim L₁ L₂) f n

end TopCat
