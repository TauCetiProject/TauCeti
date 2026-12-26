/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# The Koszul complex of a morphism to the structure sheaf of a scheme

This file states the Koszul complex `⋯ ⟶ ⋀² M ⟶ M ⟶ 𝒪_X` of a morphism `φ : M ⟶ 𝒪_X` of modules on a
scheme `X` as a complex in the category `X.Modules`
(`AlgebraicGeometry.Scheme.Modules.koszulComplex`).
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- The Koszul complex `⋯ ⟶ ⋀² M ⟶ M ⟶ 𝒪_X` of a morphism `φ : M ⟶ 𝒪_X`, as a complex in
`X.Modules`. It is `SheafOfModules.koszulComplex φ`, whose terms are modules over `X.sheaf`: that
category is `X.Modules`, with unit object the structure sheaf, only after unfolding `Scheme.sheaf`.
Every lemma about `SheafOfModules.koszulComplex` applies to this reducible abbreviation. -/
noncomputable abbrev koszulComplex (φ : M ⟶ 𝟙_ X.Modules) : ChainComplex X.Modules ℕ :=
  SheafOfModules.koszulComplex (R := X.sheaf) φ

end AlgebraicGeometry.Scheme.Modules
