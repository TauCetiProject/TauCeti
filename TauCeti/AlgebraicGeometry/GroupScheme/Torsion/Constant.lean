/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Discrete

/-!
# Morphisms from constant group schemes to torsion

For a commutative group scheme `G` over `S`, a homomorphism `A →* G(S)` killed by an
integer `n` induces a group-scheme morphism `A_S ⟶ G[n]`. Its values on constant sections
are the prescribed torsion sections. It is an isomorphism exactly when those sections split
`G[n]`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : CommGrp (Over S)} {n : ℤ}
variable {A : Type*} [Group A] [Small.{u} A]

/-- The morphism `A_S ⟶ G[n]` induced by a homomorphism of sections killed by `n`. -/
noncomputable def torsionHom (φ : A →* (𝟙_ (Over S) ⟶ G.X))
    (hφ : ∀ a, φ a ^ n = 1) :
    TauCeti.AlgebraicGeometry.sigmaConstOver (S := S) A ⟶ (torsion G n).X :=
  (isSplitBy_sigmaConstOverSection S A).desc (torsionSections G n _ φ hφ)

/-- The morphism induced by a homomorphism of torsion sections preserves the group law. -/
instance isMonHom_torsionHom (φ : A →* (𝟙_ (Over S) ⟶ G.X))
    (hφ : ∀ a, φ a ^ n = 1) : IsMonHom (torsionHom φ hφ) :=
  (isSplitBy_sigmaConstOverSection S A).isMonHom_desc _

/-- The induced morphism sends each constant section to its prescribed torsion section. -/
@[reassoc (attr := simp)]
theorem sigmaConstOverSection_torsionHom (φ : A →* (𝟙_ (Over S) ⟶ G.X))
    (hφ : ∀ a, φ a ^ n = 1) (a : A) :
    sigmaConstOverSection S A a ≫ torsionHom φ hφ = torsionSections G n _ φ hφ a :=
  (isSplitBy_sigmaConstOverSection S A).comp_desc _ a

/-- The induced morphism is an isomorphism exactly when its torsion sections split `G[n]`. -/
theorem isIso_torsionHom_iff (φ : A →* (𝟙_ (Over S) ⟶ G.X))
    (hφ : ∀ a, φ a ^ n = 1) :
    IsIso (torsionHom φ hφ) ↔ IsSplitBy (torsionSections G n _ φ hφ) :=
  (isSplitBy_sigmaConstOverSection S A).isIso_desc_iff _

end TauCeti.GroupScheme
