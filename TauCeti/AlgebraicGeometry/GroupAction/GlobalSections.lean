/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Quotient.Affine

/-!
# Equivariance of the canonical map to the spectrum of global sections

Let a group `G` act on a scheme `X` by automorphisms, `σ : G →* Aut X`. Then `G` acts on the
ring of global sections `Γ(X, ⊤)` by pullback along inverses
(`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`), and therefore by automorphisms on
`Spec Γ(X, ⊤)` (`TauCeti.AffineInvariantQuotient.specAction`). This file proves that the
canonical morphism `X ⟶ Spec Γ(X, ⊤)` is `G`-equivariant for these two actions
(`AlgebraicGeometry.Scheme.toSpecΓ_equivariant`).
-/

public section

open CategoryTheory TauCeti.AffineInvariantQuotient

namespace AlgebraicGeometry

universe u v

/-- For a group acting on a scheme `X`, the canonical morphism `X ⟶ Spec Γ(X, ⊤)` is
`G`-equivariant for `σ` and the induced action `TauCeti.AffineInvariantQuotient.specAction` on
`Spec Γ(X, ⊤)`. -/
@[reassoc]
theorem Scheme.toSpecΓ_equivariant {X : Scheme.{u}} {G : Type v} [Group G]
    (σ : G →* Aut X) (g : G) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    (σ g).asIso.hom ≫ X.toSpecΓ =
      X.toSpecΓ ≫ (specAction Γ(X, ⊤) G g).asIso.hom := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  rw [Scheme.toSpecΓ_naturality, specAction_asIso_hom, specComap_def]
  congr 2
  ext a
  simp only [CommRingCat.hom_ofHom, MulSemiringAction.toRingHom_apply,
    Scheme.globalSectionsMulSemiringAction_smul_def, inv_inv]

end AlgebraicGeometry
