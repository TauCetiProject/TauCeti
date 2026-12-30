/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Quotient.Affine

/-!
# The action of a group on the global sections of a scheme

Let a group `G` act on a scheme `X` by automorphisms, `σ : G →* Aut X`. Then `G` acts on the
ring of global sections `Γ(X, ⊤)` by pullback along inverses
(`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`), and therefore by automorphisms on
`Spec Γ(X, ⊤)` (`TauCeti.AffineInvariantQuotient.specAction`). This file proves that the
canonical morphism `X ⟶ Spec Γ(X, ⊤)` is `G`-equivariant for these two actions
(`AlgebraicGeometry.Scheme.toSpecΓ_equivariant`).

If `X` is a scheme over `Spec R`, and `G` also acts on the ring `R` in such a way that the structure
morphism is equivariant, the action on `Γ(X, ⊤)` is semilinear over `R`
(`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction_smul_algebraMap` and
`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction_smul_distrib_smul`).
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

section Semilinear

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {G : Type v} [Group G]
  [MulSemiringAction G R] {σ : G →* Aut X}

/-- If `G` acts on a scheme `X` over `Spec R` and on `R`, and the structure morphism is equivariant,
then the structure map from `R` to the global functions on `X` is equivariant. -/
theorem Scheme.globalSectionsMulSemiringAction_smul_algebraMap
    (hσ : ∀ g, (σ g).asIso.hom ≫ (X ↘ Spec (.of R)) =
      (X ↘ Spec (.of R)) ≫ (specAction R G g).asIso.hom) (g : G) (r : R) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    letI := X.algebraOfOver R ⊤
    g • algebraMap R Γ(X, ⊤) r = algebraMap R Γ(X, ⊤) (g • r) := by
  have h := hσ g⁻¹
  rw [specAction_asIso_hom, inv_inv, specComap_def] at h
  rw [Scheme.globalSectionsMulSemiringAction_smul_def,
    Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom,
    Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq h, MulSemiringAction.toRingHom_apply]

/-- If `G` acts on a scheme `X` over `Spec R` and on `R`, and the structure morphism is equivariant,
then the action of `G` on the global functions on `X` is semilinear over `R`. -/
theorem Scheme.globalSectionsMulSemiringAction_smul_distrib_smul
    (hσ : ∀ g, (σ g).asIso.hom ≫ (X ↘ Spec (.of R)) =
      (X ↘ Spec (.of R)) ≫ (specAction R G g).asIso.hom) (g : G) (r : R) (a : Γ(X, ⊤)) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    letI := X.algebraOfOver R ⊤
    g • (r • a) = (g • r) • (g • a) := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  let _ := X.algebraOfOver R ⊤
  rw [Algebra.smul_def, smul_mul', Scheme.globalSectionsMulSemiringAction_smul_algebraMap hσ,
    ← Algebra.smul_def]

end Semilinear

end AlgebraicGeometry
