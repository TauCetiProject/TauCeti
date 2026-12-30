/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Relative differentials over a tower of schemes

For morphisms of schemes `f : X ⟶ S` and `g : S ⟶ T`, the canonical map
`AlgebraicGeometry.Scheme.Hom.relativeDifferentialsCompHom` (in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic`, by the same construction as the
two directions of the comparison isomorphism `relativeDifferentialsIsoOfDerivation`) sends `da` to
`da` from `Ω_{X/T}` to `Ω_{X/S}`. This file shows that it is an epimorphism and proves its
universal property: a morphism `Ω_{X/T} ⟶ M` that kills `d(f^* b)` for all local functions `b`
on `S` factors uniquely through it. The canonical map kills these differentials by
`relativeDifferentialsCompHom_app_d` and `Derivation'.d_hom_app`. This is the right exactness
of the cotangent sequence
`f^* Ω_{S/T} ⟶ Ω_{X/T} ⟶ Ω_{X/S} ⟶ 0` ([Stacks, Tag 01UX]), stated without the pullback of
`Ω_{S/T}`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.epi_relativeDifferentialsCompHom`: the map `Ω_{X/T} ⟶ Ω_{X/S}` is
  an epimorphism.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsCompHomDesc`: the factorization of a morphism
  that kills the differentials of functions on `S`.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ T)

/-- The map `Ω_{X/T} ⟶ Ω_{X/S}` is an epimorphism. -/
instance epi_relativeDifferentialsCompHom : Epi (f.relativeDifferentialsCompHom g) where
  left_cancellation φ ψ h := f.relativeDifferentials_hom_ext fun U a ↦ by
    rw [← f.relativeDifferentialsCompHom_app_d g a, ← Scheme.Modules.Hom.comp_val_app_apply, h,
      Scheme.Modules.Hom.comp_val_app_apply]

section Desc

variable {f g} {M : X.Modules} (φ : (f ≫ g).relativeDifferentials ⟶ M)
  (hφ : ∀ (V : S.Opens) (b : Γ(S, V)),
    φ.val.app (op (f ⁻¹ᵁ V)) ((f ≫ g).universalDerivation.d (f.app V b)) = 0)

/-- A morphism `Ω_{X/T} ⟶ M` that kills the differentials of all functions pulled back from `S`
induces a morphism `Ω_{X/S} ⟶ M`. -/
noncomputable def relativeDifferentialsCompHomDesc : f.relativeDifferentials ⟶ M :=
  f.relativeDifferentialsMapOfDerivation (f ≫ g) ((f ≫ g).relativeDifferentialsHomEquiv M φ)
    fun V b ↦ by simpa using hφ V b

/-- The induced morphism `Ω_{X/S} ⟶ M` agrees with the given one on differentials. -/
@[simp↓]
lemma relativeDifferentialsCompHomDesc_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsCompHomDesc φ hφ).val.app U (f.universalDerivation.d a) =
      φ.val.app U ((f ≫ g).universalDerivation.d a) := by
  unfold relativeDifferentialsCompHomDesc
  rw [relativeDifferentialsMapOfDerivation_app_d]
  simp

/-- The induced morphism `Ω_{X/S} ⟶ M` composes with `Ω_{X/T} ⟶ Ω_{X/S}` to the given one. By
`epi_relativeDifferentialsCompHom` it is the only one. -/
@[reassoc (attr := simp)]
lemma relativeDifferentialsCompHom_comp_desc :
    f.relativeDifferentialsCompHom g ≫ relativeDifferentialsCompHomDesc φ hφ = φ :=
  (f ≫ g).relativeDifferentials_hom_ext fun U a ↦ by
    rw [Scheme.Modules.Hom.comp_val_app_apply, relativeDifferentialsCompHom_app_d,
      relativeDifferentialsCompHomDesc_app_d]

end Desc

end AlgebraicGeometry.Scheme.Hom
