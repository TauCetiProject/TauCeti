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

For morphisms of schemes `f : X ⟶ S` and `g : S ⟶ T`, the differentials of `X` over `T` map to
the differentials of `X` over `S`, by sending `da` to `da`. The map `Ω_{X/T} ⟶ Ω_{X/S}` is an
epimorphism, and a morphism `Ω_{X/T} ⟶ M` factors through it exactly when it kills `d(f^* b)` for
all local functions `b` on `S`. This is the right exactness of the cotangent sequence
`f^* Ω_{S/T} ⟶ Ω_{X/T} ⟶ Ω_{X/S} ⟶ 0` ([Stacks, Tag 01UX]), stated without the pullback of
`Ω_{S/T}`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsOfComp`: the epimorphism `Ω_{X/T} ⟶ Ω_{X/S}`.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsOfCompDesc`: the factorization of a morphism
  that kills the differentials of functions on `S`.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ T)

/-- The map `Ω_{X/T} ⟶ Ω_{X/S}` for morphisms `f : X ⟶ S` and `g : S ⟶ T`, which sends `da` to
`da`. -/
noncomputable def relativeDifferentialsOfComp :
    (f ≫ g).relativeDifferentials ⟶ f.relativeDifferentials :=
  ((f ≫ g).relativeDifferentialsHomEquiv _).symm <|
    (f ≫ g).derivationMk f.universalDerivation.d f.universalDerivation.d_mul
      f.universalDerivation.d_map fun V a ↦ by
        have h : (f ≫ g).app V a = f.app (g ⁻¹ᵁ V) (g.app V a) := by
          rw [Scheme.Hom.comp_app]
          exact CommRingCat.comp_apply (g.app V) (f.app (g ⁻¹ᵁ V)) a
        exact (congrArg f.universalDerivation.d h).trans
          (f.universalDerivation.d_hom_app (g ⁻¹ᵁ V) (g.app V a))

/-- The map `Ω_{X/T} ⟶ Ω_{X/S}` sends the differential of a local function to its differential. -/
@[simp↓]
lemma relativeDifferentialsOfComp_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (f.relativeDifferentialsOfComp g).val.app U ((f ≫ g).universalDerivation.d a) =
      f.universalDerivation.d a := by
  unfold relativeDifferentialsOfComp
  exact ((f ≫ g).relativeDifferentialsHomEquiv_symm_app_d _ a).trans
    ((f ≫ g).derivationMk_d f.universalDerivation.d f.universalDerivation.d_mul
      f.universalDerivation.d_map _ a)

/-- The map `Ω_{X/T} ⟶ Ω_{X/S}` is an epimorphism. -/
instance epi_relativeDifferentialsOfComp : Epi (f.relativeDifferentialsOfComp g) where
  left_cancellation φ ψ h := f.relativeDifferentials_hom_ext fun U a ↦ by
    rw [← f.relativeDifferentialsOfComp_app_d g a, ← Scheme.Modules.Hom.comp_val_app_apply, h,
      Scheme.Modules.Hom.comp_val_app_apply]

section Desc

variable {f g} {M : X.Modules} (φ : (f ≫ g).relativeDifferentials ⟶ M)
  (hφ : ∀ (V : S.Opens) (b : Γ(S, V)),
    φ.val.app (op (f ⁻¹ᵁ V)) ((f ≫ g).universalDerivation.d (f.app V b)) = 0)

/-- A morphism `Ω_{X/T} ⟶ M` that kills the differentials of all functions pulled back from `S`
induces a morphism `Ω_{X/S} ⟶ M`. -/
noncomputable def relativeDifferentialsOfCompDesc : f.relativeDifferentials ⟶ M :=
  (f.relativeDifferentialsHomEquiv M).symm <|
    let D := (f ≫ g).relativeDifferentialsHomEquiv M φ
    f.derivationMk D.d D.d_mul D.d_map fun V b ↦ by simpa [D] using hφ V b

/-- The induced morphism `Ω_{X/S} ⟶ M` agrees with the given one on differentials. -/
@[simp↓]
lemma relativeDifferentialsOfCompDesc_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsOfCompDesc φ hφ).val.app U (f.universalDerivation.d a) =
      φ.val.app U ((f ≫ g).universalDerivation.d a) := by
  let D := (f ≫ g).relativeDifferentialsHomEquiv M φ
  exact (f.relativeDifferentialsHomEquiv_symm_app_d _ a).trans <|
    (f.derivationMk_d D.d D.d_mul D.d_map _ a).trans (by simp [D])

/-- The induced morphism `Ω_{X/S} ⟶ M` composes with `Ω_{X/T} ⟶ Ω_{X/S}` to the given one. By
`epi_relativeDifferentialsOfComp` it is the only one. -/
@[reassoc (attr := simp)]
lemma relativeDifferentialsOfComp_comp_desc :
    f.relativeDifferentialsOfComp g ≫ relativeDifferentialsOfCompDesc φ hφ = φ :=
  (f ≫ g).relativeDifferentials_hom_ext fun U a ↦ by
    rw [Scheme.Modules.Hom.comp_val_app_apply, relativeDifferentialsOfComp_app_d,
      relativeDifferentialsOfCompDesc_app_d]

end Desc

end AlgebraicGeometry.Scheme.Hom
