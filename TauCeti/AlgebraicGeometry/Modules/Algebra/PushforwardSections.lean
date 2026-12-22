/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Sections of the function algebra over an affine open

Let `f : Y ⟶ X` be an affine morphism of schemes and `U` an affine open of `X`. The base change
`Y ×_X Spec Γ(X, U)` of `f` along `Spec Γ(X, U) ⟶ X` is an affine scheme over `Spec Γ(X, U)`,
and its projection to `Y` is an open immersion onto `f⁻¹ U`. This file identifies the sections
of the function algebra `f_* 𝒪_Y` over `U`, that is the functions on `f⁻¹ U`, with the global
functions on this base change, as `Γ(X, U)`-modules
(`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`). The `Γ(X, U)`-algebra structure
of the global functions is the second projection on global sections
(`AlgebraicGeometry.Scheme.Hom.algebraMap_pullbackFromSpec`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1, for schemes affine over
  a base and their function algebras.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)

/-- The base change `Y ×_X Spec Γ(X, U)` of `f : Y ⟶ X` to an affine open `U` lies over
`Spec Γ(X, U)` through the second projection. -/
noncomputable instance overSpecPullbackFromSpec :
    (pullback f hU.fromSpec).Over (Spec Γ(X, U)) :=
  ⟨pullback.snd f hU.fromSpec⟩

/-- The structure morphism of `Y ×_X Spec Γ(X, U)` over `Spec Γ(X, U)` is the second
projection. -/
@[simp]
theorem pullback_fromSpec_over :
    pullback f hU.fromSpec ↘ Spec Γ(X, U) = pullback.snd f hU.fromSpec := (rfl)

/-- `AlgebraicGeometry.Scheme.Hom.overSpecPullbackFromSpec` at an affine open given as an element
of `X.affineOpens`, so that instance search finds it in families indexed by affine opens. -/
noncomputable instance overSpecPullbackFromSpecAffineOpens (U : X.affineOpens) :
    (pullback f U.property.fromSpec).Over (Spec Γ(X, U.val)) :=
  overSpecPullbackFromSpec f U.property

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` lands in `f⁻¹ U`. -/
theorem preimage_pullbackFst_fromSpec_eq_top :
    pullback.fst f hU.fromSpec ⁻¹ᵁ f ⁻¹ᵁ U = ⊤ := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
    hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` is an open immersion onto `f⁻¹ U`. -/
theorem opensRange_pullbackFst_fromSpec :
    (pullback.fst f hU.fromSpec).opensRange = f ⁻¹ᵁ U := by
  rw [Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec]

/-- Pullback along the projection `Y ×_X Spec Γ(X, U) ⟶ Y` identifies the functions on `f⁻¹ U`
with the global functions on `Y ×_X Spec Γ(X, U)`. -/
instance isIso_pullbackFst_fromSpec_appLE :
    IsIso ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (preimage_pullbackFst_fromSpec_eq_top f hU).ge) := by
  rw [Scheme.Hom.appLE]
  have := (pullback.fst f hU.fromSpec).isIso_app (f ⁻¹ᵁ U)
    (opensRange_pullbackFst_fromSpec f hU).ge
  have := homOfLE_isIso_of_eq (preimage_pullbackFst_fromSpec_eq_top f hU).ge
    (preimage_pullbackFst_fromSpec_eq_top f hU).symm
  infer_instance

/-- On sections over `U`, the projection `Y ×_X Spec Γ(X, U) ⟶ Y` composed with `f` is the
canonical map `Γ(X, U) ≅ Γ(Spec Γ(X, U), ⊤)` followed by the second projection. -/
private theorem app_pullbackFst_appLE :
    f.app U ≫ (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (pullback.snd f hU.fromSpec).appTop := by
  refine (Scheme.Hom.comp_appLE _ _ _ _ _).symm.trans ?_
  -- replace `pullback.fst ≫ f` by `pullback.snd ≫ fromSpec`; the inclusion proof is carried along
  simp only [pullback.condition]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤ hU.fromSpec_preimage_self.ge le_top,
    hU.fromSpec_appLE_self]
  simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.preimage_top]

variable [IsAffineHom f]

/-- The `Γ(X, U)`-algebra structure of `Γ(Y ×_X Spec Γ(X, U), ⊤)` is the second projection on
global sections. -/
theorem algebraMap_pullbackFromSpec (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r =
      (pullback.snd f hU.fromSpec).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r) := by
  have h : (pullback f hU.fromSpec).isoSpec.inv ≫ pullback.snd f hU.fromSpec =
      Spec.map ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ (pullback.snd f hU.fromSpec).appTop) := by
    rw [← IsAffineOpen.fromSpec_top, IsAffineOpen.fromSpec_comp_eq_SpecMap]
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.preimage_top]
  -- Mathlib defines the algebra structure of the global sections of an affine scheme over
  -- `Spec R` as the preimage under `Spec` of its structure morphism.
  have h' : algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) =
      (Spec.fullyFaithful.preimage
        ((pullback f hU.fromSpec).isoSpec.inv ≫ pullback.snd f hU.fromSpec)).unop.hom :=
    rfl
  rw [h', h, Spec.map_injective (Spec.map_preimage_unop _), CommRingCat.comp_apply]

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` carries `f^♯ r` to `r`, for `r ∈ Γ(X, U)`. -/
private theorem pullbackFst_appLE_app (r : Γ(X, U)) :
    (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge (f.app U r) =
      algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r := by
  rw [algebraMap_pullbackFromSpec, ← CommRingCat.comp_apply, app_pullbackFst_appLE,
    CommRingCat.comp_apply]

/-- **Sections of the function algebra over an affine open.** For an affine morphism `f : Y ⟶ X`
and an affine open `U` of `X`, the sections of `f_* 𝒪_Y` over `U`, that is the functions on
`f⁻¹ U`, are the global functions on the base change `Y ×_X Spec Γ(X, U)`, as `Γ(X, U)`-modules.
The map is pullback along the projection, an open immersion onto `f⁻¹ U`. -/
noncomputable def pushforwardSectionsLinearEquiv :
    Γ(f.pushforwardStructureAlgebra.X, U) ≃ₗ[Γ(X, U)] Γ(pullback f hU.fromSpec, ⊤) :=
  LinearEquiv.ofBijective (M := Γ(f.pushforwardStructureAlgebra.X, U))
    { toFun s := (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge s
      map_add' := map_add _
      map_smul' r s := by
        have key := map_mul ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
          (preimage_pullbackFst_fromSpec_eq_top f hU).ge).hom (f.app U r) s
        rw [pullbackFst_appLE_app, ← Algebra.smul_def] at key
        -- `r` acts on `Γ(f_* 𝒪_Y, U) = Γ(Y, f⁻¹ U)` by multiplication with `f^♯ r`
        exact key }
    (ConcreteCategory.bijective_of_isIso ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (preimage_pullbackFst_fromSpec_eq_top f hU).ge))

/-- `AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv` is pullback of functions along the
projection `Y ×_X Spec Γ(X, U) ⟶ Y`. -/
@[simp]
theorem pushforwardSectionsLinearEquiv_apply (s : Γ(f.pushforwardStructureAlgebra.X, U)) :
    f.pushforwardSectionsLinearEquiv hU s = (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (preimage_pullbackFst_fromSpec_eq_top f hU).ge s := (rfl)

end AlgebraicGeometry.Scheme.Hom
