/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback of exterior generators on scheme opens

On wedges of sections the pullback comparison acts by pulling back each factor, also when the
pullback is restricted to a smaller open of the source
(`AlgebraicGeometry.Scheme.Modules.pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk`) and
when the comparison is followed by the exterior power of a morphism
(`AlgebraicGeometry.Scheme.Modules.pullbackExteriorPowerComparison_comp_map_app_pullbackSections_mk`).
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On exterior generators the comparison pulls back each section by the adjunction unit. -/
@[simp↓] lemma pullbackExteriorPowerComparison_app_pullbackSections_mk {X U : Scheme.{u}}
    (M : X.Modules) (j : U ⟶ X) (W : X.Opens)
    {p : ℕ} (m : Fin p → Γ(M, W)) :
    ((Scheme.Modules.pullbackExteriorPowerComparison j p).app M).app (j ⁻¹ᵁ W)
      (j.pullbackSections _ W (M.exteriorPowerSections W p (ModuleCat.exteriorPower.mk m))) =
    ((Scheme.Modules.pullback j).obj M).exteriorPowerSections (j ⁻¹ᵁ W) p
      (ModuleCat.exteriorPower.mk (j.pullbackSections M W ∘ m)) := by
  have h := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
    (Scheme.Modules.pullbackPushforwardAdjunction j) p M (op W) m
  rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at h
  -- The comparison uses the sheaf components at op W, definitionally the scheme sections.
  erw [Scheme.Modules.exteriorPowerSections_mk,
    Scheme.Modules.exteriorPowerSections_mk _ _ (j.pullbackSections M W ∘ m),
    Scheme.Hom.pullbackSections_apply]
  simp only [Function.comp_def, Scheme.Hom.pullbackSections_apply]
  exact h

/-- The comparison `j^* (⋀ᵖ M) ⟶ ⋀ᵖ (j^* M)` followed by `⋀ᵖ φ`, for `φ : j^* M ⟶ N`, sends the
pullback of the section of `⋀ᵖ M` given by a wedge of sections `mₖ` of `M` over `U` to the section
of `⋀ᵖ N` given by the wedge of the images under `φ` of the pullbacks of the `mₖ`. -/
lemma pullbackExteriorPowerComparison_comp_map_app_pullbackSections_mk {X Y : Scheme.{u}}
    {j : Y ⟶ X} {M : X.Modules} {N : Y.Modules} (φ : (Scheme.Modules.pullback j).obj M ⟶ N)
    (U : X.Opens) {p : ℕ} (m : Fin p → Γ(M, U)) :
    ((Scheme.Modules.pullbackExteriorPowerComparison j p).app M ≫
        (SheafOfModules.exteriorPower Y.sheaf p).map φ).app (j ⁻¹ᵁ U)
        (j.pullbackSections _ U (M.exteriorPowerSections U p (ModuleCat.exteriorPower.mk m))) =
      N.exteriorPowerSections (j ⁻¹ᵁ U) p
        (ModuleCat.exteriorPower.mk (φ.app (j ⁻¹ᵁ U) ∘ j.pullbackSections M U ∘ m)) :=
  -- A composite acts on sections by definition.
  (congrArg _ (pullbackExteriorPowerComparison_app_pullbackSections_mk M j U m)).trans
    (exteriorPower_map_app_exteriorPowerSections_mk _ φ _ _)

/-- For opens `U` of `X` and `V ≤ j⁻¹ U` of `Y`, the comparison `j^* (⋀ᵖ M) ⟶ ⋀ᵖ (j^* M)` sends the
pullback to `V` of the section of `⋀ᵖ M` given by a wedge of sections of `M` over `U` to the
section given by the wedge of their pullbacks. -/
lemma pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk {X Y : Scheme.{u}}
    (M : X.Modules) (j : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : V ≤ j ⁻¹ᵁ U) {p : ℕ}
    (m : Fin p → Γ(M, U)) :
    ((Scheme.Modules.pullbackExteriorPowerComparison j p).app M).app V
        (j.pullbackSectionsLE _ U V h
          (M.exteriorPowerSections U p (ModuleCat.exteriorPower.mk m))) =
      ((Scheme.Modules.pullback j).obj M).exteriorPowerSections V p
        (ModuleCat.exteriorPower.mk (j.pullbackSectionsLE M U V h ∘ m)) := by
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_apply j _ U V h _)).trans ?_
  refine (Hom.naturality_apply _ (homOfLE h) _).trans ?_
  refine (congrArg _ (pullbackExteriorPowerComparison_app_pullbackSections_mk M j U m)).trans ?_
  refine (exteriorPowerSections_restrict_mk _ (homOfLE h) p _).trans ?_
  exact congrArg _ (congrArg _
    (funext fun k ↦ (Scheme.Hom.pullbackSectionsLE_apply j M U V h (m k)).symm))

end AlgebraicGeometry.Scheme.Modules
