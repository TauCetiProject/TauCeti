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

The component at `M` of the pullback comparison `j^* (⋀ⁿ M) ⟶ ⋀ⁿ (j^* M)` is an isomorphism
(`AlgebraicGeometry.Scheme.Modules.pullbackExteriorPowerIso`). On wedges of sections the pullback
comparison acts by pulling back each factor, also when the pullback is restricted to a smaller open
of the source
(`AlgebraicGeometry.Scheme.Modules.pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk`).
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

/-- The canonical isomorphism `j^* (⋀ⁿ M) ≅ ⋀ⁿ (j^* M)` of `𝒪_Y`-modules, the component at `M` of
`pullbackExteriorPowerComparison`. The component itself has as source and target the values of the
composite functors `SheafOfModules.exteriorPower X.sheaf n ⋙ pullback j` and
`pullback j ⋙ SheafOfModules.exteriorPower Y.sheaf n`, on which instance search does not find
quasicoherence; this isomorphism is stated between the values of `pullback j` and `exteriorPower n`
in turn. -/
noncomputable def pullbackExteriorPowerIso {X Y : Scheme.{u}} (M : X.Modules) (n : ℕ) (j : Y ⟶ X) :
    (pullback j).obj ((exteriorPower n).obj M) ≅ (exteriorPower n).obj ((pullback j).obj M) :=
  @asIso _ _ _ _ ((pullbackExteriorPowerComparison j n).app M)
    (isIso_pullbackExteriorPowerComparison_app j n M)

@[simp]
theorem pullbackExteriorPowerIso_hom {X Y : Scheme.{u}} (M : X.Modules) (n : ℕ) (j : Y ⟶ X) :
    (M.pullbackExteriorPowerIso n j).hom = (pullbackExteriorPowerComparison j n).app M :=
  (rfl)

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
