/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Pullback of exterior generators on scheme opens

On wedges of sections the pullback comparison acts by pulling back each factor.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On exterior generators the comparison pulls back each section by the adjunction unit. -/
@[simp↓] lemma pullbackExteriorPowerComparison_app_pullbackSections_mk {X U : Scheme.{u}}
    (j : U ⟶ X) (M : X.Modules) (W : X.Opens)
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
  simp only [Function.comp_def]
  conv_rhs => arg 3; ext i; rw [Scheme.Hom.pullbackSections_apply]
  exact h

end AlgebraicGeometry.Scheme.Modules
