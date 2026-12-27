/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Base change of isofibrations

Isofibrations are stable under base change: in the strict pullback of functors `F : A ⥤ B` and
`G : C ⥤ B`, the projection to `A` is an isofibration if `G` is
(`TauCeti.StrictCategoricalPullback.isIsofibration_π₁`), and the projection to `C` is an
isofibration if `F` is (`TauCeti.StrictCategoricalPullback.isIsofibration_π₂`).

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156.
-/

public section

namespace TauCeti.StrictCategoricalPullback

open CategoryTheory

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B) (G : C ⥤ B)

/-- **Base change of isofibrations.** If `G` is an isofibration, then so is the projection of the
strict pullback of `F` and `G` to the source of `F`. -/
instance isIsofibration_π₁ [G.IsIsofibration] : (π₁ F G).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.fst) := by
    obtain ⟨c, ψ, _⟩ := Functor.IsIsofibration.exists_iso_lift G a.eq.symm (F.mapIso e)
    exact ⟨⟨R, c, (IsHomLift.domain_eq G (F.mapIso e).hom ψ.hom).symm⟩,
      mkIso e ψ (by
        have h := IsHomLift.fac' G (F.mapIso e).hom ψ.hom
        simp [h]),
      Functor.isHomLift_iff_map_eq.mpr (mkIso_hom_fst ..)⟩

/-- **Base change of isofibrations.** If `F` is an isofibration, then so is the projection of the
strict pullback of `F` and `G` to the source of `G`. -/
instance isIsofibration_π₂ [F.IsIsofibration] : (π₂ F G).IsIsofibration where
  exists_iso_lift' {a R} (e : R ≅ a.snd) := by
    obtain ⟨c, ψ, _⟩ := Functor.IsIsofibration.exists_iso_lift F a.eq (G.mapIso e)
    exact ⟨⟨c, R, IsHomLift.domain_eq F (G.mapIso e).hom ψ.hom⟩,
      mkIso ψ e (by
        have h := IsHomLift.fac' F (G.mapIso e).hom ψ.hom
        simp [h]),
      Functor.isHomLift_iff_map_eq.mpr (mkIso_hom_snd ..)⟩

end TauCeti.StrictCategoricalPullback
