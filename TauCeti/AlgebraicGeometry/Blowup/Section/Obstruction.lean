/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Sections through blowups after base change

`Scheme.IdealSheafData.section_pullback_map_not_mem_range_of_not_isEffectiveCartier`
rules out extending a base-changed section of a map through a nontrivial blowup.
It uses `Over.pullback_map_injective_of_isSchemeTheoreticallyDominant` and
`Scheme.IdealSheafData.isSplitEpi_blowupToBase_iff`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- For a separated scheme `X` over `S`, consider the composite of `p` with the blowup
morphism. A section after schematically dense base change cannot extend over `S` if the
blowup centre is not effective Cartier. -/
theorem section_pullback_map_not_mem_range_of_not_isEffectiveCartier
    {η Y S : Scheme.{u}} {f : X ⟶ S} (j : η ⟶ S) [IsSeparated f]
    [IsSchemeTheoreticallyDominant (pullback.fst f j)] {p : Y ⟶ I.blowup}
    {s : (Over.pullback j).obj (Over.mk f) ⟶
      (Over.pullback j).obj (Over.mk (p ≫ I.blowupToBase ≫ f))}
    (hs : s ≫ (Over.pullback j).map
      (Over.homMk (p ≫ I.blowupToBase) (Category.assoc _ _ _) :
        Over.mk (p ≫ I.blowupToBase ≫ f) ⟶ Over.mk f) = 𝟙 _) (hI : ¬ I.IsEffectiveCartier) :
    s ∉ Set.range ((Over.pullback j).map : (Over.mk f ⟶ Over.mk (p ≫ I.blowupToBase ≫ f)) → _) := by
  rintro ⟨g, rfl⟩
  have hd : IsSchemeTheoreticallyDominant (pullback.fst (Over.mk f).hom j) := by
    simpa only [Over.mk_hom] using
      (inferInstance : IsSchemeTheoreticallyDominant (pullback.fst f j))
  have hf : IsSeparated (Over.mk f).hom := by
    simpa only [Over.mk_hom] using (inferInstance : IsSeparated f)
  have he : g ≫ (Over.homMk (p ≫ I.blowupToBase) (Category.assoc _ _ _) :
      Over.mk (p ≫ I.blowupToBase ≫ f) ⟶ Over.mk f) = 𝟙 _ := by
    apply Over.pullback_map_injective_of_isSchemeTheoreticallyDominant j
    rw [(Over.pullback j).map_comp, (Over.pullback j).map_id]
    exact hs
  apply hI (I.isSplitEpi_blowupToBase_iff.mp (IsSplitEpi.mk' ⟨g.left ≫ p, ?_⟩))
  simpa only [Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_left, Category.assoc] using
    congrArg Over.Hom.left he

end AlgebraicGeometry.Scheme.IdealSheafData
