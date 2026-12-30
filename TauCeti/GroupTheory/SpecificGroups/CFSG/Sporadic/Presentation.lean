/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.BabyMonster
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.One
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Three
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Two
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyFour
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyThree
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyTwo
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HaradaNorton
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Held
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.HigmanSims
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Four
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One.Presentation.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Three
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.Two
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Lyons
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Presentation
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyThree
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.McLaughlin
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Monster
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.ONan
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Rudvalis
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Suzuki
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Thompson

/-!
# Presentations of the sporadic groups

This file assembles the twenty-six independently transcribed sporadic-group presentations into the
total function `TauCeti.SporadicName.presentation`. Each branch is the explicit, cited
`TauCeti.GroupPresentation` defined in its group-specific module. The theorem
`TauCeti.presentation_matchesMetadata` combines the individual relator-count checks, while
`TauCeti.SporadicName.Group` is the concrete group defined by the
selected presentation.

The mathematical and bibliographic sources for each presentation are recorded in the corresponding
imported module.

## Main definitions

* `TauCeti.SporadicName.presentation`: the complete presentation attached to a sporadic name.
* `TauCeti.SporadicName.Group`: the group defined by that presentation.

## Main results

* `TauCeti.presentation_matchesMetadata`: every selected presentation has the stated
  number of relators.
-/

public section

namespace TauCeti

/-- The explicit, cited finite presentation attached to each sporadic-group name. -/
@[simp]
def SporadicName.presentation : SporadicName → GroupPresentation
  | .M11 => Sporadic.m11Presentation
  | .M12 => Sporadic.m12Presentation
  | .M22 => Sporadic.m22Presentation
  | .M23 => Sporadic.m23Presentation
  | .M24 => Sporadic.m24Presentation
  | .J1 => Sporadic.j1Presentation
  | .J2 => Sporadic.j2Presentation
  | .J3 => Sporadic.j3Presentation
  | .J4 => Sporadic.j4Presentation
  | .HS => Sporadic.hsPresentation
  | .McL => Sporadic.mclPresentation
  | .He => Sporadic.hePresentation
  | .Ru => Sporadic.ruPresentation
  | .Suz => Sporadic.suzPresentation
  | .ONan => Sporadic.onanPresentation
  | .Co1 => Sporadic.co1Presentation
  | .Co2 => Sporadic.co2Presentation
  | .Co3 => Sporadic.co3Presentation
  | .Fi22 => Sporadic.fi22Presentation
  | .Fi23 => Sporadic.fi23Presentation
  | .Fi24Prime => Sporadic.fi24PrimePresentation
  | .HN => Sporadic.hnPresentation
  | .Ly => Sporadic.Lyons.presentation
  | .Th => Sporadic.Thompson.presentation
  | .B => Sporadic.BabyMonster.presentation
  | .M => Sporadic.Monster.presentation

/-- The presentation selected for the first Janko group is the transcribed ATLAS presentation. -/
@[simp]
theorem SporadicName.presentation_J1 : SporadicName.J1.presentation = Sporadic.j1Presentation :=
  (rfl)

/-- The selected Higman--Sims presentation is the transcribed ATLAS presentation `HSG1-P1`. -/
@[simp]
theorem SporadicName.presentation_HS : SporadicName.HS.presentation = Sporadic.hsPresentation := by
  rfl

/-- Every sporadic presentation has the relator count stated in its metadata.

This is deliberately not `@[simp]`: `GroupPresentation.matchesMetadata_iff` is itself a `simp`
lemma, so the left-hand side `s.presentation.matchesMetadata` simplifies to the count
equation and is not in simp normal form, which the `simpNF` linter rejects. Apply the theorem
directly, or pass it to `simp` as an argument. -/
theorem presentation_matchesMetadata (s : SporadicName) :
    s.presentation.matchesMetadata := by
  cases s with
  | M11 => exact Sporadic.m11Presentation_matchesMetadata
  | M12 => exact Sporadic.m12Presentation_matchesMetadata
  | M22 => exact Sporadic.m22Presentation_matchesMetadata
  | M23 => exact Sporadic.m23Presentation_matchesMetadata
  | M24 => exact Sporadic.m24Presentation_matchesMetadata
  | J1 => exact Sporadic.j1Presentation_matchesMetadata
  | J2 => exact Sporadic.j2Presentation_matchesMetadata
  | J3 => exact Sporadic.j3Presentation_matchesMetadata
  | J4 => exact Sporadic.j4Presentation_matchesMetadata
  | HS => exact Sporadic.hsPresentation_matchesMetadata
  | McL => exact Sporadic.mclPresentation_matchesMetadata
  | He => exact Sporadic.hePresentation_matchesMetadata
  | Ru => exact Sporadic.ruPresentation_matchesMetadata
  | Suz => exact Sporadic.suzPresentation_matchesMetadata
  | ONan => exact Sporadic.onanPresentation_matchesMetadata
  | Co1 => exact Sporadic.co1Presentation_matchesMetadata
  | Co2 => exact Sporadic.co2Presentation_matchesMetadata
  | Co3 => exact Sporadic.co3Presentation_matchesMetadata
  | Fi22 => exact Sporadic.fi22Presentation_matchesMetadata
  | Fi23 => exact Sporadic.fi23Presentation_matchesMetadata
  | Fi24Prime => exact Sporadic.fi24PrimePresentation_matchesMetadata
  | HN => exact Sporadic.hnPresentation_matchesMetadata
  | Ly => exact Sporadic.Lyons.matchesMetadata_presentation
  | Th => exact Sporadic.Thompson.matchesMetadata_presentation
  | B => exact Sporadic.BabyMonster.matchesMetadata_presentation
  | M => exact Sporadic.Monster.presentation_matchesMetadata

/-- The presentation selected for `M₁₁` is the transcribed presentation
`TauCeti.Sporadic.m11Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_M11 : SporadicName.M11.presentation = Sporadic.m11Presentation :=
  (rfl)

/-- The presentation selected for `Suz` is the transcribed presentation
`TauCeti.Sporadic.suzPresentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Suz : SporadicName.Suz.presentation = Sporadic.suzPresentation :=
  (rfl)

/-- The presentation selected for `M₁₂` is the transcribed presentation
`TauCeti.Sporadic.m12Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_M12 : SporadicName.M12.presentation = Sporadic.m12Presentation :=
  (rfl)

/-- The presentation selected for `M₂₂` is the transcribed Conder–Havas–Ramsay presentation
`TauCeti.Sporadic.m22Presentation`. -/
@[simp]
theorem SporadicName.presentation_M22 : SporadicName.M22.presentation = Sporadic.m22Presentation :=
  (rfl)

/-- The presentation selected for `M₂₃` is the transcribed ATLAS presentation
`TauCeti.Sporadic.m23Presentation`. -/
@[simp]
theorem SporadicName.presentation_M23 : SporadicName.M23.presentation = Sporadic.m23Presentation :=
  (rfl)

/-- The presentation selected for `Fi₂₂` is the transcribed ATLAS presentation
`TauCeti.Sporadic.fi22Presentation`. The body of `TauCeti.SporadicName.presentation` is not
exposed to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Fi22 :
    SporadicName.Fi22.presentation = Sporadic.fi22Presentation :=
  (rfl)

/-- The sporadic group concretely defined by its selected finite presentation. -/
abbrev SporadicName.Group (s : SporadicName) : Type := s.presentation.Group

/-- The presentation selected for `M₂₄` is the transcribed ATLAS presentation
`TauCeti.Sporadic.m24Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_M24 : SporadicName.M24.presentation = Sporadic.m24Presentation :=
  (rfl)

/-- The presentation selected for `Ru` is Soicher's transcribed presentation
`TauCeti.Sporadic.ruPresentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Ru : SporadicName.Ru.presentation = Sporadic.ruPresentation :=
  (rfl)

/-- The presentation selected for `Co₁` is the transcribed Praeger–Soicher presentation
`TauCeti.Sporadic.co1Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Co1 : SporadicName.Co1.presentation = Sporadic.co1Presentation :=
  (rfl)

/-- The presentation selected for `Co₂` is the transcribed ATLAS presentation
`TauCeti.Sporadic.co2Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Co2 : SporadicName.Co2.presentation = Sporadic.co2Presentation :=
  (rfl)

/-- The presentation selected for `McL` is the transcribed ATLAS presentation
`TauCeti.Sporadic.mclPresentation`. -/
@[simp]
theorem SporadicName.presentation_McL : SporadicName.McL.presentation = Sporadic.mclPresentation :=
  (rfl)

/-- The presentation selected for `Co₃` is Djoković's transcribed presentation
`TauCeti.Sporadic.co3Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Co3 : SporadicName.Co3.presentation = Sporadic.co3Presentation :=
  (rfl)

/-- The presentation selected for `J₂` is Stoytchev's transcribed presentation
`TauCeti.Sporadic.j2Presentation`. -/
@[simp]
theorem SporadicName.presentation_J2 : SporadicName.J2.presentation = Sporadic.j2Presentation :=
  (rfl)

/-- The presentation selected for `He` is the transcribed ATLAS presentation
`TauCeti.Sporadic.hePresentation`. -/
@[simp]
theorem SporadicName.presentation_He : SporadicName.He.presentation = Sporadic.hePresentation :=
  (rfl)

/-- The presentation selected for `J₃` is the transcribed ATLAS presentation
`TauCeti.Sporadic.j3Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_J3 : SporadicName.J3.presentation = Sporadic.j3Presentation :=
  (rfl)

/-- The presentation selected for `J₄` is the transcribed ATLAS presentation
`TauCeti.Sporadic.j4Presentation`. The body of `TauCeti.SporadicName.presentation` is not exposed
to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_J4 : SporadicName.J4.presentation = Sporadic.j4Presentation :=
  (rfl)

/-- The presentation selected for `Th` is the transcribed Havas–Soicher–Wilson presentation
`TauCeti.Sporadic.Thompson.presentation`. The body of `TauCeti.SporadicName.presentation` is not
exposed to importing modules, so this equation is how they reach it. -/
@[simp]
theorem SporadicName.presentation_Th :
    SporadicName.Th.presentation = Sporadic.Thompson.presentation :=
  (rfl)

end TauCeti
