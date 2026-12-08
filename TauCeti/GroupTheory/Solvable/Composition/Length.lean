/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Solvable.Composition.Series
public import TauCeti.GroupTheory.CompositionSeries.JordanHolder

/-!
# Derived length and composition length

The derived length of a finite group is at most its composition length. The comparison uses
the bound for a supplied composition series and Jordan–Hölder's identification of its length.
Non-solvable groups have derived length zero, so the comparison needs no solvability hypothesis.
-/

public section

namespace TauCeti

/-- The derived length of a finite group is at most its composition length. This also holds
for non-solvable groups, whose derived length is the junk value zero. -/
theorem derivedLength_le_compositionLength (G : Type*) [Group G] [Finite G] :
    derivedLength G ≤ compositionLength G := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := G)
  simpa only [s.length_eq_compositionLength] using s.derivedLength_le_length

end TauCeti
