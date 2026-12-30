/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Envelope
public import TauCeti.Analysis.Convex.Sequence.SlopeData.Basic
import TauCeti.Analysis.Convex.Sequence.Order

/-!
# Slope presentations of lower convex envelopes

The indices of finite input heights determine which kind of slope data to extract.
A finite nonempty set gives a finite presentation. An infinite set gives a half-line
presentation precisely when the input has an affine lower bound. Neither the empty
sequence of points nor an inadmissible input admits an anchor for its envelope.

The round trips for `FiniteSlopeData.ofIsConvexSeq` and `InfiniteSlopeData.ofIsConvexSeq`
apply to the envelope itself. They recover the polygon even when some input heights
lie strictly above it.
-/

public section

namespace TauCeti

variable {a : ℕ → WithTop ℝ}

/-- The envelope has a unique finite presentation exactly for a nonempty finite set of
input points. A single point gives a presentation of length zero. -/
theorem FiniteSlopeData.existsUnique_heights_eq_lowerConvexEnvelope_iff :
    (∃! d : FiniteSlopeData ℝ, d.heights = lowerConvexEnvelope a) ↔
      {n | a n ≠ ⊤}.Nonempty ∧ {n | a n ≠ ⊤}.Finite := by
  rw [heights_injective.existsUnique_iff_exists, exists_heights_eq_iff]
  constructor
  · rintro ⟨_, ⟨n, hn⟩, hfin⟩
    have ha := isAdmissible_of_lowerConvexEnvelope_ne_top hn
    obtain ⟨i, _, _, _, hi, _⟩ := (lowerConvexEnvelope_ne_top_iff ha).mp hn
    exact ⟨⟨i, hi⟩, hfin.subset (setOf_ne_top_subset_of_le (lowerConvexEnvelope_le ha))⟩
  · rintro ⟨hne, hfin⟩
    have ha := isAdmissible_of_finite_setOf_ne_top hfin
    exact ⟨isConvexSeq_lowerConvexEnvelope a,
      hne.mono (setOf_ne_top_subset_of_le (lowerConvexEnvelope_le ha)),
      finite_setOf_lowerConvexEnvelope_ne_top hfin⟩

/-- A half-line presentation exists uniquely exactly for admissible inputs with
infinitely many finite heights. -/
theorem InfiniteSlopeData.existsUnique_heights_eq_lowerConvexEnvelope_iff :
    (∃! d : InfiniteSlopeData ℝ, d.heights = lowerConvexEnvelope a) ↔
      IsAdmissible a ∧ {n | a n ≠ ⊤}.Infinite := by
  rw [heights_injective.existsUnique_iff_exists, exists_heights_eq_iff]
  constructor
  · rintro ⟨_, hinf⟩
    obtain ⟨n, hn⟩ := hinf.nonempty
    exact ⟨isAdmissible_of_lowerConvexEnvelope_ne_top hn,
      fun hfin => hinf (finite_setOf_lowerConvexEnvelope_ne_top hfin)⟩
  · rintro ⟨ha, hinf⟩
    exact ⟨isConvexSeq_lowerConvexEnvelope a,
      hinf.mono (setOf_ne_top_subset_of_le (lowerConvexEnvelope_le ha))⟩

end TauCeti
