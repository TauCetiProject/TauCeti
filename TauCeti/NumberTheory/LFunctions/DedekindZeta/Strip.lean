/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Confinement of the zeros of Dedekind zeta

For a nonnegative threshold, reflection in the open strip converts an upper bound on real
parts into a matching lower bound. In the reverse direction, nonvanishing for real part at
least one takes care of the rest of the half-plane. The pole has negative order even though
the continuation has value zero there.

## References

The reflection and strip statements adapt `DirichletCharacter.meromorphicOrderAt_LFunction_one_sub`
and `DirichletCharacter.zeroFreeRightOf_LFunction_iff` in
`TauCeti/NumberTheory/DirichletCharacter/LFunction/ZeroReflection.lean`. These follow
`Claim.prim_reflect` and `Claim.strip` in
`Development/AutomorphicArithmetic/CharacterBoxes/ClaimStrip.lean` of
https://github.com/leanprover-community/riemann-hypothesis.
-/

public section

open Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- For a nonnegative threshold, a zero-free right half-plane confines every zero in the open
strip to the symmetric closed strip. Conversely, confinement excludes zeros to the right
of the threshold, using nonvanishing for real part at least one. -/
theorem zeroFreeRightOf_dedekindZetaC_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    ZeroFreeRightOf σ (dedekindZetaC K) ↔
      ∀ s : ℂ, s.re ∈ Ioo (0 : ℝ) 1 → dedekindZetaC K s = 0 → 1 - σ ≤ s.re ∧ s.re ≤ σ := by
  rw [zeroFreeRightOf_iff_of_reflection hσ]
  · refine forall₂_congr fun s hs ↦ ?_
    rw [meromorphicOrderAt_dedekindZetaC_pos_iff, and_iff_left (show s ≠ 1 from
      fun h ↦ by simp [h] at hs)]
  · intro s hs hp
    exact ⟨1 - s, by simp, by rwa [meromorphicOrderAt_dedekindZetaC_one_sub K hs.1 hs.2]⟩
  · intro s hs
    refine le_of_not_gt fun hp ↦ ?_
    obtain ⟨hz, h1⟩ := (meromorphicOrderAt_dedekindZetaC_pos_iff K).mp hp
    exact dedekindZetaC_ne_zero_of_one_le_re K hs h1 hz

end TauCeti.LFunctions
