/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.Generic.Inequalities

/-!
# Finite CW type of a regular sublevel

A closed sublevel at a regular value of a smooth real function on a compact boundaryless
manifold has finite CW type. The theorem `TauCeti.exists_isMorse_isRegularValue_sublevel_eq`
supplies a Morse function with the same regular sublevel. Its finite CW model is built upwards
from an empty sublevel below the minimum.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {E H : Type*} {M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private theorem IsMorse.finiteCWType_regularSublevel {g : M → ℝ} (hg : IsMorse I g) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) g c) : FiniteCWType {x : M | g x ≤ c} := by
  obtain ⟨l, hl⟩ := (isCompact_range hg.contMDiff.continuous).bddBelow
  let a := min (l - 1) c
  have hal (x : M) : a < g x := by
    have hx : l ≤ g x := hl (mem_range_self x)
    linarith [min_le_left (l - 1) c]
  have ha : IsRegularValue I 𝓘(ℝ) g a :=
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hal x).ne' hx
  have : IsEmpty {x : M | g x ≤ a} := ⟨fun x ↦ (hal x).not_ge x.property⟩
  obtain ⟨W, _, _, _, _, ⟨e⟩, -⟩ := hg.exists_cwComplex_homotopyEquiv_sublevel
    (min_le_right (l - 1) c) (isClosed_Icc.preimage hg.contMDiff.continuous).isCompact ha hc
    PEmpty.{u + 1} Homeomorph.empty.toHomotopyEquiv
  exact (e.symm.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv).finiteCWType

/-- The closed sublevel of a smooth real function on a compact boundaryless manifold, at any
regular value, has finite CW type. -/
theorem FiniteCWType.of_regularSublevel {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ} (hc : IsRegularValue I 𝓘(ℝ) f c) :
    FiniteCWType {x : M | f x ≤ c} := by
  obtain ⟨g, hg, -, hgS⟩ := exists_isMorse_isRegularValue_sublevel_eq
    hf hf.continuous.isProperMap one_pos {c} (by simpa using hc)
  obtain ⟨hgc, heq⟩ := hgS c (by simp)
  have := hg.finiteCWType_regularSublevel hgc
  exact (Homeomorph.setCongr heq.symm).finiteCWType

end TauCeti
