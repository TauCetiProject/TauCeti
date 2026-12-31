/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# The inclusion of an open subset as a bundled `C^n` map

The inclusion `U → M` of an open subset of a manifold is `C^n` for every `n`
(`contMDiff_subtypeVal`). This file names the corresponding bundled map,
`ContMDiffMap.subtypeVal U`, along which functions, sections and distributions on `M` are
restricted to `U`.
-/

public section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The inclusion `U → M` of an open subset, as a native smooth map. It is exposed because bundles
pulled back along it have to be recognized as the restrictions of bundles to `U`. -/
@[expose] def subtypeVal (U : Opens M) : C^n⟮I, U; I, M⟯ :=
  ⟨Subtype.val, contMDiff_subtypeVal⟩

/-- The inclusion of an open subset is the coercion. -/
@[simp]
theorem coe_subtypeVal (U : Opens M) : ⇑(subtypeVal U : C^n⟮I, U; I, M⟯) = Subtype.val :=
  rfl

end ContMDiffMap
