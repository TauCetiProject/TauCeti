/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# The idele norm through the mixed space

The idele norm `|z|` of an idele `z` of a number field `K` is the product of the normalized absolute
values of its components. Reading the infinite component `z_∞` in the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, the archimedean factor is the mixed norm `|N_{K ⊗ ℝ/ℝ}(z_∞)|`, so

```text
|z| = |N_{K ⊗ ℝ/ℝ}(z_∞)| · ∏ᶠ v, ‖z_v‖,
```

the product running over the finite places. When the finite part of `z` is an
everywhere-integral unit the finite factor is `1`; that case is
`TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm`.

## Main results

* `TauCeti.GlobalNumberFields.coe_ideleNorm_eq_mixedEmbedding_norm_mul`: the formula above.

## References

* This file is based on https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213,
  a port of the module `New.ZetaIntegral.ideleModule` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/ClassField/HeckeL/IdelicThetaSum.lean` (Apache 2.0; it descends from lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The idele norm is the mixed norm `|N_{K ⊗ ℝ/ℝ}(z_∞)|` of the infinite part, read in the mixed
space, times the product of the norms of the finite coordinates. -/
theorem coe_ideleNorm_eq_mixedEmbedding_norm_mul (z : IdeleGroup (𝓞 K) K) :
    ((ideleNorm z : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (z : AdeleRing (𝓞 K) K).1) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(v.ideleFiniteCoord z : v.adicCompletion K)‖ := by
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace,
    InfiniteAdeleRing.norm_def]
  simp only [coe_ideleNorm, completionNormalizedAbsValue_apply,
    InfinitePlace.coe_ideleInfiniteCoord]

end TauCeti.GlobalNumberFields
