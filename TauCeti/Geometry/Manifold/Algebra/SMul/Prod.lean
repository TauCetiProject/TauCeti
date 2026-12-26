/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Smooth actions on products of normed spaces

If `G` acts smoothly on two normed spaces `V` and `W`, it acts smoothly on `V × W`. Mathlib's
instance `Prod.contMDiffSMul` states this for the product model `𝓘(𝕜, V).prod 𝓘(𝕜, W)`. This file
adds the instance for the model `𝓘(𝕜, V × W)` of the normed space `V × W`, the one used for linear
representations.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SMul G V] [SMul G W] {n : ℕ∞ω}

/-- The diagonal action on a product of normed spaces is as smooth as the actions on the factors,
for the model `𝓘(𝕜, V × W)` of the normed space `V × W`. -/
instance [ContMDiffSMul I 𝓘(𝕜, V) n G V] [ContMDiffSMul I 𝓘(𝕜, W) n G W] :
    ContMDiffSMul I 𝓘(𝕜, V × W) n G (V × W) where
  contMDiff_smul :=
    (contMDiff_fst.smul ((ContinuousLinearMap.fst 𝕜 V W).contMDiff.comp contMDiff_snd)).prodMk_space
      (contMDiff_fst.smul ((ContinuousLinearMap.snd 𝕜 V W).contMDiff.comp contMDiff_snd))

end TauCeti
