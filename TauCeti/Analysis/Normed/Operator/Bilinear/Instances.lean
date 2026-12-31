/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Cached normed structures on continuous bilinear forms

The space `E →L[𝕜] E →L[𝕜] 𝕜` of continuous bilinear forms on a normed space carries Mathlib's
operator-norm structures. Synthesizing a structure on the next operator layer, such as the metric
on `E →L[𝕜] E →L[𝕜] E →L[𝕜] 𝕜` where the derivative of a field of bilinear forms lives, can fail
unless the structures of the bilinear-form space are fixed first.

This file records those canonical structures as declarations whose instance attribute is local, so
that a file needing them opts in with `attribute [local instance]` and every other file is
unaffected. They are definitionally Mathlib's instances.

## Main definitions

* `TauCeti.bilinearFormNormedAddCommGroup`: the canonical normed additive group on continuous
  bilinear forms.
* `TauCeti.bilinearFormNormedSpace`: the canonical normed space on continuous bilinear forms.
-/

public section

noncomputable section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The canonical normed additive group on continuous bilinear forms, for use as a cached local
instance. -/
local instance bilinearFormNormedAddCommGroup : NormedAddCommGroup (E →L[𝕜] E →L[𝕜] 𝕜) :=
  inferInstance

/-- The canonical normed space on continuous bilinear forms, for use as a cached local instance. -/
local instance bilinearFormNormedSpace : NormedSpace 𝕜 (E →L[𝕜] E →L[𝕜] 𝕜) :=
  inferInstance

end TauCeti

end
