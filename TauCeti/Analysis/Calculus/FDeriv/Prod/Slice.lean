/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# First-order approximation in one variable, uniformly in the other

A map `f : E × N → G` with strict derivative `f'` at `(x, y)` changes in the second variable by its
derivative `w ↦ f' (0, w)` along the second factor: `f (z, w) = f (z, y) + f' (0, w - y) +
o(‖w - y‖)` as `(z, w) → (x, y)`, with an error uniform in the first variable `z`. Mere
differentiability would only give this on the slice `z = x`.

## Main results

* `HasStrictFDerivAt.isLittleO_sub_sub_apply_zero_mk`: the first-order approximation in the second
  variable, uniformly in the first.
-/

public section

open Filter Topology

namespace HasStrictFDerivAt

variable {𝕜 E N G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **First-order approximation in the second variable, uniformly in the first.** If `f` has strict
derivative `f'` at `(x, y)`, then `f (z, w) = f (z, y) + f' (0, w - y) + o(‖w - y‖)` as
`(z, w) → (x, y)`. -/
theorem isLittleO_sub_sub_apply_zero_mk {f : E × N → G} {f' : E × N →L[𝕜] G} {x : E} {y : N}
    (hf : HasStrictFDerivAt f f' (x, y)) :
    (fun p : E × N ↦ f p - f (p.1, y) - f' (0, p.2 - y)) =o[𝓝 (x, y)] fun p ↦ p.2 - y := by
  -- Compare `f p` with its value at the point `(p.1, y)` of the same first coordinate.
  have hT : Tendsto (fun p : E × N ↦ (p, (p.1, y))) (𝓝 (x, y)) (𝓝 ((x, y), (x, y))) :=
    tendsto_id.prodMk_nhds ((continuous_fst.prodMk continuous_const).tendsto' _ _ rfl)
  have hsub (p : E × N) : p - (p.1, y) = (0, p.2 - y) := Prod.ext (by simp) (by simp)
  refine ((hf.isLittleO.comp_tendsto hT).congr (fun p ↦ ?_) hsub).trans_isBigO
    (Asymptotics.isBigO_of_le _ fun p ↦ by simp)
  simp only [Function.comp_apply, hsub]

end HasStrictFDerivAt
