/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# The product of two continuous multilinear maps on consecutive arguments

For a scalar continuous `k`-linear map `f` and a continuous `l`-linear map `g` on the same space
`E`, the map `(v, w) ↦ f(v) • g(w)` is a continuous `(k + l)`-linear map
(`ContinuousMultilinearMap.smulFinAdd`): `f` takes the first `k` arguments and `g` the last `l`.
For scalar-valued `g` this is the product `f(v) g(w)` used to multiply polynomials given by
their polarizations, as in the product of invariant polynomials of Chern–Weil theory.

## Main declarations

* `ContinuousMultilinearMap.smulFinAdd f g`: the continuous `(k + l)`-linear map
  `(v, w) ↦ f(v) • g(w)`.
* `ContinuousMultilinearMap.smulFinAdd_apply`: its value.
-/

public section

noncomputable section

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {k l : ℕ}

/-- The continuous `(k + l)`-linear map `(v, w) ↦ f(v) • g(w)` of a scalar continuous `k`-linear
map `f` and a continuous `l`-linear map `g`: `f` takes the first `k` arguments and `g` the last
`l`. -/
def smulFinAdd (f : E [×k]→L[𝕜] 𝕜) (g : E [×l]→L[𝕜] W) : E [×(k + l)]→L[𝕜] W :=
  (f.smulRight g).uncurrySum.domDomCongr finSumFinEquiv

/-- The value of `ContinuousMultilinearMap.smulFinAdd f g` is `f` of the first `k` arguments times
`g` of the last `l`. -/
@[simp]
theorem smulFinAdd_apply (f : E [×k]→L[𝕜] 𝕜) (g : E [×l]→L[𝕜] W) (v : Fin (k + l) → E) :
    f.smulFinAdd g v = f (fun i ↦ v (Fin.castAdd l i)) • g fun j ↦ v (Fin.natAdd k j) :=
  (rfl)

end ContinuousMultilinearMap
