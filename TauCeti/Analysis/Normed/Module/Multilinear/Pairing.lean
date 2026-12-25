/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Analysis.Normed.Module.Multilinear.Curry

/-!
# Pairing two continuous multilinear maps

For a continuous bilinear map `μ : W₁ × W₂ → W₃`, a continuous `k`-linear map `f` with values in
`W₁` and a continuous `l`-linear map `g` with values in `W₂`, this file defines the continuous
`(k + l)`-linear map `(v, w) ↦ μ(f(v), g(w))`, where `f` takes the first `k` arguments and `g` the
last `l` (`ContinuousMultilinearMap.pairFinAdd`). For `μ` the scalar multiplication it is
`ContinuousMultilinearMap.smulFinAdd`
(`ContinuousMultilinearMap.pairFinAdd_lsmul`).

## Main definitions

* `ContinuousMultilinearMap.pairFinAdd μ f g`: the map `(v, w) ↦ μ(f(v), g(w))`.
-/

public section

noncomputable section

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {W W₁ W₂ W₃ : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup W₁] [NormedSpace 𝕜 W₁] [NormedAddCommGroup W₂] [NormedSpace 𝕜 W₂]
  [NormedAddCommGroup W₃] [NormedSpace 𝕜 W₃] {k l : ℕ}

/-- The continuous `(k + l)`-linear map `(v, w) ↦ μ(f(v), g(w))` of a continuous bilinear map `μ`,
a continuous `k`-linear map `f` and a continuous `l`-linear map `g`: `f` takes the first `k`
arguments and `g` the last `l`. -/
def pairFinAdd (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁) (g : E [×l]→L[𝕜] W₂) :
    E [×(k + l)]→L[𝕜] W₃ :=
  ((((ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin l ↦ E) W₂ W₃).flip g).comp
    μ).compContinuousMultilinearMap f).uncurrySum.domDomCongr finSumFinEquiv

/-- The value of `ContinuousMultilinearMap.pairFinAdd μ f g` is `μ` of `f` of the first `k`
arguments and `g` of the last `l`. -/
@[simp]
theorem pairFinAdd_apply (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁) (g : E [×l]→L[𝕜] W₂)
    (v : Fin (k + l) → E) :
    f.pairFinAdd μ g v = μ (f fun i ↦ v (Fin.castAdd l i)) (g fun j ↦ v (Fin.natAdd k j)) :=
  (rfl)

/-- For the scalar multiplication `ContinuousMultilinearMap.pairFinAdd` is
`ContinuousMultilinearMap.smulFinAdd`. -/
theorem pairFinAdd_lsmul (f : E [×k]→L[𝕜] 𝕜) (g : E [×l]→L[𝕜] W) :
    f.pairFinAdd (ContinuousLinearMap.lsmul 𝕜 𝕜) g = f.smulFinAdd g := by
  ext v
  rw [pairFinAdd_apply, smulFinAdd_apply, ContinuousLinearMap.lsmul_apply]

/-- Precomposing both maps with a continuous linear map `L` precomposes their pairing with `L`. -/
theorem pairFinAdd_compContinuousLinearMap (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁)
    (g : E [×l]→L[𝕜] W₂) (L : E' →L[𝕜] E) :
    (f.pairFinAdd μ g).compContinuousLinearMap (fun _ ↦ L) =
      (f.compContinuousLinearMap fun _ ↦ L).pairFinAdd μ (g.compContinuousLinearMap fun _ ↦ L) := by
  ext v
  simp only [compContinuousLinearMap_apply, pairFinAdd_apply]

/-- Postcomposing the pairing with a continuous linear map `L` postcomposes `μ` with `L`. -/
theorem compContinuousMultilinearMap_pairFinAdd (L : W₃ →L[𝕜] W) (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃)
    (f : E [×k]→L[𝕜] W₁) (g : E [×l]→L[𝕜] W₂) :
    L.compContinuousMultilinearMap (f.pairFinAdd μ g) =
      f.pairFinAdd ((ContinuousLinearMap.compL 𝕜 W₂ W₃ W L).comp μ) g := by
  ext v
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    pairFinAdd_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]

end ContinuousMultilinearMap
