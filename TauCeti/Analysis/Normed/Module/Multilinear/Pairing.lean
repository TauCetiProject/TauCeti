/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Pairing two continuous multilinear maps

For a continuous bilinear map `μ : W₁ × W₂ → W₃`, a continuous `k`-linear map `f` with values in
`W₁` and a continuous `l`-linear map `g` with values in `W₂`, this file defines the continuous
`(k + l)`-linear map `(v, w) ↦ μ(f(v), g(w))`, where `f` takes the first `k` arguments and `g` the
last `l` (`ContinuousMultilinearMap.pairFinAdd`). It is linear in `f` and in `g`. For `μ` the scalar
multiplication `ContinuousLinearMap.lsmul 𝕜 𝕜` it is `(v, w) ↦ f(v) • g(w)`.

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

/-- The pairing is additive in the first multilinear map. -/
theorem pairFinAdd_add_left (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f f' : E [×k]→L[𝕜] W₁)
    (g : E [×l]→L[𝕜] W₂) :
    (f + f').pairFinAdd μ g = f.pairFinAdd μ g + f'.pairFinAdd μ g := by
  ext v
  simp only [pairFinAdd_apply, add_apply, map_add, _root_.add_apply]

/-- The pairing is additive in the second multilinear map. -/
theorem pairFinAdd_add_right (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁)
    (g g' : E [×l]→L[𝕜] W₂) :
    f.pairFinAdd μ (g + g') = f.pairFinAdd μ g + f.pairFinAdd μ g' := by
  ext v
  simp only [pairFinAdd_apply, add_apply, map_add]

/-- The pairing is homogeneous in the first multilinear map. -/
theorem pairFinAdd_smul_left (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (c : 𝕜) (f : E [×k]→L[𝕜] W₁)
    (g : E [×l]→L[𝕜] W₂) : (c • f).pairFinAdd μ g = c • f.pairFinAdd μ g := by
  ext v
  simp only [pairFinAdd_apply, smul_apply, map_smul, _root_.smul_apply]

/-- The pairing is homogeneous in the second multilinear map. -/
theorem pairFinAdd_smul_right (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (c : 𝕜) (f : E [×k]→L[𝕜] W₁)
    (g : E [×l]→L[𝕜] W₂) : f.pairFinAdd μ (c • g) = c • f.pairFinAdd μ g := by
  ext v
  simp only [pairFinAdd_apply, smul_apply, map_smul]

/-- The pairing with the zero map in the first place is zero. -/
@[simp]
theorem pairFinAdd_zero_left (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (g : E [×l]→L[𝕜] W₂) :
    (0 : E [×k]→L[𝕜] W₁).pairFinAdd μ g = 0 := by
  ext v
  simp only [pairFinAdd_apply, zero_apply, _root_.map_zero, _root_.zero_apply]

/-- The pairing with the zero map in the second place is zero. -/
@[simp]
theorem pairFinAdd_zero_right (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁) :
    f.pairFinAdd μ (0 : E [×l]→L[𝕜] W₂) = 0 := by
  ext v
  simp only [pairFinAdd_apply, zero_apply, _root_.map_zero]

/-- Precomposing both maps with a continuous linear map `L` precomposes their pairing with `L`. -/
theorem pairFinAdd_compContinuousLinearMap (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁)
    (g : E [×l]→L[𝕜] W₂) (L : E' →L[𝕜] E) :
    (f.pairFinAdd μ g).compContinuousLinearMap (fun _ ↦ L) =
      (f.compContinuousLinearMap fun _ ↦ L).pairFinAdd μ (g.compContinuousLinearMap fun _ ↦ L) := by
  ext v
  simp only [compContinuousLinearMap_apply, pairFinAdd_apply]

/-- Postcomposing the pairing with a continuous linear map `L` postcomposes `μ` with `L`. -/
theorem _root_.ContinuousLinearMap.compContinuousMultilinearMap_pairFinAdd (L : W₃ →L[𝕜] W)
    (μ : W₁ →L[𝕜] W₂ →L[𝕜] W₃) (f : E [×k]→L[𝕜] W₁) (g : E [×l]→L[𝕜] W₂) :
    L.compContinuousMultilinearMap (f.pairFinAdd μ g) =
      f.pairFinAdd ((ContinuousLinearMap.compL 𝕜 W₂ W₃ W L).comp μ) g := by
  ext v
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    pairFinAdd_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]

end ContinuousMultilinearMap
