/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Witten integration map in degree zero

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`,
which integrates a form of degree `ind p` against the weight `e^{t f}` over the unstable manifold of
the critical point `p`. At a critical point `q` of index `0` the unstable manifold is the point `q`
itself, oriented by the augmentation sign `η_q = ±1` of the orientation data
(`TauCeti.MorseOrientation.augmentationSign`). So in degree zero the integration map needs no
integration theory: it sends a function `g` to the integral Morse cochain
`q ↦ η_q e^{t f(q)} g(q)` of index `0` (`TauCeti.MorseOrientation.wittenIntegralZero`), for every
function `f`, every vector field `X` and all orientation data on any manifold.

## Main definitions

* `TauCeti.MorseOrientation.wittenIntegralZero`: the Witten integration map on functions.

## Main results

* `TauCeti.MorseOrientation.wittenIntegralZero_single`: its value at a critical point `q` of
  index `0` is `η_q e^{t f(q)} g(q)`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X)

/-- **The Witten integration map in degree zero.** For orientation data of the unstable manifolds of
`f` and `t : ℝ`, the linear map sending a function `g` to the integral Morse cochain of index `0`
whose value at a critical point `q` of index `0` is the integral `η_q e^{t f(q)} g(q)` of
`e^{t f} g` over the point `W^u(q) = {q}`, oriented by the augmentation sign `η_q`
(`TauCeti.MorseOrientation.wittenIntegralZero_single`). -/
def wittenIntegralZero (t : ℝ) :
    SmoothForm 𝓘(ℝ, E) M ℝ 0 →ₗ[ℝ]
      (({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} →₀ ℤ) →ₗ[ℤ] ℝ) where
  toFun g := Finsupp.llift ℝ ℤ ℝ _ fun q ↦
    𝔬.augmentationSign q.val * (Real.exp (t * f q.val.val) * g.val q.val.val 0)
  map_add' g h := by
    rw [← map_add]
    congr 1
    funext q
    simp [mul_add]
  map_smul' c g := by
    rw [← map_smul]
    congr 1
    funext q
    simp [mul_left_comm]

/-- The Witten integration map in degree zero at a critical point `q` of index `0`: the value of
`e^{t f} g` at `q`, weighted by the augmentation sign of `q`. -/
theorem wittenIntegralZero_single (t : ℝ) (g : SmoothForm 𝓘(ℝ, E) M ℝ 0)
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) (n : ℤ) :
    𝔬.wittenIntegralZero t g (Finsupp.single q n) =
      n * (𝔬.augmentationSign q.val * (Real.exp (t * f q.val.val) * g.val q.val.val 0)) := by
  simp [wittenIntegralZero, Finsupp.llift_apply, zsmul_eq_mul]

end MorseOrientation

end TauCeti
