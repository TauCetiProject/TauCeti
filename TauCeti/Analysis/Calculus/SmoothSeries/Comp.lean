/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Differentiating a series after composition

If the derivatives of a function `g` are the sums of the derivatives of functions `f i`, as for the
smooth series of `Mathlib.Analysis.Calculus.SmoothSeries`, then the derivatives of `g ∘ h` are the
sums of the derivatives of `f i ∘ h`, for every smooth map `h`. No bound on the derivatives of `h`
is needed: by Faà di Bruno's formula, the `n`-th derivative of a composition at a point is a
continuous linear function of the derivatives of order at most `n` of the outer function.

## Main results

* `TauCeti.hasSum_iteratedFDeriv_comp`: the statement for the Fréchet derivatives of `g ∘ h`.
* `TauCeti.hasSum_iteratedDeriv_comp`: the statement for the derivatives of `g ∘ h` along a curve
  `h`.
-/

public section

namespace TauCeti

variable {𝕜 E F G α : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : α → F → G} {g : F → G} {n : ℕ}

/-- **Differentiating a series after composition.** If at the point `h x` the derivatives of `g` of
every order `k ≤ n` are the sums of the derivatives of the functions `f i`, then the `n`-th
derivative of `g ∘ h` at `x` is the sum of the `n`-th derivatives of the functions `f i ∘ h`. -/
theorem hasSum_iteratedFDeriv_comp {h : E → F} {x : E}
    (hs : ∀ k ≤ n, HasSum (fun i ↦ iteratedFDeriv 𝕜 k (f i) (h x)) (iteratedFDeriv 𝕜 k g (h x)))
    (hf : ∀ i, ContDiffAt 𝕜 n (f i) (h x)) (hg : ContDiffAt 𝕜 n g (h x))
    (hh : ContDiffAt 𝕜 n h x) :
    HasSum (fun i ↦ iteratedFDeriv 𝕜 n (f i ∘ h) x) (iteratedFDeriv 𝕜 n (g ∘ h) x) := by
  -- By Faà di Bruno's formula the `n`-th derivative of a composition depends linearly and
  -- continuously on the derivatives of order at most `n` of the outer function.
  rw [_root_.iteratedFDeriv_comp hg hh le_rfl]
  simp_rw [_root_.iteratedFDeriv_comp (hf _) hh le_rfl]
  exact hasSum_sum fun c _ ↦
    ((hs c.length c.length_le).mapL (c.compAlongOrderedFinpartitionL 𝕜 E F G)).mapL
      (ContinuousMultilinearMap.apply 𝕜 _ _ fun m ↦ ftaylorSeries 𝕜 h x (c.partSize m))

/-- **Differentiating a series along a curve.** If at the point `h t` the derivatives of `g` of
every order `k ≤ n` are the sums of the derivatives of the functions `f i`, then the `n`-th
derivative of `g ∘ h` at `t` is the sum of the `n`-th derivatives of the functions `f i ∘ h`. -/
theorem hasSum_iteratedDeriv_comp {h : 𝕜 → F} {t : 𝕜}
    (hs : ∀ k ≤ n, HasSum (fun i ↦ iteratedFDeriv 𝕜 k (f i) (h t)) (iteratedFDeriv 𝕜 k g (h t)))
    (hf : ∀ i, ContDiffAt 𝕜 n (f i) (h t)) (hg : ContDiffAt 𝕜 n g (h t))
    (hh : ContDiffAt 𝕜 n h t) :
    HasSum (fun i ↦ iteratedDeriv n (f i ∘ h) t) (iteratedDeriv n (g ∘ h) t) :=
  (hasSum_iteratedFDeriv_comp hs hf hg hh).mapL (ContinuousMultilinearMap.apply 𝕜 _ _ fun _ ↦ 1)

end TauCeti
