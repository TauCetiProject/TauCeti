/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformOn
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Uniform regularity of functions of compact support

A `C^n` function of compact support is uniformly `C^n` on the whole space, in the sense of
`TauCeti.UniformContDiffOn`: each of its derivatives of order at most `n` is continuous with compact
support, hence bounded and uniformly continuous. On a compact set this is
`ContDiffOn.uniformContDiffOn`; here the set is the whole space, which need not be proper.

## Main results

* `ContDiff.uniformContDiffOn_univ_of_hasCompactSupport`: a `C^n` function of compact support is
  uniformly `C^n`.
-/

public section

universe u v w

open Set

namespace ContDiff

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {X : Type u} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- The derivatives of a function of compact support that is `C^(n+1)` satisfy the recursion of
`TauCeti.UniformContDiffOn`, given the case `n` for the derivative. -/
private theorem uniformContDiffOn_univ_succ {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {n : ℕ} {G : X → Y} (hG : ContDiff 𝕜 (n + 1 : ℕ) G) (hGc : HasCompactSupport G)
    (h : TauCeti.UniformContDiffOn 𝕜 n (fderiv 𝕜 G) univ) :
    TauCeti.UniformContDiffOn 𝕜 (n + 1) G univ := by
  have hn : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  obtain ⟨C, hC⟩ := (hGc.fderiv 𝕜).exists_bound_of_continuous (hG.continuous_fderiv hn)
  exact TauCeti.uniformContDiffOn_succ_iff.2
    ⟨(hGc.uniformContinuous_of_continuous hG.continuous).uniformContinuousOn, fderiv 𝕜 G,
      fun x _ ↦ (hG.differentiable hn x).hasFDerivAt, ⟨C, fun x _ ↦ hC x⟩, h⟩

-- The induction runs over targets whose universe contains that of the domain, which is stable
-- under passing to the derivative.
private theorem uniformContDiffOn_univ_aux {Y : Type max u v} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {n : ℕ} {G : X → Y} (hG : ContDiff 𝕜 n G) (hGc : HasCompactSupport G) :
    TauCeti.UniformContDiffOn 𝕜 n G univ := by
  induction n generalizing Y with
  | zero =>
    exact TauCeti.uniformContDiffOn_zero_iff.2
      (hGc.uniformContinuous_of_continuous hG.continuous).uniformContinuousOn
  | succ n ih =>
    exact uniformContDiffOn_univ_succ hG hGc
      (ih (hG.fderiv_right (by exact_mod_cast le_rfl)) (hGc.fderiv 𝕜))

/-- **A `C^n` function of compact support is uniformly `C^n`.** Its derivatives of order at most `n`
are continuous of compact support, hence bounded and uniformly continuous on the whole space. -/
theorem uniformContDiffOn_univ_of_hasCompactSupport {Y : Type v} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {n : ℕ} {G : X → Y} (hG : ContDiff 𝕜 n G) (hGc : HasCompactSupport G) :
    TauCeti.UniformContDiffOn 𝕜 n G univ := by
  cases n with
  | zero =>
    exact TauCeti.uniformContDiffOn_zero_iff.2
      (hGc.uniformContinuous_of_continuous hG.continuous).uniformContinuousOn
  | succ n =>
    exact uniformContDiffOn_univ_succ hG hGc (uniformContDiffOn_univ_aux.{u, v, w}
      (hG.fderiv_right (by exact_mod_cast le_rfl)) (hGc.fderiv 𝕜))

end ContDiff
