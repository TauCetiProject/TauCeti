/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Maps on disc bundles near the zero section

Let `V → B` be a fibre bundle of normed spaces whose fibre norm is continuous on the total space
(`TauCeti.ContinuousFiberNorm`), such as a Riemannian or Hermitian vector bundle. The disc bundle
`{v | ‖v‖ < r}` of radius `r > 0` is then an open neighbourhood of the zero section, so regularity
on the disc bundle gives regularity at the zero vectors.

## Main results

* `ContMDiffOn.mdifferentiableAt_zeroSection`: a map which is `C^n`, `n ≠ 0`, on a disc bundle of
  positive radius is differentiable at the zero vectors.
-/

public section

open Bundle Set TauCeti
open scoped Manifold ContDiff

variable {𝕜 B E H F E' H' M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace B] [ChartedSpace H B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [ContinuousFiberNorm F V]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]

/-- A map which is `C^n`, `n ≠ 0`, on a disc bundle of positive radius is differentiable at the zero
vectors. -/
theorem ContMDiffOn.mdifferentiableAt_zeroSection {g : TotalSpace F V → M} {n : ℕ∞ω} {r : ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(𝕜, F)) I' n g {v | ‖v.snd‖ < r}) (hn : n ≠ 0) (hr : 0 < r) (b : B) :
    MDifferentiableAt (I.prod 𝓘(𝕜, F)) I' g (zeroSection F V b) :=
  (hg.contMDiffAt ((isOpen_lt ContinuousFiberNorm.continuous_norm continuous_const).mem_nhds
    ((norm_zero (E := V b)).trans_lt hr))).mdifferentiableAt hn
