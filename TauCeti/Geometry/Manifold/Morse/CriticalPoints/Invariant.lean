/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Critical points of invariant functions

Let a group `G` act on a manifold `M` by `C^n` maps, `1 ≤ n`, with `C^n` dependence on the group
element. Each `g ∈ G` then acts by a diffeomorphism (Mathlib's `Diffeomorph.smul`). If a function
`f : M → ℝ` is invariant under `g`, `f (g • x) = f x`, this diffeomorphism matches the critical
points of `f` with themselves: `g • x` is a critical point of `f` exactly when `x` is
(`TauCeti.smul_mem_criticalPoints_iff`). So the critical set of a `G`-invariant function is
`G`-invariant, as for the norm square of an equivariant moment map, whose critical sets are unions
of orbits.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F HG G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HG]
  {J : ModelWithCorners ℝ F HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G M]
  {n : WithTop ℕ∞} [ContMDiffSMul J I n G M]

include J in
/-- **Critical points of an invariant function.** If `G` acts by `C^n` maps with `1 ≤ n` and `f`
is invariant under `g ∈ G`, then `g • x` is a critical point of `f` exactly when `x` is. -/
theorem smul_mem_criticalPoints_iff (hn : 1 ≤ n) {f : M → ℝ} {g : G}
    (hf : ∀ x, f (g • x) = f x) {x : M} :
    g • x ∈ criticalPoints I f ↔ x ∈ criticalPoints I f := by
  have hfg : f ∘ Diffeomorph.smul J I n g = f := funext hf
  have := ((Diffeomorph.smul J I n g).isLocalDiffeomorph x).mem_criticalPoints_comp_iff hn (f := f)
  rw [hfg, Diffeomorph.smul_apply] at this
  exact this.symm

end TauCeti
