/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Curves.Projectivity

/-!
# Truncated Euler characteristics stabilise above the dimension

On a projective scheme `X` over a field, quasi-coherent cohomology vanishes in degrees above
`dim X`, so the truncated Euler characteristics `∑_{i < n} (-1)ⁱ dim_k Hⁱ(X, F)` with `n > dim X`
all agree and compute the full Euler characteristic. A proper integral scheme of dimension at most
one is projective, and there the truncation below two suffices.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_of_topologicalKrullDim_lt`: on a projective
  scheme of dimension below `m`, the truncations of the Euler characteristic of a quasi-coherent
  sheaf below any `n ≥ m` equal the one below `m`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow_eq_of_topologicalKrullDim_lt`: the same
  for line-bundle classes.
* `LineBundleClass.eulerCharBelow_eq_eulerCharBelow_two_of_topologicalKrullDim_le_one`: the case
  of a proper integral scheme of dimension at most one.
-/

public section

open AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- On a projective scheme of dimension below `m`, the Euler characteristic of a quasi-coherent
sheaf truncated below any `n ≥ m` equals the one truncated below `m`. -/
theorem AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_of_topologicalKrullDim_lt
    [X.IsProjectiveOver k] (F : X.Modules) [F.IsQuasicoherent] {m n : ℕ}
    (hX : topologicalKrullDim X < m) (hmn : m ≤ n) :
    eulerCharBelow k X F n = eulerCharBelow k X F m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have := subsingleton_cohomology_of_topologicalKrullDim_lt k F
      (hX.trans_le (by exact_mod_cast hmn))
    rw [eulerCharBelow_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero,
      add_zero, ih]

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- On a projective scheme of dimension below `m`, the Euler characteristic of a line-bundle class
truncated below any `n ≥ m` equals the one truncated below `m`. -/
theorem eulerCharBelow_eq_of_topologicalKrullDim_lt [X.IsProjectiveOver k] (a : LineBundleClass X)
    {m n : ℕ} (hX : topologicalKrullDim X < m) (hmn : m ≤ n) :
    eulerCharBelow k a n = eulerCharBelow k a m := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  simpa only [eulerCharBelow_mk] using
    Scheme.Modules.eulerCharBelow_eq_of_topologicalKrullDim_lt k L.obj hX hmn

/-- On a proper integral scheme of dimension at most one, the Euler characteristic of a line-bundle
class truncated below any `n ≥ 2` equals the one truncated below `2`. -/
theorem eulerCharBelow_eq_eulerCharBelow_two_of_topologicalKrullDim_le_one [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (a : LineBundleClass X) {n : ℕ}
    (hn : 2 ≤ n) : eulerCharBelow k a n = eulerCharBelow k a 2 :=
  have := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hX
  a.eulerCharBelow_eq_of_topologicalKrullDim_lt k (hX.trans_lt (by decide)) hn

end TauCeti.AlgebraicGeometry.LineBundleClass
