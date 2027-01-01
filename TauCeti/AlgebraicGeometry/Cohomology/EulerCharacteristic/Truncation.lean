/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Cohomology.KrullDimension

/-!
# Truncated Euler characteristics stabilise above the dimension

On a quasi-compact quasi-separated scheme `X` over a field, cohomology vanishes in degrees above
`dim X`, so the truncated Euler characteristics `∑_{i < n} (-1)ⁱ dim_k Hⁱ(X, F)` with `n > dim X`
all agree and compute the full Euler characteristic.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_of_topologicalKrullDim_lt`: on a
  quasi-compact quasi-separated scheme of dimension below `m`, the truncations of the Euler
  characteristic of a sheaf of modules below any `n ≥ m` equal the one below `m`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow_eq_of_topologicalKrullDim_lt`: the same
  for line-bundle classes.
-/

public section

open AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- On a quasi-compact quasi-separated scheme of dimension below `m`, the Euler characteristic of a
sheaf of modules truncated below any `n ≥ m` equals the one truncated below `m`. -/
theorem AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_of_topologicalKrullDim_lt
    [CompactSpace X] [QuasiSeparatedSpace X] (F : X.Modules) {m n : ℕ}
    (hX : topologicalKrullDim X < m) (hmn : m ≤ n) :
    eulerCharBelow k X F n = eulerCharBelow k X F m :=
  eulerCharBelow_eq_of_subsingleton_cohomology k F hmn fun _ hi _ ↦
    subsingleton_cohomology_of_topologicalKrullDim_lt F (hX.trans_le (by exact_mod_cast hi))

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- On a quasi-compact quasi-separated scheme of dimension below `m`, the Euler characteristic of a
line-bundle class truncated below any `n ≥ m` equals the one truncated below `m`. -/
theorem eulerCharBelow_eq_of_topologicalKrullDim_lt [CompactSpace X] [QuasiSeparatedSpace X]
    (a : LineBundleClass X) {m n : ℕ} (hX : topologicalKrullDim X < m) (hmn : m ≤ n) :
    eulerCharBelow k a n = eulerCharBelow k a m := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  simpa only [eulerCharBelow_mk] using
    Scheme.Modules.eulerCharBelow_eq_of_topologicalKrullDim_lt k L.obj hX hmn

end TauCeti.AlgebraicGeometry.LineBundleClass
