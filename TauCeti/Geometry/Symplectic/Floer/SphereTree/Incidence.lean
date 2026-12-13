/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.SphereTree
import Mathlib.Tactic.Ring

/-!
# The incidence of a simple sphere with an orbit

The simple pseudoholomorphic spheres of Chern number `c` with one marked point, in a target of
real dimension `2n`, in the fibre over a time `t` and over a face of dimension `p` of a parameter
space, form a family of expected dimension `2n + 2c - 3 + p`. The incidence of the marked point
with the graph of an orbit has codimension `2n`, so it has expected dimension `2c - 3 + p`
(`TauCeti.Floer.sphereOrbitIncidenceDimension`, `TauCeti.Floer.sphereOrbitIncidenceDimension_eq`).
This is the reduced stratum of a stationary cylinder over the orbit with one simple sphere attached,
in the conventions of `TauCeti.Geometry.Symplectic.Floer.SphereTree`
(`TauCeti.Floer.sphereTreeDimension_add_sub_one_eq_sphereOrbitIncidenceDimension`). For Chern
number at most one and `p ≤ 1` it is nonpositive
(`TauCeti.Floer.sphereOrbitIncidenceDimension_nonpos`), and it vanishes only for `c = 1` and
`p = 1` (`TauCeti.Floer.sphereOrbitIncidenceDimension_eq_zero_iff`): for fixed data the spheres of
Chern number `0` or `1` meet no end orbit, while in a one-parameter family the spheres of Chern
number one can meet an end orbit at isolated parameters.

These are statements about expected dimensions. That incidences of negative expected dimension are
empty for generic data is the transversality of the evaluation maps of simple spheres, which is not
proved here.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, arXiv:math/0111313, the sphere-bubbling dimension
  counts for symplectomorphisms.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on sphere bubbling in weakly monotone Floer theory.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Theorem 6.6.1.
-/

public section

open Finset

namespace TauCeti.Floer

section Incidence

/-- The expected dimension of the incidence of a simple pseudoholomorphic sphere of Chern number `c`
with the graph of an orbit, in a target of real dimension `2n`, over a face of dimension `p` of the
parameter space. The simple spheres with one marked point, in the fibre over a time `t` and a
parameter, form a family of expected dimension `2(n - 3) + 2c + 2 + 1 + p`, and the incidence of
the marked point with the graph of the orbit has codimension `2n`. -/
def sphereOrbitIncidenceDimension (n c p : ℤ) : ℤ :=
  unmarkedVirtualDimension n 0 c + 2 + 1 + p - 2 * n

theorem sphereOrbitIncidenceDimension_def (n c p : ℤ) :
    sphereOrbitIncidenceDimension n c p = unmarkedVirtualDimension n 0 c + 2 + 1 + p - 2 * n := by
  rw [sphereOrbitIncidenceDimension]

/-- The incidence of a simple sphere of Chern number `c` with an orbit has expected dimension
`2c - 3 + p`, independent of the dimension of the target. -/
theorem sphereOrbitIncidenceDimension_eq (n c p : ℤ) :
    sphereOrbitIncidenceDimension n c p = 2 * c - 3 + p := by
  rw [sphereOrbitIncidenceDimension, unmarkedVirtualDimension_def]
  push_cast
  ring

variable {κ P : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq P]

/-- **The sphere–orbit incidence as a stratum of a stationary cylinder.** A single simple sphere of
Chern number `c` attached at one point of the stationary cylinder `(s, t) ↦ x(t)` over an orbit `x`,
whose core has expected dimension `0`, gives over a face of dimension `p`, modulo the translation
of the cylinder, a stratum of the expected dimension of the incidence of the sphere with `x`. -/
theorem sphereTreeDimension_add_sub_one_eq_sphereOrbitIncidenceDimension [Unique κ] (n c p : ℤ)
    {parent : κ → Option κ} (hparent : ∀ w, parent w = none) (node root : κ → P) :
    sphereTreeDimension n 0 (fun _ => c) parent node root + p - 1 =
      sphereOrbitIncidenceDimension n c p := by
  rw [sphereTreeDimension_eq (fun v w _ _ => Subsingleton.elim v w)
    (fun v w hw => by simp [hparent] at hw), sphereOrbitIncidenceDimension_eq]
  simp only [sum_const, card_univ, Fintype.card_unique, one_smul, Nat.cast_one]
  ring

/-- For Chern number at most one and over a face of dimension at most one, the incidence of a
simple sphere with an orbit has nonpositive expected dimension. -/
theorem sphereOrbitIncidenceDimension_nonpos (n : ℤ) {c p : ℤ} (hc : c ≤ 1) (hp : p ≤ 1) :
    sphereOrbitIncidenceDimension n c p ≤ 0 := by
  rw [sphereOrbitIncidenceDimension_eq]
  omega

/-- **Sphere–orbit incidences in the count windows.** For Chern number at most one and over a face
of dimension at most one, the incidence of a simple sphere with an orbit has expected dimension
zero exactly for Chern number one in a one-parameter family; for fixed data it is negative. -/
theorem sphereOrbitIncidenceDimension_eq_zero_iff (n : ℤ) {c p : ℤ} (hc : c ≤ 1) (hp : p ≤ 1) :
    sphereOrbitIncidenceDimension n c p = 0 ↔ c = 1 ∧ p = 1 := by
  rw [sphereOrbitIncidenceDimension_eq]
  omega

end Incidence

end TauCeti.Floer
