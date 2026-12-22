/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# C-dense homeomorphisms

The unstable set of a point `p` for a homeomorphism `f` consists of the points `y` with
`dist (f⁻ⁿ y) (f⁻ⁿ p) → 0`. Bowen calls `f` *C-dense* if the unstable set of every periodic point is
dense. For homeomorphisms with hyperbolic local product structure this is the property of the pieces
of the spectral decomposition from which specification is derived.

The definition is relative to a set `S`, such as a piece of the decomposition; `f` itself is C-dense
if it is C-dense on `Set.univ`.

## Main definitions

* `Homeomorph.IsCDenseOn f S`: for every periodic point of `S`, the part of its unstable set in `S`
  is dense in `S`.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Section 2: C-density.
-/

public section

open Filter Function Set
open scoped Topology

namespace Homeomorph

variable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} {S : Set X}

/-- A homeomorphism `f` is *C-dense* on a set `S` if for every periodic point `p ∈ S` the points of
`S` whose backward orbit is asymptotic to that of `p` are dense in `S`. It is meant for sets with
`f '' S = S`. -/
def IsCDenseOn (f : X ≃ₜ X) (S : Set X) : Prop :=
  ∀ p ∈ periodicPts f, p ∈ S →
    S ⊆ closure {y ∈ S | Tendsto (fun n : ℕ ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0)}

theorem isCDenseOn_iff :
    f.IsCDenseOn S ↔ ∀ p ∈ periodicPts f, p ∈ S → S ⊆ closure
      {y ∈ S | Tendsto (fun n : ℕ ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0)} :=
  Iff.rfl

/-- A homeomorphism is C-dense on the whole space exactly when the unstable set of every periodic
point is dense. -/
theorem isCDenseOn_univ_iff :
    f.IsCDenseOn univ ↔ ∀ p ∈ periodicPts f,
      Dense {y | Tendsto (fun n : ℕ ↦ dist (f.symm^[n] y) (f.symm^[n] p)) atTop (𝓝 0)} := by
  simp [isCDenseOn_iff, dense_iff_closure_eq, univ_subset_iff]

end Homeomorph
