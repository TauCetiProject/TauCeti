/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.AlgebraicTopology.Sphere.ReducedSuspension
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
public import TauCeti.Topology.CWComplex.Classical.ULift

/-!
# Spheres in the pointed homotopy category of pointed CW complexes

The **pointed sphere** `Sⁿ` (`TauCeti.BasedTopologicalSpace.sphere n`) is Mathlib's `n`-sphere
`TopCat.sphere n`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))` lifted to an arbitrary
universe, based at its north pole `e_last` (`TauCeti.sphereNorthPole`). It is a pointed CW complex
(`TauCeti.BasedTopologicalSpace.isPointedCW_sphere`): the sphere has a CW structure with one
`0`-cell, at a pole, and one `n`-cell (`TauCeti.sphereSpaceCWComplex`), and a homeomorphism of
the sphere moving that pole to the north pole carries it to a CW structure in which the north pole
is a `0`-cell.

In the pointed homotopy category of pointed CW complexes, the reduced suspension of `Sⁿ` is
`Sⁿ⁺¹` (`TauCeti.PointedCWHomotopyCat.reducedSuspensionSphereIso`), for every `n ≥ 0`, through
the homeomorphisms `ΣSⁿ ≃ₜ Sⁿ⁺¹` of `TauCeti.sphereReducedSuspensionHomeomorph` (for `n ≥ 1`) and
`TauCeti.zeroSphereReducedSuspensionHomeomorph` (for `n = 0`). Iterating the suspension
isomorphisms of a reduced cohomology theory along these isomorphisms computes its values on
spheres from its values on `S⁰`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (the CW structure
  of `Sⁿ` and `ΣSⁿ = Sⁿ⁺¹`).
-/

public section

noncomputable section

universe u

open CategoryTheory Metric Set Topology Topology.RelCWComplex

namespace TauCeti

namespace BasedTopologicalSpace

/-- The **pointed `n`-sphere**: Mathlib's `n`-sphere `TopCat.sphere n`, the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))` lifted to the universe `u`, based at its north pole. -/
abbrev sphere (n : ℕ) : BasedTopologicalSpace.{u} :=
  ⟨TopCat.sphere.{u} n, ⟨sphereNorthPole n⟩⟩

/-- The lift of the sphere to the universe `u`, based at the `0`-cell of
`TauCeti.sphereSpaceCWComplex`, is a pointed CW complex. -/
private lemma isPointedCW_sphere_spherePolePoint (n : ℕ) :
    isPointedCW (⟨ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ⟨spherePolePoint (Fintype.card_fin (n + 1))⟩⟩ : BasedTopologicalSpace.{u}) := by
  let _ := sphereSpaceCWComplex (Fintype.card_fin (n + 1))
  let _ : CWComplex (univ : Set (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    := CWComplex.ulift (C := univ)
  refine isPointedCW_of_cwComplex _ ?_
  -- The pole lies in an open `0`-cell of the sphere, whose lift is an open cell of the lift.
  obtain ⟨m, hm, j, x, hx, hxj⟩ :=
    CWComplex.mem_skeletonLT_iff.1 (spherePolePoint_mem_skeletonLT_one (Fintype.card_fin (n + 1)))
  refine CWComplex.mem_skeletonLT_iff.2
    ⟨m, hm, (RelCWComplex.uliftCellEquiv (C := univ) (D := ∅) m).symm j, x, hx, ?_⟩
  refine (congrFun (RelCWComplex.coe_map_ulift (C := univ) (D := ∅) m _) x).trans ?_
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact congrArg ULift.up hxj

/-- **The pointed sphere is a pointed CW complex.** -/
lemma isPointedCW_sphere (n : ℕ) : isPointedCW (sphere.{u} n) := by
  -- Move the `0`-cell of the standard CW structure to the north pole.
  obtain ⟨r, hr⟩ := Sphere.exists_homeomorph_apply_eq
    (spherePolePoint (Fintype.card_fin (n + 1))) (sphereNorthPole n)
  exact isPointedCW_of_homeomorph (isPointedCW_sphere_spherePolePoint n)
    (Homeomorph.ulift.trans (r.trans Homeomorph.ulift.symm)) (congrArg ULift.up hr)

end BasedTopologicalSpace

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

/-- The pointed `n`-sphere, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev sphere (n : ℕ) : PointedCWHomotopyCat.{u} :=
  of (BasedTopologicalSpace.sphere n) (isPointedCW_sphere n)

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` of the unit spheres, for every `n`. -/
private def sphereSuspensionHomeomorph : (n : ℕ) →
    ReducedSuspension (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1
  | 0 => zeroSphereReducedSuspensionHomeomorph
  | n + 1 => sphereReducedSuspensionHomeomorph (n + 1)

private lemma sphereSuspensionHomeomorph_basepoint : (n : ℕ) →
    sphereSuspensionHomeomorph n ReducedSuspension.basepoint = sphereNorthPole (n + 1)
  | 0 => zeroSphereReducedSuspensionHomeomorph_basepoint
  | _ + 1 => sphereReducedSuspensionHomeomorph_basepoint

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` of the unit spheres lifted to the universe `u`. -/
private def uliftSphereSuspensionHomeomorph (n : ℕ) :
    ReducedSuspension (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
        ⟨sphereNorthPole n⟩ ≃ₜ
      ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
  (ReducedSuspension.mapHomeomorph Homeomorph.ulift rfl).trans
    ((sphereSuspensionHomeomorph n).trans Homeomorph.ulift.symm)

private lemma uliftSphereSuspensionHomeomorph_basepoint (n : ℕ) :
    uliftSphereSuspensionHomeomorph.{u} n ReducedSuspension.basepoint = ⟨sphereNorthPole (n + 1)⟩ :=
  congrArg ULift.up <| (congrArg (sphereSuspensionHomeomorph n)
    (ReducedSuspension.mapHomeomorph_basepoint _ _)).trans (sphereSuspensionHomeomorph_basepoint n)

/-- **The reduced suspension of `Sⁿ` is `Sⁿ⁺¹`** in the pointed homotopy category of pointed CW
complexes, for every `n ≥ 0`. It is the class of the based homeomorphism
`ΣSⁿ ≃ₜ Sⁿ⁺¹` sending `[x, t]` to the image of `(x, t)` under the suspension map
(`TauCeti.sphereSuspensionMap`, or `TauCeti.zeroSphereSuspensionMap` for `n = 0`). -/
def reducedSuspensionSphereIso (n : ℕ) : reducedSuspension.obj (sphere.{u} n) ≅ sphere (n + 1) :=
  isoOfHomeomorph (uliftSphereSuspensionHomeomorph n) (uliftSphereSuspensionHomeomorph_basepoint n)

end PointedCWHomotopyCat

end TauCeti
