/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Complex
public import TauCeti.AlgebraicTopology.Sphere.ReducedSuspension
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
public import TauCeti.Topology.CWComplex.Classical.ULift

/-!
# Spheres in the pointed homotopy category of pointed CW complexes

The **pointed sphere** `Sⁿ` (`TauCeti.BasedTopologicalSpace.sphere n`) is Mathlib's `n`-sphere
`TopCat.sphere n`, the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))` lifted to an arbitrary
universe, based at its north pole `e_last` (`TauCeti.sphereNorthPole`). The homeomorphism
`TauCeti.BasedTopologicalSpace.sphereHomeomorph` lowers it back to the unit sphere. It is a pointed
CW complex (`TauCeti.BasedTopologicalSpace.isPointedCW_sphere`): the sphere has a CW structure with
one `0`-cell, at a pole, and one `n`-cell (`TauCeti.sphereSpaceCWComplex`), and a homeomorphism of
the sphere moving that pole to the north pole carries it to a CW structure in which the north pole
is a `0`-cell.

In the pointed homotopy category of pointed CW complexes, the reduced suspension of `Sⁿ` is
`Sⁿ⁺¹` (`TauCeti.PointedCWHomotopyCat.sphereReducedSuspensionIso`), for every `n ≥ 0`, through
the based homeomorphism `TauCeti.BasedTopologicalSpace.sphereReducedSuspensionHomeomorph`, the
homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` of unit spheres `TauCeti.sphereReducedSuspensionHomeomorph` lifted to
the pointed spheres. Iterating the suspension isomorphisms of a reduced cohomology theory along
these isomorphisms computes its values on spheres from its values on `S⁰`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (the CW structure
  of `Sⁿ` and `ΣSⁿ = Sⁿ⁺¹`).
-/

public section

noncomputable section

universe u

open CategoryTheory Metric Set Topology Topology.RelCWComplex
open scoped unitInterval

namespace TauCeti

namespace BasedTopologicalSpace

/-- The **pointed `n`-sphere**: Mathlib's `n`-sphere `TopCat.sphere n`, the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))` lifted to the universe `u`, based at its north pole. -/
abbrev sphere (n : ℕ) : BasedTopologicalSpace.{u} :=
  -- `TopCat.sphere n` is by definition `ULift (Metric.sphere …)`, so the basepoint is a lift.
  ⟨TopCat.sphere.{u} n, ⟨sphereNorthPole n⟩⟩

/-- The pointed `n`-sphere is homeomorphic to the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`:
its carrier `TopCat.sphere n` is by definition the universe lift of that sphere, and this is the
lowering homeomorphism. -/
def sphereHomeomorph (n : ℕ) :
    (sphere.{u} n).carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Homeomorph.ulift

/-- The homeomorphism `TauCeti.BasedTopologicalSpace.sphereHomeomorph` sends the basepoint to the
north pole. -/
@[simp]
lemma sphereHomeomorph_basepoint (n : ℕ) :
    sphereHomeomorph.{u} n (sphere n).basepoint = sphereNorthPole n :=
  (rfl)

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
    (Homeomorph.ulift.trans (r.trans (sphereHomeomorph n).symm))
    ((sphereHomeomorph n).symm_apply_eq.2 (hr.trans (sphereHomeomorph_basepoint.{u} n).symm))

/-- The based homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` of pointed spheres, for every `n ≥ 0`: the homeomorphism
`TauCeti.sphereReducedSuspensionHomeomorph` of the unit spheres, transported along
`TauCeti.BasedTopologicalSpace.sphereHomeomorph`. -/
def sphereReducedSuspensionHomeomorph (n : ℕ) :
    (reducedSuspension.obj (sphere.{u} n)).carrier ≃ₜ (sphere.{u} (n + 1)).carrier :=
  (ReducedSuspension.congr (sphereHomeomorph n) (sphereHomeomorph_basepoint n)).trans
    ((TauCeti.sphereReducedSuspensionHomeomorph n).trans (sphereHomeomorph (n + 1)).symm)

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` of pointed spheres sends `[x, t]` to the image of `(x, t)`
under `TauCeti.sphereReducedSuspensionHomeomorph`. -/
lemma sphereReducedSuspensionHomeomorph_mk (n : ℕ) (p : (sphere.{u} n).carrier × I) :
    sphereReducedSuspensionHomeomorph n (ReducedSuspension.mk p) =
      (sphereHomeomorph (n + 1)).symm (TauCeti.sphereReducedSuspensionHomeomorph n
        (ReducedSuspension.mk (sphereHomeomorph n p.1, p.2))) := by
  rw [sphereReducedSuspensionHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    ReducedSuspension.congr_mk]

/-- The homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` of pointed spheres preserves the basepoints. -/
@[simp]
lemma sphereReducedSuspensionHomeomorph_basepoint (n : ℕ) :
    sphereReducedSuspensionHomeomorph.{u} n ReducedSuspension.basepoint =
      (sphere (n + 1)).basepoint :=
  (sphereHomeomorph (n + 1)).symm_apply_eq.2 <|
    ((congrArg (TauCeti.sphereReducedSuspensionHomeomorph n)
      (ReducedSuspension.congr_basepoint _ _)).trans
        (TauCeti.sphereReducedSuspensionHomeomorph_basepoint n)).trans
        (sphereHomeomorph_basepoint.{u} (n + 1)).symm

end BasedTopologicalSpace

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

/-- The pointed `n`-sphere, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev sphere (n : ℕ) : PointedCWHomotopyCat.{u} :=
  of (BasedTopologicalSpace.sphere n) (isPointedCW_sphere n)

/-- **The reduced suspension of `Sⁿ` is `Sⁿ⁺¹`** in the pointed homotopy category of pointed CW
complexes, for every `n ≥ 0`. It is the class of the based homeomorphism
`TauCeti.BasedTopologicalSpace.sphereReducedSuspensionHomeomorph`, sending `[x, t]` to the image of
`(x, t)` under the suspension map (`TauCeti.sphereSuspensionMap`, or
`TauCeti.zeroSphereSuspensionMap` for `n = 0`). -/
def sphereReducedSuspensionIso (n : ℕ) : reducedSuspension.obj (sphere.{u} n) ≅ sphere (n + 1) :=
  isoOfHomeo (BasedTopologicalSpace.sphereReducedSuspensionHomeomorph n)
    (BasedTopologicalSpace.sphereReducedSuspensionHomeomorph_basepoint n)

@[simp]
lemma sphereReducedSuspensionIso_hom (n : ℕ) :
    (sphereReducedSuspensionIso.{u} n).hom =
      homMk ⟨⟨BasedTopologicalSpace.sphereReducedSuspensionHomeomorph n,
        (BasedTopologicalSpace.sphereReducedSuspensionHomeomorph n).continuous⟩,
        BasedTopologicalSpace.sphereReducedSuspensionHomeomorph_basepoint n⟩ :=
  isoOfHomeo_hom _ _

@[simp]
lemma sphereReducedSuspensionIso_inv (n : ℕ) :
    (sphereReducedSuspensionIso.{u} n).inv =
      homMk ⟨⟨(BasedTopologicalSpace.sphereReducedSuspensionHomeomorph n).symm,
        (BasedTopologicalSpace.sphereReducedSuspensionHomeomorph n).symm.continuous⟩,
        (BasedTopologicalSpace.sphereReducedSuspensionHomeomorph n).symm_apply_eq.2
          (BasedTopologicalSpace.sphereReducedSuspensionHomeomorph_basepoint n).symm⟩ :=
  isoOfHomeo_inv _ _

end PointedCWHomotopyCat

end TauCeti
