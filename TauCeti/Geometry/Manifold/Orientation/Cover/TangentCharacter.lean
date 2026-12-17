/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The orientation character of a manifold and orientation-reversing loops

Let `M` be a `C¹` manifold modelled on a finite-dimensional real normed space `E`, with
`I : ModelWithCorners ℝ E H`. The orientation character of `M` at `x : M` is the orientation
character of its tangent bundle:
`w₁ : π₁(M, x) →* ℤˣ`, sending a loop to the sign of the permutation of the two orientations of
`TₓM` obtained by continuing them around the loop (lifting it to the orientation double cover).
All declarations below are in the `TauCeti.Manifold.OrientationCover` namespace; the main results
are:

* `orientable_iff_tangentOrientationCharacter_eq_one`:
  a connected manifold is orientable (`TauCeti.Orientable I M`) exactly when its tangent
  orientation character is trivial.
* `not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one`:
  if `M` is connected, non-orientability is equivalent to the existence of a fundamental group
  element with orientation character `-1`. This is the loop-existence input to the
  odd-dimensional orientation argument.
* `not_joined_const_of_tangentOrientationCharacter_eq_neg_one`:
  a loop with orientation character `-1` is not freely homotopic to a constant loop, so its free
  homotopy class is nontrivial.
* `not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one`:
  the same statement for an arbitrary free loop `f : C(S¹, M)`; the invariance of the free-loop
  orientation character under free homotopy is
  `TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined`.

The orientation character is `TauCeti.VectorBundleOrientationCover.orientationCharacter` for the
tangent bundle `TangentSpace I` of the manifold. The relation with the sign of the holonomy
determinant of a closed geodesic is proved in
`TauCeti/Geometry/Manifold/Riemannian/Geodesic/Holonomy.lean`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients
  and the orientation character).
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section


namespace TauCeti.Manifold.OrientationCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The **orientation character of the manifold `M` at `x`**: the orientation character of the
tangent bundle. It is a homomorphism `π₁(M, x) →* ℤˣ`. -/
abbrev tangentOrientationCharacter (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (x : M) :
    FundamentalGroup M x →* ℤˣ :=
  TauCeti.VectorBundleOrientationCover.orientationCharacter E
    (fun x : M => TangentSpace I x)
    (Fintype.card_fin (Module.finrank ℝ E)) x

/-- **Orientability is triviality of the orientation character.** A connected manifold is
orientable exactly when its tangent orientation character is trivial. -/
theorem orientable_iff_tangentOrientationCharacter_eq_one [ConnectedSpace M] (x : M) :
    TauCeti.Orientable I M ↔ tangentOrientationCharacter I x = 1 := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  exact (TauCeti.orientable_iff_nonempty_vectorBundleOrientation (I := I) (M := M)).trans
    (TauCeti.VectorBundleOrientation.nonempty_iff_orientationCharacter_eq_one
      (Fintype.card_fin (Module.finrank ℝ E)) x)

/-- **Orientability forces the orientation character to be trivial.** An orientable manifold has
orientation character `1` on every loop. -/
theorem tangentOrientationCharacter_eq_one_of_orientable (h : TauCeti.Orientable I M)
    (x : M) (g : FundamentalGroup M x) :
    tangentOrientationCharacter I x g = 1 := by
  obtain ⟨o⟩ := (TauCeti.orientable_iff_nonempty_vectorBundleOrientation (I := I) (M := M)).mp h
  exact o.orientationCharacter_eq_one (hι := Fintype.card_fin (Module.finrank ℝ E)) (b := x) g

/-- **A manifold is non-orientable exactly when an orientation-reversing loop exists.** -/
theorem not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one
    [ConnectedSpace M] (x : M) :
    ¬ TauCeti.Orientable I M ↔
      ∃ g : FundamentalGroup M x, tangentOrientationCharacter I x g = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne : tangentOrientationCharacter I x ≠ 1 := by
      intro h1
      exact h ((orientable_iff_tangentOrientationCharacter_eq_one x).mpr h1)
    by_contra hnone
    apply hne
    refine MonoidHom.ext fun g => ?_
    rcases Int.units_eq_one_or (tangentOrientationCharacter I x g) with h1 | h1
    · simpa using h1
    · exact (hnone ⟨g, h1⟩).elim
  rintro ⟨g, hg⟩ hO
  have h1 := tangentOrientationCharacter_eq_one_of_orientable hO x g
  rw [h1] at hg
  exact (neg_units_ne_self (1 : ℤˣ)) hg.symm

/-! ### Nontriviality of the free homotopy class -/

/-- The free-loop orientation character of `γ.toCircle` is the tangent orientation character of
the based homotopy class of `γ`. -/
lemma freeLoopOrientationCharacter_toCircle_eq_tangentOrientationCharacter {x : M} (γ : Path x x) :
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) γ.toCircle =
      tangentOrientationCharacter I x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  rw [TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle]

/-- **An orientation-reversing free loop is not freely homotopic to a constant loop.** The free
loop `f` is not joined in `C(S¹, M)` to any constant loop. -/
theorem not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one {f : C(Circle, M)}
    (hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1)
    (y : M) : ¬ Joined f (ContinuousMap.const Circle y) := by
  intro h
  have hfree :
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) f =
        TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
          (fun x : M => TangentSpace I x)
          (Fintype.card_fin (Module.finrank ℝ E)) (ContinuousMap.const Circle y) :=
    TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined
      (Fintype.card_fin (Module.finrank ℝ E)) h
  rw [hf, TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_const] at hfree
  exact (neg_units_ne_self (1 : ℤˣ)) hfree

/-- **An orientation-reversing loop is not freely homotopic to a constant loop.** The free loop
`γ.toCircle` is not joined in `C(S¹, M)` to any constant loop. -/
theorem not_joined_const_of_tangentOrientationCharacter_eq_neg_one {x : M} (γ : Path x x)
    (hγ : tangentOrientationCharacter I x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = -1)
    (y : M) : ¬ Joined γ.toCircle (ContinuousMap.const Circle y) := by
  have hf : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E))
      γ.toCircle = -1 := by
    rw [freeLoopOrientationCharacter_toCircle_eq_tangentOrientationCharacter]
    exact hγ
  exact not_joined_const_of_freeLoopOrientationCharacter_eq_neg_one (I := I) hf y

end TauCeti.Manifold.OrientationCover
