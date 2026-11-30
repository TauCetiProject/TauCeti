/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Seminorm

/-!
# Frame derivatives of orbit maps of smooth vectors

Let `π` be a continuous representation of a real Lie group `G` on a normed space `V`, and let
`X : ι → LeftInvariantDerivation I G` be a family of left-invariant derivations. For a smooth
vector `v`, the iterated derivatives of the orbit map `g ↦ π g v` along the left-invariant vector
fields of `X` (`TauCeti.frameDerivWord`) are the orbit maps of the derived actions
`dπ(X_w) v = ContRepresentation.wordAction I π X w v` of words.

## Main results

* `ContRepresentation.frameDerivWord_orbit`: `L_w (g ↦ π g v) = (g ↦ π g (dπ(X_w) v))`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V}
  {ι : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Frame derivatives of orbit maps.** The iterated derivatives of the orbit map
`g ↦ π g v` of a smooth vector along the left-invariant vector fields of a family `X` of
left-invariant derivations are the orbit maps of the derived actions `dπ(X_w) v` of words. -/
theorem frameDerivWord_orbit [BoundarylessManifold I G]
    (X : ι → LeftInvariantDerivation I G) (w : List ι)
    (v : lieSmoothVectors I π) :
    frameDerivWord I (fun j ↦ mulInvariantVectorField
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (X j))) w (fun g ↦ π g (v : V)) =
      fun g ↦ π g (wordAction I π X w v : V) := by
  induction w with
  | nil =>
    rw [frameDerivWord_nil, wordAction_nil, one_apply_eq_self]
  | cons j w ih =>
    rw [frameDerivWord_cons, ih]
    funext g
    rw [frameDeriv_apply,
      ← ((mem_lieSmoothVectors I π).1 (wordAction I π X w v).property).apply_lieDerivative,
      wordAction_cons, mul_apply_eq_comp, coe_lieSmoothVectorsDerivative_apply]

end ContRepresentation
