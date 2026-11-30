/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology

/-!
# The smooth topology of the trivial representation

For the trivial representation of a real Lie group `G` on a normed space `V`, every vector is
smooth (`ContRepresentation.lieSmoothVectors_trivial`) and every nonempty word acts by zero, so
every word seminorm is the norm, `P_k = ‖·‖` (`ContRepresentation.wordSeminorm_trivial`). Hence the
inclusion of the smooth vectors into `V` is an isomorphism of topological vector spaces: the
smooth topology of the trivial representation is the norm topology.

## Main definitions

* `ContRepresentation.LieSmoothSpace.trivialEquiv`: for the trivial representation, the inclusion
  `LieSmoothSpace I (trivial 𝕜 G V) X ≃L[𝕜] V`.

## Main results

* `ContRepresentation.LieSmoothSpace.seminormFamily_trivial`: every word seminorm of the trivial
  representation is the norm.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.4.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContRepresentation

namespace LieSmoothSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [BoundarylessManifold I G]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {ι : Type*} [Fintype ι]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (𝕜 V) in
/-- **The smooth topology of the trivial representation is the norm topology.** For the trivial
representation every vector is smooth and every word seminorm is the norm, so the inclusion of
`LieSmoothSpace I (trivial 𝕜 G V) X` into `V` is an isomorphism of topological vector spaces. -/
def trivialEquiv (X : ι → LeftInvariantDerivation I G) :
    LieSmoothSpace I (trivial 𝕜 G V) X ≃L[𝕜] V where
  toLinearEquiv := (linearEquiv I (trivial 𝕜 G V) X).trans
    (LinearEquiv.ofTop _ (lieSmoothVectors_trivial I))
  continuous_toFun := (inclusion I (trivial 𝕜 G V) X).continuous.congr fun v ↦ by
    simp [linearEquiv_apply]
  continuous_invFun :=
    WithSeminorms.continuous_normedSpace_dom V (withSeminorms I (trivial 𝕜 G V) X)
      ((linearEquiv I (trivial 𝕜 G V) X).trans
        (LinearEquiv.ofTop _ (lieSmoothVectors_trivial I))).symm.toLinearMap
      fun k ↦ ⟨1, fun v ↦ by simp [linearEquiv_symm_apply]⟩

variable (X : ι → LeftInvariantDerivation I G)

/-- `trivialEquiv` is the inclusion of the smooth vectors. -/
@[simp]
theorem trivialEquiv_apply (v : LieSmoothSpace I (trivial 𝕜 G V) X) :
    trivialEquiv 𝕜 V X v = v.toSmooth := by
  simp [trivialEquiv, linearEquiv_apply]

/-- The inverse of `trivialEquiv` sees every vector as a smooth vector. -/
@[simp]
theorem toSmooth_trivialEquiv_symm_apply (v : V) :
    ((trivialEquiv 𝕜 V X).symm v).toSmooth = v := by
  simpa only [trivialEquiv_apply] using (trivialEquiv 𝕜 V X).apply_symm_apply v

/-- For the trivial representation, every word seminorm `P_k` on `LieSmoothSpace` is the norm. -/
theorem seminormFamily_trivial (k : ℕ) (v : LieSmoothSpace I (trivial 𝕜 G V) X) :
    seminormFamily I (trivial 𝕜 G V) X k v = ‖trivialEquiv 𝕜 V X v‖ := by
  simp

end LieSmoothSpace

end ContRepresentation
