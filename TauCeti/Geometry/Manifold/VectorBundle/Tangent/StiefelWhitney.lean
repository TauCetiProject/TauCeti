/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.VectorBundle.Projectivization.Isomorphism
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Stiefel–Whitney classes of the tangent bundle

Let `M` be a compact `C¹` manifold modelled on a finite-dimensional real normed space `E`. Its
tangent bundle has no inner products of its own, so its Stiefel–Whitney classes
`wᵢ(TM) ∈ Hⁱ(M; 𝔽₂)` are read through a continuous Riemannian metric `g`: they are the classes
`TauCeti.stiefelWhitneyClass` of the copy `TauCeti.WithFiberMetric g` of the tangent bundle on
which `g` is the inner product, with the projectivization formed on the Euclidean space
`ℝⁿ`, `n = dim M` (`TauCeti.tangentStiefelWhitneyClass`). They do not depend on the metric
(`TauCeti.tangentStiefelWhitneyClass_eq`): any two continuous Riemannian metrics give the same
classes, so `wᵢ(TM)` involves no choice of metric.

These are the classes entering the Viterbo isomorphism with DG coefficients for the cotangent
bundle of `M`: the sign system `σ` of its degree-zero twist `η₀` is the pairing of `w₂(TM)` with
the tori swept out by loops of free loops. Besides the independence of the metric, this file
records:

* `w₀(TM) = 1` (`TauCeti.tangentStiefelWhitneyClass_zero`), and `wᵢ(TM) = 0` above the dimension
  of `M` (`TauCeti.tangentStiefelWhitneyClass_eq_zero_of_finrank_lt`); in particular `w₂(TM) = 0`
  for a manifold of dimension at most one;
* `wᵢ(TM) = 0` in positive degrees when the tangent bundle has a continuous orthonormal frame for
  `g`, that is, continuous linear isometries `T_x M ≃ F` onto a fixed inner product space
  (`TauCeti.tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`), the case of the tangent
  bundle of `TauCeti.stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`.

## Main definitions

* `TauCeti.tangentStiefelWhitneyClass g i`: the Stiefel–Whitney class `wᵢ(TM)`, computed with the
  continuous Riemannian metric `g`.

## Main results

* `TauCeti.tangentStiefelWhitneyClass_eq`: `wᵢ(TM)` does not depend on the metric.
* `TauCeti.tangentStiefelWhitneyClass_zero`: `w₀(TM) = 1`.
* `TauCeti.tangentStiefelWhitneyClass_eq_zero_of_finrank_lt`: `wᵢ(TM) = 0` for `i > dim M`.
* `TauCeti.tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`: `wᵢ(TM) = 0` for `i > 0`
  when `TM` has a continuous orthonormal frame.
* `TauCeti.singularCohomologyMap_tangentStiefelWhitneyClass_of_isLocalDiffeomorph`:
  `f^* wᵢ(TM) = wᵢ(TN)` for a local diffeomorphism `f : N → M`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §4 (the axioms, and the vanishing for trivial bundles) and
  §11 (the Stiefel–Whitney classes of a manifold).
-/

public section

noncomputable section

open Bundle Module CategoryTheory MonoidalCategory
open scoped Manifold EuclideanSpace

namespace TauCeti

variable {M E H : Type} [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type))

/-- The `i`-th **Stiefel–Whitney class** `wᵢ(TM) ∈ Hⁱ(M; 𝔽₂)` of the tangent bundle of a compact
`C¹` manifold `M`, computed with the continuous Riemannian metric `g`: the class
`TauCeti.stiefelWhitneyClass` of the tangent bundle carrying the inner product `g`
(`TauCeti.WithFiberMetric g`), with the projectivization formed on `ℝⁿ`, `n = dim M`. -/
def tangentStiefelWhitneyClass (i : ℕ) :
    (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) i :=
  stiefelWhitneyClass E (WithFiberMetric g) (EuclideanSpace ℝ (Fin (finrank ℝ E))) i

theorem tangentStiefelWhitneyClass_def (i : ℕ) :
    tangentStiefelWhitneyClass g i =
      stiefelWhitneyClass E (WithFiberMetric g) (EuclideanSpace ℝ (Fin (finrank ℝ E))) i :=
  (rfl)

/-- **The Stiefel–Whitney classes of the tangent bundle do not depend on the metric.** Any two
continuous Riemannian metrics `g` and `h` on `TM` give the same class `wᵢ(TM)`. -/
theorem tangentStiefelWhitneyClass_eq
    (h : ContinuousRiemannianMetric E (TangentSpace I : M → Type)) (i : ℕ) :
    tangentStiefelWhitneyClass g i = tangentStiefelWhitneyClass h i :=
  stiefelWhitneyClass_withFiberMetric_eq g h i

/-- The Stiefel–Whitney class `w₀(TM)` is the unit `1 ∈ H⁰(M; 𝔽₂)`. -/
@[simp]
theorem tangentStiefelWhitneyClass_zero :
    tangentStiefelWhitneyClass g 0 = (TopCat.of M).singularCohomologyZeroOne :=
  stiefelWhitneyClass_zero

/-- The Stiefel–Whitney classes of the tangent bundle vanish above the dimension of the manifold.
-/
theorem tangentStiefelWhitneyClass_eq_zero_of_finrank_lt {i : ℕ} (h : finrank ℝ E < i) :
    tangentStiefelWhitneyClass g i = 0 :=
  stiefelWhitneyClass_eq_zero_of_finrank_lt h

/-- **A tangent bundle with a continuous orthonormal frame has vanishing Stiefel–Whitney classes
in positive degrees.** If continuous linear isometries `Φ x : T_x M ≃ F`, for the metric `g`, onto
a fixed inner product space `F` vary continuously on the tangent bundle, then `wᵢ(TM) = 0` for
`i ≠ 0`: the tangent bundle is isometric to the trivial bundle `M × F`, whose classes vanish in
positive degrees. -/
theorem tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : ∀ x : M, WithFiberMetric g x ≃ₗᵢ[ℝ] F)
    (hΦ : Continuous fun v : TotalSpace E (WithFiberMetric g) ↦ Φ v.proj v.snd)
    {i : ℕ} (hi : i ≠ 0) : tangentStiefelWhitneyClass g i = 0 :=
  stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv Φ hΦ hi

/-- **Naturality of the Stiefel–Whitney classes of tangent bundles under local diffeomorphisms**:
if `f : N → M` is a `C¹` local diffeomorphism of compact manifolds, for instance the inclusion of a
union of components or a finite covering, then `f^* wᵢ(TM) = wᵢ(TN)`. -/
theorem singularCohomologyMap_tangentStiefelWhitneyClass_of_isLocalDiffeomorph
    {N H' : Type} [TopologicalSpace N] [CompactSpace N] [TopologicalSpace H'] [ChartedSpace H' N]
    {J : ModelWithCorners ℝ E H'} [IsManifold J 1 N]
    (h : ContinuousRiemannianMetric E (TangentSpace J : N → Type)) {f : C(N, M)}
    (hf : IsLocalDiffeomorph J I 1 f) (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) i (tangentStiefelWhitneyClass g i) =
      tangentStiefelWhitneyClass h i :=
  singularCohomologyMap_stiefelWhitneyClass_withFiberMetric_of_continuousLinearEquiv h g
    (Φ := fun x ↦ (hf x).mfderivToContinuousLinearEquiv one_ne_zero)
    (ContMDiff.continuous_tangentMap hf.contMDiff le_rfl) i

end TauCeti
