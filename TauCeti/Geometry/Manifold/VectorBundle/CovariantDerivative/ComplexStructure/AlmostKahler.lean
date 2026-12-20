/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.QuasiKahler
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ComplexStructure

/-!
# The covariant derivative of an almost complex structure with closed Kähler form

Let `J` be an almost complex structure on a Riemannian manifold with Kähler form
`φ(a, b) = ⟪J a, b⟫`, and let `∇` be a metric connection on the tangent bundle, torsion free at
the point considered, such as the Levi-Civita connection. The covariant derivative `∇J` is the
intrinsic torsion of `J`: it vanishes exactly when `J` is parallel. When `φ` is closed, as on an
almost Kähler manifold, `∇J` satisfies

`(∇_{J a} J) (J b) = -(∇_a J) b`

for all tangent vectors `a`, `b`
(`CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`). In Gray and
Hervella's classification of almost Hermitian structures this is the defining identity of the
quasi-Kähler class `W₁ ⊕ W₂`, which contains the almost Kähler class `W₂`. Equivalently,
`(∇_{J a} J) b = -J ((∇_a J) b)`
(`CovariantDerivative.IsMetricCompatible.hom_apply_apply_anticomm_left_of_mextDeriv_eq_zero`):
`∇J` anticommutes with `J` in its first slot, as it does in its second
(`CovariantDerivative.hom_apply_apply_anticomm`). No integrability of `J` is used, and no
orthogonality of `J` beyond the skew-symmetry of `J` that the alternating form `φ` forces. The
statements for the Levi-Civita connection of an almost Kähler manifold are
`TauCeti.SmoothAlmostComplexStructure.hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero`
and its anticommutation form, in `TauCeti.Geometry.Symplectic.Manifold.Kahler.Connection`.

The proof is linear algebra at the point
(`TauCeti.apply_apply_eq_neg_of_skew_of_sq_neg_id_of_cyclic`), applied to
`T(a, b, c) = ⟪(∇_a J) b, c⟫ = (∇_a φ)(b, c)`. Since `J² = -1`, each `∇_a J` anticommutes with
`J`, and at a torsion-free point `dφ` is the alternation of `∇φ`
(`CovariantDerivative.mextDeriv_apply_two_of_torsion_eq_zero`). Since each `∇_a φ` is alternating,
`dφ = 0` is the cyclic identity `T(a, b, c) + T(b, c, a) + T(c, a, b) = 0`.

## Main results

* `CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`:
  `(∇_{J a} J) (J b) = -(∇_a J) b` when the Kähler form is closed.
* `CovariantDerivative.IsMetricCompatible.hom_apply_apply_anticomm_left_of_mextDeriv_eq_zero`:
  `(∇_{J a} J) b = -J ((∇_a J) b)`.

## References

* A. Gray and L. M. Hervella, *The sixteen classes of almost Hermitian manifolds and their linear
  invariants*, Ann. Mat. Pura Appl. 123 (1980), 35–58 (the classes `W₁ ⊕ W₂` and `W₂`).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Chapter IX, §4
  (the covariant derivative of an almost complex structure in terms of `dω`).
-/

public section

open Bundle Filter
open ContinuousLinearMap (apply_apply_eq_neg_of_comp_eq_neg_id)
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {x : M}
  {J : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {φ : TauCeti.RoughForm I M ℝ 2}

/-- **The quasi-Kähler identity.** Let `∇` be a metric connection on the tangent bundle, torsion
free at `x`, and `J` an almost complex structure whose Kähler form `φ(a, b) = ⟪J a, b⟫` near `x`
is closed at `x`. Then `(∇_{J a} J) (J b) = -(∇_a J) b`. -/
theorem IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero
    (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x)
    (hJ₂ : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    (a b : TangentSpace I x) :
    covT.hom covT J x (J x a) (J x b) = -covT.hom covT J x a b := by
  -- `J x` is skew-symmetric, as `φ x` is alternating.
  have hJskew (v w : TangentSpace I x) : ⟪J x v, w⟫ = -⟪v, J x w⟫ := by
    have h := (φ x).apply_vecCons_swap v w
    rw [hφJ.self_of_nhds, hφJ.self_of_nhds] at h
    rw [real_inner_comm (J x w) v]
    linarith
  -- `(∇_u φ)(v, w) = ⟪(∇_u J) v, w⟫`.
  have hT (u v w : TangentSpace I x) :
      covT.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x u ![v, w] =
        ⟪covT.hom covT J x u v, w⟫ :=
    hcovT.continuousAlternatingMap_apply_eq_inner_hom_apply hJ hφ hφJ u v w
  refine TauCeti.apply_apply_eq_neg_of_skew_of_sq_neg_id_of_cyclic hJskew
    (apply_apply_eq_neg_of_comp_eq_neg_id (hJ₂ x)) (fun u v ↦ hom_apply_apply_anticomm hJ hJ₂ u v)
    (fun u v w ↦ ?_) a b
  -- `dφ = 0` at a torsion-free point is the cyclic identity, as each `∇_u φ` is alternating.
  have h := covT.mextDeriv_apply_two_of_torsion_eq_zero htor hφ u v w
  rw [hdφ, ContinuousAlternatingMap.apply_vecCons_swap
      (covT.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x v) w u, hT, hT, hT] at h
  rw [FunLike.coe_zero, Pi.zero_apply] at h
  linarith

/-- **The quasi-Kähler identity, anticommutation form.** Under the hypotheses of
`CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`,
`(∇_{J a} J) b = -J ((∇_a J) b)`: the derivative `∇J` anticommutes with `J` in its first slot, as
it does in its second (`CovariantDerivative.hom_apply_apply_anticomm`). -/
theorem IsMetricCompatible.hom_apply_apply_anticomm_left_of_mextDeriv_eq_zero
    (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x)
    (hJ₂ : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    (a b : TangentSpace I x) :
    covT.hom covT J x (J x a) b = -J x (covT.hom covT J x a b) := by
  have h := hcovT.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero htor hJ hJ₂ hφ hφJ hdφ a (J x b)
  rwa [apply_apply_eq_neg_of_comp_eq_neg_id (hJ₂ x), map_neg, neg_inj,
    hom_apply_apply_anticomm hJ hJ₂] at h

end CovariantDerivative
