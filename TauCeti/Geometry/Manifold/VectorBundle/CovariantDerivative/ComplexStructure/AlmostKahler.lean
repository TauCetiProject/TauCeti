/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# The covariant derivative of an almost complex structure with closed Kähler form

Let `J` be an orthogonal almost complex structure on a Riemannian manifold, with Kähler form
`ω(a, b) = ⟪J a, b⟫`, and let `∇` be a metric connection on the tangent bundle, torsion free at
the point considered, such as the Levi-Civita connection. The covariant derivative `∇J` is the
intrinsic torsion of `J`: it vanishes exactly when `J` is parallel. When `ω` is closed, as on an
almost Kähler manifold, `∇J` satisfies

`(∇_{J a} J) (J b) = -(∇_a J) b`

for all tangent vectors `a`, `b`
(`CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`). In Gray and
Hervella's classification of almost Hermitian structures this is the defining identity of the
quasi-Kähler class `W₁ ⊕ W₂`, which contains the almost Kähler class `W₂`. Equivalently,
`(∇_{J a} J) b = -J ((∇_a J) b)`
(`CovariantDerivative.IsMetricCompatible.hom_apply_anticomm_of_mextDeriv_eq_zero`): `∇J`
anticommutes with `J` in both slots. Along a complex line, the two derivatives of `J` that enter
second-order identities of complex analysis then cancel. For instance they drop out of the
Kähler identity for `d d*(f ω)` on an almost Kähler four-manifold, which then reads as on a
Kähler surface
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`mextDerivₗ_codifferential_funSMulₗ_kahlerTwoForm_apply_self`). No integrability of `J` is used.

The proof is linear algebra at the point
(`TauCeti.apply_apply_eq_neg_of_inner_add_inner_add_inner`).
Put `T(a, b, c) = ⟪(∇_a J) b, c⟫ = (∇_a ω)(b, c)`. Since `J² = -1`, each `∇_a J` anticommutes
with `J` (`CovariantDerivative.hom_apply_apply_anticomm`), and since `J` is skew-adjoint this gives
`T(a, J b, J c) = -T(a, b, c)`. At a torsion-free point `dω` is the alternation of `∇ω`
(`CovariantDerivative.mextDeriv_apply_two_of_torsion_eq_zero`), and since each `∇_a ω` is
alternating, `dω = 0` is the cyclic identity `T(a, b, c) + T(b, c, a) + T(c, a, b) = 0`. Adding
the cyclic identity at `(J a, J b, c)` to the one at `(a, b, c)` shows that
`S(a, b, c) = T(a, b, c) + T(J a, J b, c)` satisfies `S(a, b, c) = -S(b, c, a)`, and applying this
three times gives `S = 0`.

## Main results

* `TauCeti.apply_apply_eq_neg_of_inner_add_inner_add_inner`: the pointwise algebra.
* `CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`:
  `(∇_{J a} J) (J b) = -(∇_a J) b` when the Kähler form is closed.
* `CovariantDerivative.IsMetricCompatible.hom_apply_anticomm_of_mextDeriv_eq_zero`:
  `(∇_{J a} J) b = -J ((∇_a J) b)`.
* `TauCeti.SmoothAlmostComplexStructure.hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.hom_apply_anticomm_of_mextDerivₗ_kahlerTwoForm_eq_zero`:
  the two forms of the identity for the Levi-Civita connection of an almost Kähler manifold.

## References

* A. Gray and L. M. Hervella, *The sixteen classes of almost Hermitian manifolds and their linear
  invariants*, Ann. Mat. Pura Appl. 123 (1980), 35–58 (the classes `W₁ ⊕ W₂` and `W₂`).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Chapter IX, §4
  (the covariant derivative of an almost complex structure in terms of `dω`).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The quasi-Kähler identity, pointwise.** Let `J` be a skew-adjoint map of a real inner
product space with `J² = -1`, and let `A` be a family of maps anticommuting with `J`,
`A a (J b) = -J (A a b)`, whose trilinear form `⟪A a b, c⟫` has vanishing cyclic sums. Then
`A (J a) (J b) = -A a b`. For `A a = ∇_a J`, the anticommutation comes from `J² = -1` and the
cyclic identity from the closedness of the Kähler form. -/
theorem apply_apply_eq_neg_of_inner_add_inner_add_inner {J : V → V}
    (hJ : ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫) (hJ₂ : ∀ v, J (J v) = -v) {A : V → V → V}
    (hA : ∀ a b, A a (J b) = -J (A a b))
    (hcyc : ∀ a b c, ⟪A a b, c⟫ + ⟪A b c, a⟫ + ⟪A c a, b⟫ = 0) (a b : V) :
    A (J a) (J b) = -A a b := by
  -- `J` moves from the second slot of `T(a, b, c) = ⟪A a b, c⟫` to the third.
  have h₁ (x y z : V) : ⟪A x (J y), z⟫ = ⟪A x y, J z⟫ := by
    rw [hA, inner_neg_left, hJ, neg_neg]
  have h₂ (x y z : V) : ⟪A x (J y), J z⟫ = -⟪A x y, z⟫ := by
    rw [h₁, hJ₂, inner_neg_right]
  -- `S(x, y, z) = T(x, y, z) + T(J x, J y, z)` satisfies `S(x, y, z) = -S(y, z, x)`.
  have hS (x y z : V) :
      (⟪A x y, z⟫ + ⟪A (J x) (J y), z⟫) + (⟪A y z, x⟫ + ⟪A (J y) (J z), x⟫) = 0 := by
    have c₁ := hcyc x y z
    have c₂ := hcyc (J x) (J y) z
    rw [h₂, ← h₁] at c₂
    linarith
  refine ext_inner_right ℝ fun c ↦ ?_
  have e₁ := hS a b c
  have e₂ := hS b c a
  have e₃ := hS c a b
  rw [inner_neg_left]
  linarith

end TauCeti

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {x : M}
  {J : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {φ : TauCeti.RoughForm I M ℝ 2}

/-- **The quasi-Kähler identity.** Let `∇` be a metric connection on the tangent bundle, torsion
free at `x`, and `J` an almost complex structure, orthogonal at `x`, whose Kähler form
`φ(a, b) = ⟪J a, b⟫` near `x` is closed at `x`. Then `(∇_{J a} J) (J b) = -(∇_a J) b`. -/
theorem IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero
    (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x)
    (hJ₂ : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    (hJo : ∀ a b, ⟪J x a, J x b⟫ = ⟪a, b⟫)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    (a b : TangentSpace I x) :
    covT.hom covT J x (J x a) (J x b) = -covT.hom covT J x a b := by
  have hJJ := apply_apply_eq_neg_of_comp_eq_neg_id (hJ₂ x)
  have hJskew (v w : TangentSpace I x) : ⟪J x v, w⟫ = -⟪v, J x w⟫ := by
    rw [← hJo, hJJ, inner_neg_left]
  -- `(∇_u φ)(v, w) = ⟪(∇_u J) v, w⟫`.
  have hT (u v w : TangentSpace I x) :
      covT.continuousAlternatingMap (Fin 2) (trivial ℝ) φ x u ![v, w] =
        ⟪covT.hom covT J x u v, w⟫ :=
    hcovT.continuousAlternatingMap_apply_eq_inner_hom_apply hJ hφ hφJ u v w
  refine TauCeti.apply_apply_eq_neg_of_inner_add_inner_add_inner hJskew hJJ
    (fun u v ↦ hom_apply_apply_anticomm hJ hJ₂ u v) (fun u v w ↦ ?_) a b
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
theorem IsMetricCompatible.hom_apply_anticomm_of_mextDeriv_eq_zero
    (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x)
    (hJ₂ : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (TangentSpace I y))
    (hJo : ∀ a b, ⟪J x a, J x b⟫ = ⟪a, b⟫)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (φ y)) x)
    (hφJ : ∀ᶠ y in 𝓝 x, ∀ a b, φ y ![a, b] = ⟪J y a, b⟫) (hdφ : TauCeti.mextDeriv φ x = 0)
    (a b : TangentSpace I x) :
    covT.hom covT J x (J x a) b = -J x (covT.hom covT J x a b) := by
  have h := hcovT.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero htor hJ hJ₂ hJo hφ hφJ hdφ a (J x b)
  rwa [apply_apply_eq_neg_of_comp_eq_neg_id (hJ₂ x), map_neg, neg_inj,
    hom_apply_apply_anticomm hJ hJ₂] at h

end CovariantDerivative

namespace TauCeti.SmoothAlmostComplexStructure

open CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M}

/-- **The quasi-Kähler identity on an almost Kähler manifold.** For an orthogonal smooth almost
complex structure `J` whose Kähler form `ω` is closed, the Levi-Civita derivative of `J` satisfies
`(∇_{J a} J) (J b) = -(∇_a J) b`. -/
theorem hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJ) = 0) (x : M) (a b : TangentSpace I x) :
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x a)
        (J x b) =
      -(leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x a b := by
  have hdω : TauCeti.mextDeriv (J.kahlerTwoForm hJ).val x = 0 := by
    have h := congrArg (fun φ : SmoothForm I M ℝ (2 + 1) ↦ φ.val x) hω
    simpa only [mextDerivₗ_apply, ZeroMemClass.coe_zero, Pi.zero_apply] using h
  exact IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero
      (isMetricCompatible_leviCivitaConnection I) (by simp [torsion_leviCivitaConnection_eq_zero I])
      (J.mdifferentiableAt_toEndomorphism x) J.square_neg (hJ x)
      ((J.kahlerTwoForm hJ).mdifferentiableAt x)
      (Eventually.of_forall fun y a b ↦ kahlerTwoForm_apply_two J hJ y a b) hdω a b

/-- **The quasi-Kähler identity on an almost Kähler manifold, anticommutation form.** For an
orthogonal smooth almost complex structure `J` whose Kähler form `ω` is closed, the Levi-Civita
derivative of `J` satisfies `(∇_{J a} J) b = -J ((∇_a J) b)`. -/
theorem hom_apply_anticomm_of_mextDerivₗ_kahlerTwoForm_eq_zero
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJ) = 0) (x : M) (a b : TangentSpace I x) :
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x (J x a) b =
      -J x ((leviCivitaConnection I M).hom (leviCivitaConnection I M) J.toEndomorphism x a b) := by
  have h := J.hom_apply_apply_eq_neg_of_mextDerivₗ_kahlerTwoForm_eq_zero hJ hω x a (J x b)
  rwa [J.apply_apply, map_neg, neg_inj,
    hom_apply_apply_anticomm (J.mdifferentiableAt_toEndomorphism x) J.square_neg] at h

end TauCeti.SmoothAlmostComplexStructure
