/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Existence
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The two-point boundary value problem for Jacobi fields

Along a geodesic `γ` on a preconnected parameter set `s`, the values of a Jacobi field at two
parameters `a, b ∈ s` form a linear map from `jacobiFieldSpace` to `T_{γ a} M × T_{γ b} M`.
Its kernel is the endpoint-zero space `endpointJacobiFieldSpace`, so for `a ≠ b` it is injective
exactly when `a` and `b` are not conjugate. Both spaces have dimension `2 * dim M`, so injectivity
and surjectivity coincide: the boundary value problem `J(a) = u`, `J(b) = w` is solvable for every
`u` and `w` exactly when it is uniquely solvable, exactly when `a` and `b` are not conjugate.

This is the interpolation step of the finite-dimensional reduction in the Morse index theorem:
on a subdivision whose consecutive parameters are not conjugate, each piece of the broken Jacobi
field with prescribed values at the subdivision points is the Jacobi field with prescribed values
at the two ends of that piece.

## Main definitions and results

* `TauCeti.Manifold.jacobiEndpointValues`: the pair of values at `a` and `b`, as a linear map.
* `TauCeti.Manifold.ker_jacobiEndpointValues`: its kernel is `endpointJacobiFieldSpace`.
* `TauCeti.Manifold.jacobiEndpointValues_injective_iff` and
  `TauCeti.Manifold.jacobiEndpointValues_surjective_iff`: either property is equivalent to
  non-conjugacy of distinct parameters.
* `TauCeti.Manifold.jacobiEndpointValuesEquiv`: for non-conjugate parameters, the endpoint values
  identify `jacobiFieldSpace` with `T_{γ a} M × T_{γ b} M`.
* `TauCeti.Manifold.IsGeodesicCurveOn.exists_isJacobiFieldOn_of_not_isConjugateOn`: existence of
  a Jacobi field with prescribed values at two non-conjugate parameters.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
  §15 (Jacobi fields with prescribed values at two non-conjugate parameters).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 10.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ} {a b : ℝ}

/-- The values of a Jacobi field at two parameters, as a real linear map. -/
def jacobiEndpointValues (hγ : IsGeodesicCurveOn I γ s) (a b : ℝ) :
    jacobiFieldSpace hγ →ₗ[ℝ] TangentSpace I (γ a) × TangentSpace I (γ b) :=
  ((LinearMap.proj a).comp (jacobiFieldSpace hγ).subtype).prod
    ((LinearMap.proj b).comp (jacobiFieldSpace hγ).subtype)

/-- The endpoint-value map evaluates the Jacobi field at the two parameters. -/
@[simp]
theorem jacobiEndpointValues_apply (hγ : IsGeodesicCurveOn I γ s) (V : jacobiFieldSpace hγ) :
    jacobiEndpointValues hγ a b V = (V.val a, V.val b) :=
  (rfl)

/-- The kernel of the endpoint-value map is the space of Jacobi fields vanishing at both
parameters. -/
theorem ker_jacobiEndpointValues (hγ : IsGeodesicCurveOn I γ s) :
    LinearMap.ker (jacobiEndpointValues hγ a b) = endpointJacobiFieldSpace hγ a b := by
  ext V
  simp [Prod.ext_iff]

/-- For distinct parameters, the endpoint values determine a Jacobi field exactly when the two
parameters are not conjugate. -/
theorem jacobiEndpointValues_injective_iff (hγ : IsGeodesicCurveOn I γ s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    Function.Injective (jacobiEndpointValues hγ a b) ↔ ¬ IsConjugateOn I γ s a b := by
  rw [← LinearMap.ker_eq_bot, ker_jacobiEndpointValues,
    isConjugateOn_iff_exists_ne_zero hγ ha hb hab, Submodule.eq_bot_iff, not_exists]
  exact ⟨fun h V hV ↦ hV (Subtype.ext (h V V.property)),
    fun h V hV ↦ by_contra fun hV0 ↦ h ⟨V, hV⟩ fun hV' ↦ hV0 (congrArg Subtype.val hV')⟩

variable [I.Boundaryless]

/-- On a preconnected parameter set, the space of Jacobi fields and the space of endpoint values
have the same dimension `2 * dim M`. -/
private theorem finrank_jacobiFieldSpace_eq_finrank_prod (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ha : a ∈ s) :
    Module.finrank ℝ (jacobiFieldSpace hγ) =
      Module.finrank ℝ (TangentSpace I (γ a) × TangentSpace I (γ b)) := by
  rw [finrank_jacobiFieldSpace hγ hs ha, Module.finrank_prod, TauCeti.finrank_tangentSpace,
    TauCeti.finrank_tangentSpace, two_mul]

/-- **Fredholm alternative for Jacobi fields.** For distinct parameters of a preconnected
parameter set, every pair of endpoint values is attained by a Jacobi field exactly when the two
parameters are not conjugate. -/
theorem jacobiEndpointValues_surjective_iff (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    Function.Surjective (jacobiEndpointValues hγ a b) ↔ ¬ IsConjugateOn I γ s a b := by
  have := finiteDimensional_jacobiFieldSpace hγ hs ha
  rw [← jacobiEndpointValues_injective_iff hγ ha hb hab,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_jacobiFieldSpace_eq_finrank_prod hγ hs ha)]

/-- **Jacobi fields with prescribed endpoint values.** For two non-conjugate parameters of a
preconnected parameter set, the values at the two parameters identify the space of Jacobi fields
with `T_{γ a} M × T_{γ b} M`. -/
def jacobiEndpointValuesEquiv (hγ : IsGeodesicCurveOn I γ s) (hs : IsPreconnected s)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hconj : ¬ IsConjugateOn I γ s a b) :
    jacobiFieldSpace hγ ≃ₗ[ℝ] TangentSpace I (γ a) × TangentSpace I (γ b) :=
  LinearEquiv.ofBijective (jacobiEndpointValues hγ a b)
    ⟨(jacobiEndpointValues_injective_iff hγ ha hb hab).2 hconj,
      (jacobiEndpointValues_surjective_iff hγ hs ha hb hab).2 hconj⟩

/-- Coercing `jacobiEndpointValuesEquiv` to a linear map recovers `jacobiEndpointValues`. -/
@[simp]
theorem toLinearMap_jacobiEndpointValuesEquiv (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hconj : ¬ IsConjugateOn I γ s a b) :
    (jacobiEndpointValuesEquiv hγ hs ha hb hab hconj).toLinearMap = jacobiEndpointValues hγ a b :=
  (rfl)

/-- The endpoint-value equivalence evaluates the Jacobi field at the two parameters. -/
@[simp]
theorem jacobiEndpointValuesEquiv_apply (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hconj : ¬ IsConjugateOn I γ s a b) (V : jacobiFieldSpace hγ) :
    jacobiEndpointValuesEquiv hγ hs ha hb hab hconj V = (V.val a, V.val b) :=
  (rfl)

/-- The Jacobi field with prescribed endpoint values takes the first value at `a`. -/
@[simp]
theorem jacobiEndpointValuesEquiv_symm_apply_left (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hconj : ¬ IsConjugateOn I γ s a b) (d : TangentSpace I (γ a) × TangentSpace I (γ b)) :
    ((jacobiEndpointValuesEquiv hγ hs ha hb hab hconj).symm d).val a = d.1 :=
  congrArg Prod.fst ((jacobiEndpointValuesEquiv hγ hs ha hb hab hconj).apply_symm_apply d)

/-- The Jacobi field with prescribed endpoint values takes the second value at `b`. -/
@[simp]
theorem jacobiEndpointValuesEquiv_symm_apply_right (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hconj : ¬ IsConjugateOn I γ s a b) (d : TangentSpace I (γ a) × TangentSpace I (γ b)) :
    ((jacobiEndpointValuesEquiv hγ hs ha hb hab hconj).symm d).val b = d.2 :=
  congrArg Prod.snd ((jacobiEndpointValuesEquiv hγ hs ha hb hab hconj).apply_symm_apply d)

/-- **Existence of Jacobi fields with prescribed endpoint values.** Along a geodesic on a
preconnected parameter set, any two values at two distinct non-conjugate parameters are attained by
a Jacobi field. -/
theorem IsGeodesicCurveOn.exists_isJacobiFieldOn_of_not_isConjugateOn
    (hγ : IsGeodesicCurveOn I γ s) (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hconj : ¬ IsConjugateOn I γ s a b)
    (u : TangentSpace I (γ a)) (w : TangentSpace I (γ b)) :
    ∃ X : ∀ t, TangentSpace I (γ t), IsJacobiFieldOn I γ X s ∧ X a = u ∧ X b = w :=
  ⟨((jacobiEndpointValuesEquiv hγ hs ha hb hab hconj).symm (u, w)).val,
    isJacobiFieldOn_of_mem_jacobiFieldSpace _,
    jacobiEndpointValuesEquiv_symm_apply_left hγ hs ha hb hab hconj (u, w),
    jacobiEndpointValuesEquiv_symm_apply_right hγ hs ha hb hab hconj (u, w)⟩

end TauCeti.Manifold
