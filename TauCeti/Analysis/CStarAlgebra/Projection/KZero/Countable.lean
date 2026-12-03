/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.Lindelof
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Projection.Perturbation
public import TauCeti.Analysis.Normed.Algebra.Unitization.Separable
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic

/-!
# `K₀` of a separable C⋆-algebra is countable

Let `B` be a separable C⋆-algebra, possibly without unit. Matrix projections over `B` at distance
less than `1` are Murray–von Neumann equivalent
(`IsStarProjection.exists_star_mul_self_eq_of_norm_sub_lt_one`), so for each size `n` the class
map from the projections in `Mₙ(B)` to the projection monoid `V(B)` is locally constant. The
projections in `Mₙ(B)` form a separable space, so this map has countable range, and `V(B)` is the
union of these ranges over all `n`. Hence `V(B)` is countable
(`TauCeti.ProjectionMonoid.instCountableOfSeparableSpace`), and so is its Grothendieck group
`TauCeti.ProjectionKZero B`. Applied to the unitization, which is separable by
`Unitization.instSeparableSpace`, instance search then shows that the `K₀`-group
`TauCeti.UnitizationKZero ℂ A` of a separable C⋆-algebra `A`, a subgroup of
`TauCeti.ProjectionKZero (Unitization ℂ A)`, is countable; the example at the end of this file
records this.

## Main declarations

* `TauCeti.ProjectionMonoid.mk_eq_mk_of_norm_sub_lt_one`: matrix projections at distance less
  than `1` have the same class in `V(B)`.
* `TauCeti.ProjectionMonoid.isLocallyConstant_mk`: the class map on the projections of `Mₙ(B)`
  is locally constant.
* `TauCeti.ProjectionMonoid.instCountableOfSeparableSpace`: `V(B)` is countable for separable
  `B`.
* `TauCeti.ProjectionKZero.instCountableOfSeparableSpace`: so is its Grothendieck group.
-/

public section

open Matrix TopologicalSpace

namespace TauCeti

namespace ProjectionMonoid

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- Matrix projections of the same size at distance less than `1`, in the C⋆-norm of
`CStarMatrix`, have the same class in `V(B)`. The order hypotheses are those under which Mathlib
puts its norm on `CStarMatrix`; `isLocallyConstant_mk` supplies them by the spectral order. -/
theorem mk_eq_mk_of_norm_sub_lt_one [PartialOrder B] [StarOrderedRing B] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) B} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : ‖CStarMatrix.ofMatrix p - CStarMatrix.ofMatrix q‖ < 1) : mk p hp = mk q hq := by
  have hp' : IsStarProjection (CStarMatrix.ofMatrix p) :=
    CStarMatrix.isStarProjection_ofMatrix_iff.2 hp
  have hq' : IsStarProjection (CStarMatrix.ofMatrix q) :=
    CStarMatrix.isStarProjection_ofMatrix_iff.2 hq
  obtain ⟨v, hv₁, hv₂⟩ := hp'.exists_star_mul_self_eq_of_norm_sub_lt_one hq' hpq
  exact mk_eq_mk (by
    simpa using CStarMatrix.isMurrayVonNeumannEquivalent_of_star_mul_self_eq hp' hq' hv₁ hv₂)

/-- The class map on the projections of `Mₙ(B)` is locally constant. -/
theorem isLocallyConstant_mk (n : ℕ) :
    IsLocallyConstant fun p : {p : Matrix (Fin n) (Fin n) B // IsStarProjection p} ↦
      mk p.val p.property := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
  have hc : Continuous fun q : {p : Matrix (Fin n) (Fin n) B // IsStarProjection p} ↦
      ‖CStarMatrix.ofMatrix q.val - CStarMatrix.ofMatrix p.val‖ := by
    simp_rw [CStarMatrix.ofMatrix_eq_ofMatrixL]
    exact ((CStarMatrix.ofMatrixL.continuous.comp continuous_subtypeVal).sub
      continuous_const).norm
  filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)]
    with q hq
  exact mk_eq_mk_of_norm_sub_lt_one _ _ hq

variable [SeparableSpace B]

/-- **`V(B)` is countable for separable `B`.** -/
instance instCountableOfSeparableSpace : Countable (ProjectionMonoid B) := by
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n ↦
    (isLocallyConstant_mk n).range_countable).mono ?_)
  intro x _
  obtain ⟨n, p, hp, rfl⟩ := exists_eq_mk x
  exact Set.mem_iUnion.2 ⟨n, ⟨p, hp⟩, rfl⟩

end ProjectionMonoid

namespace ProjectionKZero

variable {B : Type*} [NonUnitalCStarAlgebra B] [SeparableSpace B]

/-- **The projection `K₀`-group of a separable C⋆-algebra is countable.** -/
instance instCountableOfSeparableSpace : Countable (ProjectionKZero B) :=
  Function.Surjective.countable
    (f := fun x : ProjectionMonoid B × ProjectionMonoid B ↦
      Algebra.GrothendieckAddGroup.of x.1 - Algebra.GrothendieckAddGroup.of x.2)
    fun y ↦ by
      obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of y
      exact ⟨(a, b), rfl⟩

end ProjectionKZero

/- `K₀` of a separable C⋆-algebra is countable, by instance search. -/
example {A : Type*} [NonUnitalCStarAlgebra A] [SeparableSpace A] :
    Countable (UnitizationKZero ℂ A) :=
  inferInstance

end TauCeti
