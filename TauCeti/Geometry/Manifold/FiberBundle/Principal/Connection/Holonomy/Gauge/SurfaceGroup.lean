/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.GroupTheory.SurfaceGroup.HolonomyTuple

/-!
# Stabilizers of flat connections over a closed orientable surface

Let `P → X` be a smooth principal `G`-bundle over a connected closed orientable surface, which
enters only through an isomorphism `e : S⁺(g, 0) ≃* π₁(X, x₀)` with the closed orientable surface
group, and let `y₀` be a point of `P` over `x₀`. The holonomy representation of a flat connection
`A` at `y₀` is determined by its holonomy tuple in `(G × G)^g`
(`TauCeti.SurfaceGroup.holonomyTuple`). Evaluation at `y₀` identifies the stabilizer of `A` in the
gauge group with the centralizer of the image of the holonomy representation
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizerRangeHolonomy`), and so
with the stabilizer of the holonomy tuple under simultaneous conjugation.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeStabilizerEquivStabilizerHolonomyTuple`: the gauge stabilizer of a
  flat connection as the stabilizer of its holonomy tuple.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections modulo gauge and
  representations of the fundamental group modulo conjugation).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.PrincipalBundle

open SurfaceGroup

variable {X G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HB X] [PreconnectedSpace X]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ X] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) {x₀ : X} {g : ℕ}
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup X x₀) {y₀ : ManifoldTotalSpace G P}
  (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) (A : flatConnectionForms G P IB IG hβ)

/-- **The stabilizer of a flat connection over a surface is the stabilizer of its holonomy tuple.**
For a presentation `e : S⁺(g, 0) ≃* π₁(X, x₀)` of the fundamental group by the closed orientable
surface group, the gauge stabilizer of a flat connection is the stabilizer of its holonomy tuple
under simultaneous conjugation, by evaluation at `y₀`. -/
def gaugeStabilizerEquivStabilizerHolonomyTuple :
    gaugeStabilizer A.val ≃*
      MulAction.stabilizer (ConjAct G) (holonomyTuple e (flatHolonomy hβ y₀ hy₀ A)) :=
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2
  (hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy hp hy₀).trans <|
    (MulEquiv.subgroupCongr (by rw [flatHolonomy_eq_holonomy hβ hy₀ A hp])).trans
      (centralizerEquivStabilizerHolonomyTuple e (flatHolonomy hβ y₀ hy₀ A))

/-- The holonomy stabilizer element attached to a gauge transformation `u` fixing `A` is `u(y₀)`. -/
@[simp]
theorem coe_gaugeStabilizerEquivStabilizerHolonomyTuple_apply (u : gaugeStabilizer A.val) :
    (gaugeStabilizerEquivStabilizerHolonomyTuple hβ e hy₀ A u : ConjAct G) =
      ConjAct.toConjAct (((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) y₀) := by
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  exact (coe_centralizerEquivStabilizerHolonomyTuple_apply e _ _).trans <|
    congrArg ConjAct.toConjAct <| hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy_apply
      (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2) hy₀ u

/-- The gauge transformation attached to an element `k` of the holonomy stabilizer takes the value
`k` at `y₀`. -/
@[simp]
theorem gaugeStabilizerEquivStabilizerHolonomyTuple_symm_apply_apply
    (k : MulAction.stabilizer (ConjAct G) (holonomyTuple e (flatHolonomy hβ y₀ hy₀ A))) :
    ((((gaugeStabilizerEquivStabilizerHolonomyTuple hβ e hy₀ A).symm k : gaugeStabilizer A.val) :
      gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) y₀ =
      ConjAct.ofConjAct (k : ConjAct G) := by
  apply ConjAct.toConjAct.injective
  rw [← coe_gaugeStabilizerEquivStabilizerHolonomyTuple_apply hβ e hy₀ A,
    MulEquiv.apply_symm_apply, ConjAct.toConjAct_ofConjAct]

end TauCeti.PrincipalBundle
