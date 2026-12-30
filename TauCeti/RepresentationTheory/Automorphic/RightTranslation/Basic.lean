/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The right translation representation on `Lᵖ(Γ \ G)`

Let `Γ` be a subgroup of a group `G` and let `ν` be a measure on the space `Γ \ G` of right cosets
that is invariant under right translation. Then `G` acts on `Lᵖ(Γ \ G)` by
`(R(g) u)(x) = u (x g)`. For a lattice `Γ` this is the representation in whose decomposition
automorphic forms appear; for the trivial subgroup it is the right regular representation of `G`.

The space `Γ \ G` is the orbit space `MulAction.orbitRel.Quotient Γ G` of left multiplication, on
which `G` acts on the right, that is through `Gᵐᵒᵖ`, by `op g • ⟦h⟧ = ⟦h * g⟧`
(`MulAction.orbitRel.Quotient.smul_mk`).

## Main definitions

* `Subgroup.lpRightTranslation`: the representation of `G` on `Lᵖ(Γ \ G, E)`.

## Main results

* `Subgroup.coeFn_lpRightTranslation`: `R(g) u` is represented by `x ↦ u (x g)`.
* `Subgroup.isUnitary_lpRightTranslation`: it is unitary for `p = 2`.
* `Subgroup.continuous_lpRightTranslation_apply`: it is strongly continuous for `p < ∞`.
-/

public section

open MeasureTheory MulAction TauCeti
open scoped ENNReal

namespace Subgroup

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (Γ : Subgroup G)

/-- The **right translation representation** of `G` on `Lᵖ(Γ \ G, E)`, for a right invariant measure
`ν` on the space `Γ \ G` of right cosets: the element `g` sends `u` to `x ↦ u (x g)`. Right
invariance is invariance under the action of `Gᵐᵒᵖ`, in which `op g • Γ h = Γ (h g)`. -/
noncomputable def lpRightTranslation (𝕜 E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ν : Measure (orbitRel.Quotient Γ G)) [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν] :
    ContRepresentation 𝕜 G (Lp E p ν) :=
  (lpPullback 𝕜 E p ν fun g : Gᵐᵒᵖ ↦ measurePreserving_smul g ν).restrict
    (MulEquiv.opOp G).toMonoidHom

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure (orbitRel.Quotient Γ G)}
  [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]

/-- Right translation by `g` is the pullback along the action of `op g`: the representation is that
of `Gᵐᵒᵖᵐᵒᵖ`, restricted along `g ↦ op (op g)`. -/
theorem lpRightTranslation_apply_eq_lpPullback (g : G) :
    Γ.lpRightTranslation 𝕜 E p ν g =
      lpPullback 𝕜 E p ν (fun g : Gᵐᵒᵖ ↦ measurePreserving_smul g ν)
        (MulOpposite.op (MulOpposite.op g)) :=
  ContRepresentation.restrict_apply _ _ g

/-- Right translation, unfolded to `Lp.compMeasurePreserving`. -/
theorem lpRightTranslation_apply (g : G) (u : Lp E p ν) :
    Γ.lpRightTranslation 𝕜 E p ν g u =
      Lp.compMeasurePreserving (MulOpposite.op g • ·) (measurePreserving_smul _ ν) u := by
  rw [lpRightTranslation_apply_eq_lpPullback, lpPullback_apply, MulOpposite.unop_op]

/-- Right translation by `g` is represented by `x ↦ u (x g)`. -/
theorem coeFn_lpRightTranslation (g : G) (u : Lp E p ν) :
    Γ.lpRightTranslation 𝕜 E p ν g u =ᵐ[ν] fun x ↦ u (MulOpposite.op g • x) := by
  simpa only [lpRightTranslation_apply_eq_lpPullback, MulOpposite.unop_op] using
    coeFn_lpPullback (MulOpposite.op (MulOpposite.op g)) u

/-- Right translation preserves the `Lᵖ` norm. -/
@[simp]
theorem norm_lpRightTranslation_apply (g : G) (u : Lp E p ν) :
    ‖Γ.lpRightTranslation 𝕜 E p ν g u‖ = ‖u‖ := by
  rw [lpRightTranslation_apply_eq_lpPullback, norm_lpPullback_apply]

/-- The right translation representation on `L²(Γ \ G, E)` is unitary. -/
theorem isUnitary_lpRightTranslation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : (Γ.lpRightTranslation 𝕜 E 2 ν).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 (norm_lpRightTranslation_apply Γ)

/-- The right translation representation is strongly continuous for `p < ∞`: every orbit map is
continuous. -/
theorem continuous_lpRightTranslation_apply [TopologicalSpace G] [ContinuousMul G]
    [BorelSpace (orbitRel.Quotient Γ G)] [R1Space (orbitRel.Quotient Γ G)]
    [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] (hp : p ≠ ∞) (u : Lp E p ν) :
    Continuous fun g ↦ Γ.lpRightTranslation 𝕜 E p ν g u := by
  simpa only [lpRightTranslation_apply_eq_lpPullback, Function.comp_def] using
    (continuous_lpPullback_op_apply hp u).comp MulOpposite.continuous_op

/-- If `Γ \ G` is compact, right translation by `g` sends the class of a continuous function `u` to
the class of `x ↦ u (x g)`. -/
@[simp]
theorem lpRightTranslation_toLp [TopologicalSpace G] [ContinuousMul G]
    [CompactSpace (orbitRel.Quotient Γ G)] [BorelSpace (orbitRel.Quotient Γ G)]
    [SecondCountableTopologyEither (orbitRel.Quotient Γ G) E] [IsFiniteMeasure ν]
    (u : C(orbitRel.Quotient Γ G, E)) (g : G) :
    Γ.lpRightTranslation 𝕜 E p ν g (ContinuousMap.toLp p ν 𝕜 u) =
      ContinuousMap.toLp p ν 𝕜 (u.comp ⟨(MulOpposite.op g • ·), continuous_const_smul _⟩) := by
  simp only [lpRightTranslation_apply_eq_lpPullback, lpPullback_toLp, MulOpposite.unop_op]

end Subgroup
