/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The right translation representation on `Lᵖ`

Let a monoid `G` act on the right on a measurable space `X`, that is let `Gᵐᵒᵖ` act on `X`, with an
invariant measure `ν`. Writing `x g` for `op g • x`, the monoid `G` acts on `Lᵖ(X, ν; E)` by
`(R(g) u)(x) = u (x g)`. This is the counterpart for right actions of `TauCeti.lpKoopman`, and needs
no inverses. It is the pullback representation `TauCeti.lpPullback` of `Gᵐᵒᵖᵐᵒᵖ`, restricted along
`g ↦ op (op g)`.

For a group acting on itself by right multiplication this is the right regular representation
`MeasureTheory.Measure.rightRegular`. For a subgroup `Γ` of `G` it gives the representation of `G`
on `Lᵖ(Γ \ G)`: the space `Γ \ G` of right cosets is the orbit space
`MulAction.orbitRel.Quotient Γ G` of left multiplication, on which `Gᵐᵒᵖ` acts by
`op g • ⟦h⟧ = ⟦h * g⟧`
(`MulAction.orbitRel.Quotient.smul_mk`). For a lattice `Γ` this is the representation in whose
decomposition automorphic forms appear.

## Main definitions

* `TauCeti.lpRightTranslation`: the representation of `G` on `Lᵖ(X, ν; E)`.

## Main results

* `TauCeti.coeFn_lpRightTranslation`: `R(g) u` is represented by `x ↦ u (x g)`.
* `TauCeti.isUnitary_lpRightTranslation`: it is unitary for `p = 2`.
* `TauCeti.mem_invariants_lpRightTranslation_iff`: the invariant vectors.
* `TauCeti.continuous_lpRightTranslation_apply`: it is strongly continuous for `p < ∞`.
* `Subgroup.continuous_lpRightTranslation_apply`: this is so on `Lᵖ(Γ \ G)`, for a closed subgroup
  `Γ` of a second countable locally compact Hausdorff group `G` and a measure finite on compact
  sets, and `Subgroup.continuous_subrepresentation_lpRightTranslation_apply`: also on the invariant
  subspaces.
* `TauCeti.coeFn_integral_smul_lpRightTranslation_ae_eq_integral_smul`: the operator
  `R(f) u = ∫ g, f g • R(g) u ∂μ`, for `f` continuous of compact support, is given pointwise by
  `x ↦ ∫ g, f g • u (x g) ∂μ`.
-/

public section

open MeasureTheory MulAction MulOpposite
open scoped ENNReal

namespace TauCeti

variable {G X : Type*} [Monoid G] [MulAction Gᵐᵒᵖ X] [MeasurableSpace X]
  [MeasurableConstSMul Gᵐᵒᵖ X]

variable (G) in
/-- The **right translation representation** of `G` on `Lᵖ(X, ν; E)`, for a right action of `G` on
`X`, that is an action of `Gᵐᵒᵖ`, and an invariant measure `ν`: the element `g` sends `u` to
`x ↦ u (op g • x)`. -/
noncomputable def lpRightTranslation (𝕜 E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : Measure X)
    [SMulInvariantMeasure Gᵐᵒᵖ X ν] : ContRepresentation 𝕜 G (Lp E p ν) :=
  (lpPullback 𝕜 E p ν fun g : Gᵐᵒᵖ ↦ measurePreserving_smul g ν).restrict
    (MulEquiv.opOp G).toMonoidHom

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure X} [SMulInvariantMeasure Gᵐᵒᵖ X ν]

/-- Right translation by `g` is the pullback along the action of `op g`. -/
theorem lpRightTranslation_apply_eq_lpPullback (g : G) :
    lpRightTranslation G 𝕜 E p ν g =
      lpPullback 𝕜 E p ν (fun g : Gᵐᵒᵖ ↦ measurePreserving_smul g ν) (op (op g)) :=
  ContRepresentation.restrict_apply _ _ g

/-- Right translation, unfolded to `Lp.compMeasurePreserving`. -/
theorem lpRightTranslation_apply (g : G) (u : Lp E p ν) :
    lpRightTranslation G 𝕜 E p ν g u =
      Lp.compMeasurePreserving (op g • ·) (measurePreserving_smul _ ν) u := by
  rw [lpRightTranslation_apply_eq_lpPullback, lpPullback_apply, unop_op]

/-- Right translation by `g` is represented by `x ↦ u (op g • x)`. -/
theorem coeFn_lpRightTranslation (g : G) (u : Lp E p ν) :
    lpRightTranslation G 𝕜 E p ν g u =ᵐ[ν] fun x ↦ u (op g • x) := by
  simpa only [lpRightTranslation_apply_eq_lpPullback, unop_op] using
    coeFn_lpPullback (op (op g)) u

/-- Right translation preserves the `Lᵖ` norm. -/
@[simp]
theorem norm_lpRightTranslation_apply (g : G) (u : Lp E p ν) :
    ‖lpRightTranslation G 𝕜 E p ν g u‖ = ‖u‖ := by
  rw [lpRightTranslation_apply_eq_lpPullback, norm_lpPullback_apply]

/-- The right translation representation on `L²(X, ν; E)` is unitary. -/
theorem isUnitary_lpRightTranslation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : (lpRightTranslation G 𝕜 E 2 ν).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 norm_lpRightTranslation_apply

/-- For a right action of a group and a Hilbert space `E`, the operator `star` of right translation
by `g` on `L²(X, ν; E)` is right translation by `g⁻¹`. -/
@[simp]
theorem star_lpRightTranslation {G 𝕜 E : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [MeasurableConstSMul Gᵐᵒᵖ X] [SMulInvariantMeasure Gᵐᵒᵖ X ν] [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (g : G) :
    star (lpRightTranslation G 𝕜 E 2 ν g) = lpRightTranslation G 𝕜 E 2 ν g⁻¹ :=
  isUnitary_lpRightTranslation.star_eq_inv g

/-- **The invariants of right translation.** A class `u ∈ Lᵖ` is fixed by every `R(g)` exactly when
`u (op g • x) = u x` for almost every `x`, for every `g`. -/
theorem mem_invariants_lpRightTranslation_iff {u : Lp E p ν} :
    u ∈ (lpRightTranslation G 𝕜 E p ν).invariants ↔ ∀ g : G, (fun x ↦ u (op g • x)) =ᵐ[ν] u := by
  rw [ContRepresentation.mem_invariants]
  refine forall_congr' fun g ↦ ?_
  rw [Lp.ext_iff]
  exact (coeFn_lpRightTranslation g u).congr_left

section Topology

variable [TopologicalSpace X] [BorelSpace X]

/-- The right translation representation of a continuous right action is strongly continuous for
`p < ∞`: every orbit map is continuous. -/
theorem continuous_lpRightTranslation_apply [TopologicalSpace G] [ContinuousSMul Gᵐᵒᵖ X] [R1Space X]
    [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] (hp : p ≠ ∞) (u : Lp E p ν) :
    Continuous fun g : G ↦ lpRightTranslation G 𝕜 E p ν g u := by
  simpa only [lpRightTranslation_apply_eq_lpPullback, Function.comp_def] using
    (continuous_lpPullback_op_apply hp u).comp continuous_op

/-- If `X` is compact, right translation by `g` sends the class of a continuous function `u` to the
class of `x ↦ u (op g • x)`. -/
@[simp]
theorem lpRightTranslation_toLp [ContinuousConstSMul Gᵐᵒᵖ X] [CompactSpace X]
    [SecondCountableTopologyEither X E] [IsFiniteMeasure ν] (u : C(X, E)) (g : G) :
    lpRightTranslation G 𝕜 E p ν g (ContinuousMap.toLp p ν 𝕜 u) =
      ContinuousMap.toLp p ν 𝕜 (u.comp ⟨(op g • ·), continuous_const_smul _⟩) := by
  simp only [lpRightTranslation_apply_eq_lpPullback, lpPullback_toLp, unop_op]

/-- For a continuous right action and `f` continuous of compact support, the operator
`R(f) u = ∫ g, f g • R(g) u ∂μ` on `Lᵖ(X, ν; E)`, `p < ∞`, is given pointwise by integration along
the orbits: `(R(f) u) x = ∫ g, f g • u (op g • x) ∂μ` for almost every `x`. -/
theorem coeFn_integral_smul_lpRightTranslation_ae_eq_integral_smul {𝕜 E : Type*}
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology X] [ContinuousSMul Gᵐᵒᵖ X] [R1Space X]
    [ν.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] (hp : p ≠ ∞) {f : G → 𝕜} (hf : Continuous f)
    (hc : HasCompactSupport f) (u : Lp E p ν) :
    ∫ g, f g • lpRightTranslation G 𝕜 E p ν g u ∂μ =ᵐ[ν] fun x ↦ ∫ g, f g • u (op g • x) ∂μ := by
  -- Restrict `μ` to the support of `f`, where it is finite.
  have : IsFiniteMeasure (μ.restrict (tsupport f)) := ⟨by
    simpa using hc.isCompact.measure_lt_top (μ := μ)⟩
  have h1 : ∫ g, f g • lpRightTranslation G 𝕜 E p ν g u ∂μ =
      ∫ g in tsupport f, f g • lpRightTranslation G 𝕜 E p ν g u ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by
      rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]).symm
  have h2 (x : X) : ∫ g, f g • u (op g • x) ∂μ = ∫ g in tsupport f, f g • u (op g • x) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by
      rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]).symm
  have hF : Integrable (fun g ↦ f g • lpRightTranslation G 𝕜 E p ν g u) (μ.restrict (tsupport f)) :=
    ((hf.smul (continuous_lpRightTranslation_apply hp u)).integrable_of_hasCompactSupport
      hc.smul_right).restrict
  have hm : Measurable fun q : G × X ↦ op q.1 • q.2 := Continuous.measurable (by fun_prop)
  simp only [h1, h2]
  refine hF.coeFn_integral_Lp (X := fun g x ↦ f g • u (op g • x)) ?_ (ae_of_all _ fun g ↦ ?_)
  · exact ((hf.stronglyMeasurable.comp_measurable measurable_fst).smul
      ((Lp.stronglyMeasurable u).comp_measurable hm)).aestronglyMeasurable
  · filter_upwards [Lp.coeFn_smul (f g) (lpRightTranslation G 𝕜 E p ν g u),
      coeFn_lpRightTranslation (𝕜 := 𝕜) g u] with x hx hx'
    rw [hx, Pi.smul_apply, hx']

end Topology

end TauCeti

/-! ### The quotient of a group by a closed subgroup -/

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G)
  [IsClosed (Γ : Set G)] {ν : Measure (orbitRel.Quotient Γ G)} [IsFiniteMeasureOnCompacts ν]
  [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Right translation on `Lᵖ(Γ \ G)` is strongly continuous for `p < ∞`. -/
protected theorem continuous_lpRightTranslation_apply (hp : p ≠ ∞) (u : Lp E p ν) :
    Continuous fun g ↦ lpRightTranslation G 𝕜 E p ν g u := by
  have : LocallyCompactSpace (orbitRel.Quotient Γ G) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient Γ G) :=
    ContinuousConstSMul.secondCountableTopology
  exact continuous_lpRightTranslation_apply hp u

variable {Γ} in
/-- Right translation on an invariant subspace of `Lᵖ(Γ \ G)` is strongly continuous for
`p < ∞`. -/
theorem continuous_subrepresentation_lpRightTranslation_apply (hp : p ≠ ∞)
    {W : Submodule 𝕜 (Lp E p ν)} (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation G 𝕜 E p ν g u ∈ W)
    (u : W) : Continuous fun g ↦ (lpRightTranslation G 𝕜 E p ν).subrepresentation W hinv g u :=
  ContRepresentation.continuous_subrepresentation_apply
    (Γ.continuous_lpRightTranslation_apply hp) u

end Subgroup
