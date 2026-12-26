/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.InvariantForm.InnerProduct
public import TauCeti.Topology.Algebra.GroupAction.GermKernel
public import TauCeti.Topology.OpenPartialHomeomorph.MulAction
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Algebra.BigOperators.Finset.Average
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.RepresentationTheory.Invariants

/-!
# Finite Bochner linearization

Let a finite group `G` act on a space `X`, and let `ρ` be a continuous linear representation of
`G` on a topological vector space `F` over a ring `𝕜` in which the order of `G` is invertible.
The *Bochner average* of a map `c : X → F` is
`bochnerAverage ρ c y = |G|⁻¹ • ∑ g, ρ g⁻¹ (c (g • y))`.
It is always `G`-equivariant: `bochnerAverage ρ c (h • y) = ρ h (bochnerAverage ρ c y)`. It is
the nonlinear analogue of the averaging of a linear map used in Maschke's theorem
(`LinearMap.equivariantProjection`), and it fixes maps that are already equivariant.

When the derivative of each `y ↦ c (g • y)` at a point is `ρ g ∘ D₀`, for a fixed linear map
`D₀`, the Bochner average also has derivative `D₀` there. This is the situation at a fixed point
`x` of the action when `c` is a chart centred at `x` and `ρ` is the derivative representation of
`G` at `x` in that chart: the average then has derivative the identity at `x`, and the inverse
function theorem turns it into a chart around `x` in which `G` acts linearly through `ρ`. This is
Bochner's linearization theorem for finite groups, the local model of a smooth orbifold around a
point with finite isotropy. No faithfulness of the action is assumed.

The chart is constructed for an action on an arbitrary topological space `X` equipped with an
`E`-valued open partial homeomorphism `χ` around the fixed point, with differentiability
expressed for the conjugated maps `χ ∘ (g • ·) ∘ χ.symm`; for `X = E` one may take `χ` to be the
identity.

## Main definitions

* `ContRepresentation.bochnerAverage ρ c`: the Bochner average of `c : X → F` with respect to `ρ`.
* `TauCeti.isotropyRepresentation`: the derivative representation of `G` at a fixed point, in the
  coordinates of a chart.

The Bochner chart `(χ.trans Θ).restrInvariant G` composes `χ` with a chart `Θ` of the
Bochner average and restricts to the largest `G`-invariant open subset of its domain.

## Main results

* `ContRepresentation.bochnerAverage_smul`: the Bochner average is equivariant.
* `ContRepresentation.bochnerAverage_eq_self`: averaging an equivariant map does not change it.
* `ContRepresentation.bochnerAverage_apply_of_forall_smul_eq`: at a fixed point the Bochner
  average is `Representation.averageMap` applied to the value of `c`.
* `ContRepresentation.hasStrictFDerivAt_bochnerAverage_comp_of_intertwining`: the derivative of
  the Bochner average when the derivatives of `c (g • ·)` intertwine with `ρ`.
* `ContRepresentation.contDiffOn_bochnerAverage_comp`: the Bochner average is as smooth as the
  maps `c (g • ·)`; `OpenPartialHomeomorph.contDiffOn_bochnerChart_comp_symm` is the
  corresponding statement for the Bochner chart, and
  `OpenPartialHomeomorph.contDiffAt_comp_bochnerChart_symm` the one for its inverse.
* `OpenPartialHomeomorph.map_mem_bochnerChart_target`: the Bochner chart has a `ρ`-invariant
  target. Its domain is `G`-invariant by
  `OpenPartialHomeomorph.smul_mem_restrInvariant_source`, from
  `TauCeti/Topology/OpenPartialHomeomorph/MulAction.lean`.
* `OpenPartialHomeomorph.bochnerChart_smul`, `OpenPartialHomeomorph.bochnerChart_symm_map`: the
  Bochner chart and its inverse intertwine the action of `G` with `ρ`.
* `OpenPartialHomeomorph.exists_equivariant_chart`: Bochner linearization. Near a fixed point of
  a finite group action whose conjugated maps have strict derivatives `σ g` for a representation
  `σ`, there is a chart with `G`-invariant domain, centred at the point, with derivative the
  identity, in which `g` acts as `σ g`.
* `OpenPartialHomeomorph.map_eq_one_iff_mem_germKernel`: the derivative representation
  detects the ineffective kernel. An element of `G` lies in the germ kernel at the fixed point,
  that is, acts as the identity near it, exactly when its derivative there is the identity.
* `OpenPartialHomeomorph.exists_target_eq_sumOfConjugatesInnerSublevel`: over `ℝ`, in finite
  dimensions, a chart in which `G` acts linearly restricts, inside any neighbourhood of a point it
  sends to `0`, to an equivariant chart onto an invariant ball of an averaged inner product
  (`Representation.sumOfConjugatesInnerSublevel`), with invariant preconnected domain.

## References

* S. Bochner, *Compact groups of differentiable transformations*, Ann. of Math. (2) 46 (1945),
  372–381.
* I. Moerdijk and D. A. Pronk, *Orbifolds, sheaves and groupoids*, K-Theory 12 (1997), 3–21,
  where this linearization gives the local charts of a proper étale groupoid.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Ch. 1, for linear local models of
  orbifolds, including nonfaithful ones and their ineffective kernel.
-/

public section

noncomputable section

open Set Filter
open scoped Topology

namespace ContRepresentation

section Average

variable {𝕜 G X F : Type*} [CommRing 𝕜] [Group G] [Fintype G] [Invertible (Fintype.card G : 𝕜)]
  [MulAction G X] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- The Bochner average `|G|⁻¹ • ∑ g, ρ g⁻¹ (c (g • y))` of a map `c : X → F` with respect to a
continuous representation `ρ` of a finite group `G` acting on `X`. It is `G`-equivariant
(`ContRepresentation.bochnerAverage_smul`). -/
def bochnerAverage (ρ : ContRepresentation 𝕜 G F) (c : X → F) (y : X) : F :=
  ⅟(Fintype.card G : 𝕜) • ∑ g : G, ρ g⁻¹ (c (g • y))

variable (ρ : ContRepresentation 𝕜 G F) (c : X → F)

/-- Unfolding lemma for `ContRepresentation.bochnerAverage`. -/
theorem bochnerAverage_def (y : X) :
    bochnerAverage ρ c y = ⅟(Fintype.card G : 𝕜) • ∑ g : G, ρ g⁻¹ (c (g • y)) := by
  rw [bochnerAverage]

/-- The Bochner average is `G`-equivariant. -/
@[simp]
theorem bochnerAverage_smul (h : G) (y : X) :
    bochnerAverage ρ c (h • y) = ρ h (bochnerAverage ρ c y) := by
  rw [bochnerAverage_def, bochnerAverage_def, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
  simp [mul_smul, ← mul_apply_eq_comp, ← map_mul]

variable {ρ c} in
/-- Averaging a map that is already `G`-equivariant does not change it. -/
theorem bochnerAverage_eq_self (hc : ∀ (g : G) (y : X), c (g • y) = ρ g (c y)) :
    bochnerAverage ρ c = c := by
  ext y
  have hg (g : G) : ρ g⁻¹ (c (g • y)) = c y := by
    rw [hc]
    exact ρ.toRepresentation.inv_self_apply g (c y)
  rw [bochnerAverage_def, Finset.sum_congr rfl fun g _ => hg g, Fintype.invOf_card_smul_sum_const]

/-- At a point fixed by `G`, the Bochner average is the average of the value of `c` over the
representation, that is, its image under `Representation.averageMap`. In particular it lies in the
invariants of `ρ`. -/
theorem bochnerAverage_apply_of_forall_smul_eq {x : X} (hx : ∀ g : G, g • x = x) :
    bochnerAverage ρ c x = ρ.toRepresentation.averageMap (c x) := by
  simp only [Representation.averageMap_eq_invOf_card_smul_norm, bochnerAverage_def, hx,
    LinearMap.smul_apply, Representation.norm, LinearMap.sum_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [ContRepresentation.toMonoidHom_apply]

/-- The Bochner average along a map `f : Y → X`, as a function of the point of `Y`. -/
theorem bochnerAverage_comp_eq {Y : Type*} (f : Y → X) :
    bochnerAverage ρ c ∘ f = fun w => ⅟(Fintype.card G : 𝕜) • ∑ g : G, ρ g⁻¹ (c (g • f w)) := by
  funext w
  rw [Function.comp_apply, bochnerAverage_def]

section Regularity

variable {Y : Type*} [TopologicalSpace Y] [ContinuousConstSMul 𝕜 F] {f : Y → X}

/-- The Bochner average along `f : Y → X` is continuous on `s` if each `w ↦ c (g • f w)` is. -/
theorem continuousOn_bochnerAverage_comp {s : Set Y}
    (hc : ∀ g : G, ContinuousOn (fun w => c (g • f w)) s) :
    ContinuousOn (bochnerAverage ρ c ∘ f) s := by
  rw [bochnerAverage_comp_eq]
  exact (continuousOn_finsetSum Finset.univ fun g _ =>
    (ρ g⁻¹).continuous.comp_continuousOn (hc g)).const_smul _

/-- The Bochner average along `f : Y → X` is continuous if each `w ↦ c (g • f w)` is. -/
theorem continuous_bochnerAverage_comp (hc : ∀ g : G, Continuous fun w => c (g • f w)) :
    Continuous (bochnerAverage ρ c ∘ f) := by
  simp only [← continuousOn_univ] at hc ⊢
  exact continuousOn_bochnerAverage_comp ρ c hc

end Regularity

end Average

section Deriv

variable {𝕜 G X E F : Type*} [NontriviallyNormedField 𝕜] [Group G] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] [MulAction G X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ρ : ContRepresentation 𝕜 G F} {c : X → F} {f : E → X} {z : E}

/-- The strict derivative of the Bochner average along a map `f : E → X`, given the strict
derivatives `D g` of the maps `w ↦ c (g • f w)`. -/
theorem hasStrictFDerivAt_bochnerAverage_comp {D : G → E →L[𝕜] F}
    (hc : ∀ g : G, HasStrictFDerivAt (fun w => c (g • f w)) (D g) z) :
    HasStrictFDerivAt (bochnerAverage ρ c ∘ f)
      (⅟(Fintype.card G : 𝕜) • ∑ g : G, (ρ g⁻¹).comp (D g)) z := by
  rw [bochnerAverage_comp_eq]
  exact (HasStrictFDerivAt.fun_sum fun g (_ : g ∈ Finset.univ) =>
    (ρ g⁻¹).hasStrictFDerivAt.comp z (hc g)).fun_const_smul _

/-- The derivative of the Bochner average along a map `f : E → X`, given the derivatives `D g` of
the maps `w ↦ c (g • f w)`. -/
theorem hasFDerivAt_bochnerAverage_comp {D : G → E →L[𝕜] F}
    (hc : ∀ g : G, HasFDerivAt (fun w => c (g • f w)) (D g) z) :
    HasFDerivAt (bochnerAverage ρ c ∘ f)
      (⅟(Fintype.card G : 𝕜) • ∑ g : G, (ρ g⁻¹).comp (D g)) z := by
  rw [bochnerAverage_comp_eq]
  exact (HasFDerivAt.fun_sum fun g (_ : g ∈ Finset.univ) =>
    (ρ g⁻¹).hasFDerivAt.comp z (hc g)).fun_const_smul _

/-- Averaging the intertwined linear maps `ρ g ∘ D₀` against `ρ g⁻¹` returns `D₀`. -/
private theorem average_comp_intertwining (D₀ : E →L[𝕜] F) :
    ⅟(Fintype.card G : 𝕜) • ∑ g : G, (ρ g⁻¹).comp ((ρ g).comp D₀) = D₀ := by
  have hg (g : G) : (ρ g⁻¹).comp ((ρ g).comp D₀) = D₀ :=
    ContinuousLinearMap.ext fun v => ρ.toRepresentation.inv_self_apply g (D₀ v)
  rw [Finset.sum_congr rfl fun g _ => hg g, Fintype.invOf_card_smul_sum_const]

/-- If the strict derivative of each `w ↦ c (g • f w)` at `z` is `ρ g ∘ D₀`, then the Bochner
average along `f` has strict derivative `D₀` at `z`. -/
theorem hasStrictFDerivAt_bochnerAverage_comp_of_intertwining {D₀ : E →L[𝕜] F}
    (hc : ∀ g : G, HasStrictFDerivAt (fun w => c (g • f w)) ((ρ g).comp D₀) z) :
    HasStrictFDerivAt (bochnerAverage ρ c ∘ f) D₀ z := by
  simpa only [average_comp_intertwining] using hasStrictFDerivAt_bochnerAverage_comp (ρ := ρ) hc

/-- If the derivative of each `w ↦ c (g • f w)` at `z` is `ρ g ∘ D₀`, then the Bochner average
along `f` has derivative `D₀` at `z`. -/
theorem hasFDerivAt_bochnerAverage_comp_of_intertwining {D₀ : E →L[𝕜] F}
    (hc : ∀ g : G, HasFDerivAt (fun w => c (g • f w)) ((ρ g).comp D₀) z) :
    HasFDerivAt (bochnerAverage ρ c ∘ f) D₀ z := by
  simpa only [average_comp_intertwining] using hasFDerivAt_bochnerAverage_comp (ρ := ρ) hc

variable {n : WithTop ℕ∞}

/-- The Bochner average along `f : E → X` is `C^n` at `z` if each `w ↦ c (g • f w)` is. -/
theorem contDiffAt_bochnerAverage_comp (hc : ∀ g : G, ContDiffAt 𝕜 n (fun w => c (g • f w)) z) :
    ContDiffAt 𝕜 n (bochnerAverage ρ c ∘ f) z := by
  rw [bochnerAverage_comp_eq]
  exact (ContDiffAt.sum fun g (_ : g ∈ Finset.univ) =>
    (ρ g⁻¹).contDiff.contDiffAt.comp z (hc g)).const_smul _

/-- The Bochner average along `f : E → X` is `C^n` on `s` if each `w ↦ c (g • f w)` is. -/
theorem contDiffOn_bochnerAverage_comp {s : Set E}
    (hc : ∀ g : G, ContDiffOn 𝕜 n (fun w => c (g • f w)) s) :
    ContDiffOn 𝕜 n (bochnerAverage ρ c ∘ f) s := by
  rw [bochnerAverage_comp_eq]
  exact (ContDiffOn.sum fun g (_ : g ∈ Finset.univ) =>
    (ρ g⁻¹).contDiff.comp_contDiffOn (hc g)).const_smul _

end Deriv

end ContRepresentation

namespace OpenPartialHomeomorph

section Equivariance

variable {𝕜 G X E F : Type*} [CommRing 𝕜] [Group G] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {χ : OpenPartialHomeomorph X E} {ρ : ContRepresentation 𝕜 G F} {c : X → F}
  {Θ : OpenPartialHomeomorph E F} (hΘ : EqOn Θ (ρ.bochnerAverage c ∘ χ.symm) Θ.source)

include hΘ

/-- On its domain, the Bochner chart is the Bochner average. -/
theorem bochnerChart_apply {y : X} (hy : y ∈ ((χ.trans Θ).restrInvariant G).source) :
    (χ.trans Θ).restrInvariant G y = ρ.bochnerAverage c y := by
  have hy₀ := (χ.trans Θ).restrInvariant_source_subset hy
  simp only [coe_restrInvariant, coe_trans, Function.comp_apply]
  calc
    Θ (χ y) = (ρ.bochnerAverage c ∘ χ.symm) (χ y) := hΘ hy₀.2
    _ = ρ.bochnerAverage c y := by
      rw [Function.comp_apply, χ.left_inv hy₀.1]

/-- The Bochner chart intertwines the action of `G` with `ρ`. -/
theorem bochnerChart_smul {y : X} (hy : y ∈ ((χ.trans Θ).restrInvariant G).source) (g : G) :
    (χ.trans Θ).restrInvariant G (g • y) = ρ g ((χ.trans Θ).restrInvariant G y) := by
  rw [bochnerChart_apply hΘ ((χ.trans Θ).smul_mem_restrInvariant_source hy g),
    bochnerChart_apply hΘ hy,
    ContRepresentation.bochnerAverage_smul]

/-- The target of the Bochner chart is invariant under `ρ`. -/
theorem map_mem_bochnerChart_target {w : F}
    (hw : w ∈ ((χ.trans Θ).restrInvariant G).target) (g : G) :
    ρ g w ∈ ((χ.trans Θ).restrInvariant G).target := by
  set e := (χ.trans Θ).restrInvariant G
  rw [← e.right_inv hw, ← bochnerChart_smul hΘ (e.map_target hw)]
  exact e.map_source ((χ.trans Θ).smul_mem_restrInvariant_source (e.map_target hw) g)

/-- The inverse of the Bochner chart intertwines `ρ` with the action of `G`. -/
theorem bochnerChart_symm_map {w : F} (hw : w ∈ ((χ.trans Θ).restrInvariant G).target) (g : G) :
    ((χ.trans Θ).restrInvariant G).symm (ρ g w) = g • ((χ.trans Θ).restrInvariant G).symm w := by
  set e := (χ.trans Θ).restrInvariant G
  rw [← e.right_inv hw, ← bochnerChart_smul hΘ (e.map_target hw), e.right_inv hw,
    e.left_inv ((χ.trans Θ).smul_mem_restrInvariant_source (e.map_target hw) g)]

end Equivariance

section AverageChart

variable {𝕜 G X E F : Type*} [NontriviallyNormedField 𝕜] [Group G] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {χ : OpenPartialHomeomorph X E} {ρ : ContRepresentation 𝕜 G F} {c : X → F}
  {D : E ≃L[𝕜] F} {z : E} {Θ : OpenPartialHomeomorph E F}
  (hΘ : EqOn Θ (ρ.bochnerAverage c ∘ χ.symm) Θ.source)

/-- In the coordinates of `χ`, the Bochner chart has strict derivative `D` at the base point. -/
theorem hasStrictFDerivAt_bochnerChart_comp_symm [CompleteSpace E]
    (hA : HasStrictFDerivAt (ρ.bochnerAverage c ∘ χ.symm) (D : E →L[𝕜] F) z)
    (hz : z ∈ χ.target) :
    HasStrictFDerivAt ((χ.trans (hA.toOpenPartialHomeomorph _)).restrInvariant G ∘ χ.symm)
      (D : E →L[𝕜] F) z := by
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [χ.eventually_right_inverse hz] with w hw
  simp [hw]

include hΘ

/-- In the coordinates of `χ`, the Bochner chart is `C^n` on any set where the maps
`w ↦ c (g • χ.symm w)` are, intersected with the domain of the chart. -/
theorem contDiffOn_bochnerChart_comp_symm {n : WithTop ℕ∞} {s : Set E}
    (hc : ∀ g : G, ContDiffOn 𝕜 n (fun w => c (g • χ.symm w)) s) :
    ContDiffOn 𝕜 n ((χ.trans Θ).restrInvariant G ∘ χ.symm)
      (s ∩ χ.symm ⁻¹' ((χ.trans Θ).restrInvariant G).source) :=
  ((ρ.contDiffOn_bochnerAverage_comp hc).mono inter_subset_left).congr fun _ hw =>
    bochnerChart_apply hΘ hw.2

/-- In the coordinates of `χ`, the inverse of the Bochner chart is `C^n` at a point `w` of its
target, provided that, in the coordinates of `χ`, the Bochner average is `C^n` with an invertible
derivative at the point corresponding to `w`. -/
theorem contDiffAt_comp_bochnerChart_symm [CompleteSpace E] {n : WithTop ℕ∞} {w : F}
    (hw : w ∈ ((χ.trans Θ).restrInvariant G).target) {D' : E ≃L[𝕜] F}
    (hD' : HasFDerivAt (ρ.bochnerAverage c ∘ χ.symm) (D' : E →L[𝕜] F)
      (χ (((χ.trans Θ).restrInvariant G).symm w)))
    (hc : ContDiffAt 𝕜 n (ρ.bochnerAverage c ∘ χ.symm)
      (χ (((χ.trans Θ).restrInvariant G).symm w))) :
    ContDiffAt 𝕜 n (χ ∘ ((χ.trans Θ).restrInvariant G).symm) w := by
  set e := (χ.trans Θ).restrInvariant G
  have hy := e.map_target hw
  have hyχ : e.symm w ∈ χ.source := ((χ.trans Θ).restrInvariant_source_subset hy).1
  have heq : e ∘ χ.symm =ᶠ[𝓝 (χ (e.symm w))] ρ.bochnerAverage c ∘ χ.symm := by
    have hmem : ∀ᶠ v in 𝓝 (χ (e.symm w)), χ.symm v ∈ e.source := by
      refine (χ.continuousAt_symm (χ.map_source hyχ)).preimage_mem_nhds ?_
      rw [χ.left_inv hyχ]
      exact e.open_source.mem_nhds hy
    filter_upwards [hmem] with v hv
    exact bochnerChart_apply hΘ hv
  have hw' : w ∈ (χ.symm.trans e).target := by
    rw [trans_target, symm_target]
    exact ⟨hw, hyχ⟩
  have hes : ⇑(χ.symm.trans e).symm = χ ∘ e.symm := by rw [coe_trans_symm, symm_symm]
  rw [← hes]
  refine (χ.symm.trans e).contDiffAt_symm hw' (f₀' := D') ?_ ?_ <;> rw [hes, coe_trans]
  · exact hD'.congr_of_eventuallyEq heq
  · exact hc.congr_of_eventuallyEq heq

end AverageChart

end OpenPartialHomeomorph

namespace TauCeti

section Isotropy

variable {𝕜 G X E : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {χ : OpenPartialHomeomorph X E} {x : X}

/-- The isotropy representation of `G` at a fixed point `x`, in the coordinates of a chart `χ`
around `x`: `g` acts by the derivative at `χ x` of the conjugated map `χ ∘ (g • ·) ∘ χ.symm`.
Multiplicativity is the chain rule at the fixed point. -/
def isotropyRepresentation (hxχ : x ∈ χ.source) (hx : ∀ g : G, g • x = x)
    (hd : ∀ g : G, DifferentiableAt 𝕜 (χ ∘ (g • ·) ∘ χ.symm) (χ x)) :
    ContRepresentation 𝕜 G E :=
  .ofMonoidHom
    { toFun g := fderiv 𝕜 (χ ∘ (g • ·) ∘ χ.symm) (χ x)
      map_one' := by
        rw [(χ.conj_one_smul_eventuallyEq (χ.map_source hxχ)).fderiv_eq, fderiv_id,
          ContinuousLinearMap.one_def]
      map_mul' g h := by
        have hfix : (χ ∘ (h • ·) ∘ χ.symm) (χ x) = χ x := by simp [χ.left_inv hxχ, hx]
        rw [(χ.conj_mul_smul_eventuallyEq hxχ ((hx h).symm ▸ hxχ) g).fderiv_eq,
          fderiv_comp (χ x) (by rw [hfix]; exact hd g) (hd h), hfix,
          ContinuousLinearMap.mul_def] }

/-- The isotropy representation acts by the derivative of the conjugated map. -/
@[simp]
theorem isotropyRepresentation_apply (hxχ : x ∈ χ.source) (hx : ∀ g : G, g • x = x)
    (hd : ∀ g : G, DifferentiableAt 𝕜 (χ ∘ (g • ·) ∘ χ.symm) (χ x)) (g : G) :
    isotropyRepresentation hxχ hx hd g = fderiv 𝕜 (χ ∘ (g • ·) ∘ χ.symm) (χ x) :=
  (rfl)

/-- If each conjugated map `χ ∘ (g • ·) ∘ χ.symm` has a strict derivative at `χ x`, then this
strict derivative is given by the isotropy representation. -/
theorem hasStrictFDerivAt_conj_smul_isotropyRepresentation (hxχ : x ∈ χ.source)
    (hx : ∀ g : G, g • x = x)
    {L : G → E →L[𝕜] E} (hL : ∀ g : G, HasStrictFDerivAt (χ ∘ (g • ·) ∘ χ.symm) (L g) (χ x))
    (g : G) :
    HasStrictFDerivAt (χ ∘ (g • ·) ∘ χ.symm)
      (isotropyRepresentation hxχ hx (fun g => (hL g).differentiableAt) g) (χ x) := by
  rw [isotropyRepresentation_apply, (hL g).hasFDerivAt.fderiv]
  exact hL g

end Isotropy

end TauCeti

namespace OpenPartialHomeomorph

section Linearization

variable {𝕜 G X E : Type*} [NontriviallyNormedField 𝕜] [Group G] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] [ContinuousConstSMul G X] in
/-- The Bochner average of `y ↦ χ y - χ x`, read in the coordinates of `χ`, has the identity as
strict derivative at `χ x`, when the conjugated maps have strict derivatives `σ g` there. -/
private theorem hasStrictFDerivAt_bochnerAverage_comp_symm (χ : OpenPartialHomeomorph X E) {x : X}
    (σ : ContRepresentation 𝕜 G E)
    (hσ : ∀ g : G, HasStrictFDerivAt (χ ∘ (g • ·) ∘ χ.symm) (σ g) (χ x)) :
    HasStrictFDerivAt (σ.bochnerAverage (fun y => χ y - χ x) ∘ χ.symm)
      ((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) (χ x) := by
  refine ContRepresentation.hasStrictFDerivAt_bochnerAverage_comp_of_intertwining fun g => ?_
  simpa using (hσ g).sub_const (χ x)

/-- **Bochner linearization** for a finite group. Let `G` act on `X` fixing `x`, let `χ` be an
`E`-valued chart around `x`, and suppose that each conjugated map `χ ∘ (g • ·) ∘ χ.symm` has strict
derivative `σ g` at `χ x`, where `σ` is a continuous representation of `G` on `E`. Then there is a
chart `e` around `x` with `G`-invariant domain inside that of `χ`, sending `x` to `0`, with
derivative the identity at `x` in the coordinates of `χ`, in which `g` acts linearly as `σ g`.
The proof takes the Bochner chart of `y ↦ χ y - χ x`. When the conjugated maps are strictly
differentiable at `χ x`, one can take `σ` to be `TauCeti.isotropyRepresentation`
(`TauCeti.hasStrictFDerivAt_conj_smul_isotropyRepresentation`). -/
theorem exists_equivariant_chart (χ : OpenPartialHomeomorph X E) {x : X} (hxχ : x ∈ χ.source)
    (hx : ∀ g : G, g • x = x) (σ : ContRepresentation 𝕜 G E)
    (hσ : ∀ g : G, HasStrictFDerivAt (χ ∘ (g • ·) ∘ χ.symm) (σ g) (χ x)) :
    ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ χ.source ∧
      (∀ g : G, ∀ y ∈ e.source, g • y ∈ e.source ∧ e (g • y) = σ g (e y)) ∧
      HasStrictFDerivAt (e ∘ χ.symm) (ContinuousLinearMap.id 𝕜 E) (χ x) := by
  have hA := hasStrictFDerivAt_bochnerAverage_comp_symm χ σ hσ
  have hΘ : EqOn (hA.toOpenPartialHomeomorph _)
      (σ.bochnerAverage (fun y => χ y - χ x) ∘ χ.symm)
      (hA.toOpenPartialHomeomorph _).source := fun _ _ => rfl
  let e₀ := χ.trans (hA.toOpenPartialHomeomorph _)
  have hxs : x ∈ (e₀.restrInvariant G).source :=
    e₀.mem_restrInvariant_source_of_forall_smul_eq hx
      ⟨hxχ, hA.mem_toOpenPartialHomeomorph_source⟩
  refine ⟨e₀.restrInvariant G, hxs, ?_, ?_,
    fun g y hy => ⟨e₀.smul_mem_restrInvariant_source hy g, bochnerChart_smul hΘ hy g⟩, ?_⟩
  · rw [bochnerChart_apply hΘ hxs, ContRepresentation.bochnerAverage_apply_of_forall_smul_eq _ _ hx,
      sub_self, map_zero]
  · exact fun y hy => (e₀.restrInvariant_source_subset hy).1
  · exact hasStrictFDerivAt_bochnerChart_comp_symm hA (χ.map_source hxχ)

omit [CompleteSpace E] in
/-- **The derivative representation detects the ineffective kernel.** In the setting of
`OpenPartialHomeomorph.exists_equivariant_chart`, an element of `G` acts as the identity near the
fixed point `x`, that is, lies in the germ kernel `TauCeti.MulAction.germKernel G x`, exactly when
its derivative `σ g` at `x`, in the coordinates of `χ`, is the identity. -/
theorem map_eq_one_iff_mem_germKernel (χ : OpenPartialHomeomorph X E) {x : X}
    (hxχ : x ∈ χ.source) (hx : ∀ g : G, g • x = x) (σ : ContRepresentation 𝕜 G E)
    (hσ : ∀ g : G, HasStrictFDerivAt (χ ∘ (g • ·) ∘ χ.symm) (σ g) (χ x)) (g : G) :
    σ g = 1 ↔ g ∈ TauCeti.MulAction.germKernel G x := by
  rw [TauCeti.MulAction.mem_germKernel]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- the Bochner average `a` is equivariant, and injective near `χ x` in the coordinates `χ`
    set a := σ.bochnerAverage (fun y => χ y - χ x)
    have hA : HasStrictFDerivAt (a ∘ χ.symm)
        ((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) (χ x) :=
      hasStrictFDerivAt_bochnerAverage_comp_symm χ σ hσ
    obtain ⟨s, hs, hinj⟩ := hA.exists_mem_nhds_injOn
    have hgx : g • x ∈ χ.source := by rwa [hx g]
    have hcont : ContinuousAt (fun y => χ (g • y)) x :=
      (χ.continuousAt hgx).comp_of_eq (continuous_const_smul g).continuousAt rfl
    filter_upwards [χ.open_source.mem_nhds hxχ, (χ.continuousAt hxχ).eventually_mem hs,
      (continuous_const_smul g).continuousAt.eventually_mem
        (by rw [hx g]; exact χ.open_source.mem_nhds hxχ),
      hcont.eventually_mem (by rw [hx g]; exact hs)] with y hy hys hgy hgys
    have hay : a (g • y) = a y := by
      simp only [a, ContRepresentation.bochnerAverage_smul, h, one_apply_eq_self]
    refine χ.injOn hgy hy (hinj hgys hys ?_)
    simp [hay, χ.left_inv hy, χ.left_inv hgy]
  · -- the conjugated map `χ ∘ (g • ·) ∘ χ.symm` agrees with the identity near `χ x`
    have hev : χ ∘ (g • ·) ∘ χ.symm =ᶠ[𝓝 (χ x)] id := by
      have hsymm : ∀ᶠ w in 𝓝 (χ x), g • χ.symm w = χ.symm w :=
        (χ.continuousAt_symm (χ.map_source hxχ)).eventually (by rwa [χ.left_inv hxχ])
      filter_upwards [χ.eventually_right_inverse (χ.map_source hxχ), hsymm] with w hw hgw
      simp [hgw, hw]
    rw [ContinuousLinearMap.one_def]
    exact (hσ g).hasFDerivAt.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)

end Linearization

section InvariantBall

variable {G X E : Type*} [Group G] [Fintype G] [TopologicalSpace X] [MulAction G X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Shrinking an equivariant chart to an invariant ball.** Let `e` be a chart centred at `x`,
with `G`-invariant domain, in which `G` acts linearly through a representation `σ` on a
finite-dimensional real inner product space. Inside any neighbourhood `s` of `x`, the chart `e`
restricts to a chart `e'` onto a positive strict sublevel set of the orbit-sum inner product of
`σ`, an open convex `σ`-invariant neighbourhood of `0`. The restriction `e'` has the same
underlying map as `e`, and its domain is `G`-invariant and preconnected. -/
theorem exists_target_eq_sumOfConjugatesInnerSublevel (e : OpenPartialHomeomorph X E)
    (σ : Representation ℝ G E) {x : X} (hxe : x ∈ e.source) (hex : e x = 0)
    (he : ∀ g : G, ∀ y ∈ e.source, g • y ∈ e.source ∧ e (g • y) = σ g (e y))
    {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ (e' : OpenPartialHomeomorph X E) (c : ℝ), 0 < c ∧ x ∈ e'.source ∧ ⇑e' = ⇑e ∧
      e'.source ⊆ e.source ∩ s ∧ e'.target = σ.sumOfConjugatesInnerSublevel c ∧
      IsPreconnected e'.source ∧
      ∀ g : G, ∀ y ∈ e'.source, g • y ∈ e'.source ∧ e' (g • y) = σ g (e' y) := by
  -- Choose an invariant sublevel set `W` among the coordinates of points of `interior s`.
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' interior s) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have h0 : (0 : E) ∈ e.target ∩ e.symm ⁻¹' interior s := by
    rw [← hex, mem_inter_iff, mem_preimage, e.left_inv hxe]
    exact ⟨e.map_source hxe, mem_interior_iff_mem_nhds.2 hs⟩
  obtain ⟨c, hc, hcV⟩ := σ.exists_pos_sumOfConjugatesInnerSublevel_subset hV h0
  set W := σ.sumOfConjugatesInnerSublevel c
  have hW : IsOpen W := σ.isOpen_sumOfConjugatesInnerSublevel c
  -- Restrict `e` to the points with coordinates in `W`.
  set e' := (e.symm.restrOpen W hW).symm
  have hcoe : ⇑e' = ⇑e := rfl
  have hmem {y : X} : y ∈ e'.source ↔ y ∈ e.source ∧ e y ∈ W := by
    simp [e']
  have htarget : e'.target = W := by
    have hWt : W ⊆ e.target := fun w hw => (hcV hw).1
    simpa [e'] using hWt
  refine ⟨e', c, hc, hmem.2 ⟨hxe, hex ▸ ?_⟩, hcoe, fun y hy => ⟨(hmem.1 hy).1, ?_⟩, htarget,
    ?_, fun g y hy => ?_⟩
  · simpa [W] using hc
  · have hyW := (hcV (hmem.1 hy).2).2
    rw [mem_preimage, e.left_inv (hmem.1 hy).1] at hyW
    exact interior_subset hyW
  · rw [← e'.symm_image_target_eq_source, htarget]
    exact (σ.convex_sumOfConjugatesInnerSublevel c).isPreconnected.image _
      (e'.continuousOn_symm.mono htarget.ge)
  · obtain ⟨hgy, hgye⟩ := he g y (hmem.1 hy).1
    rw [hcoe, hgye]
    refine ⟨hmem.2 ⟨hgy, ?_⟩, rfl⟩
    rw [hgye, ← mem_preimage, σ.preimage_sumOfConjugatesInnerSublevel]
    exact (hmem.1 hy).2

end InvariantBall

end OpenPartialHomeomorph
