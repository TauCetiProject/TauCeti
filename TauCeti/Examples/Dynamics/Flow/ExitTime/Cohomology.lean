/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConstantVelocity
public import TauCeti.Dynamics.Flow.ExitTime.Cohomology
public import TauCeti.Dynamics.Flow.ExitTime.Level
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Checks: the injectivity lemma needs its cup-product hypothesis

The injectivity lemma of Conley and Zehnder
(`Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`) says: if `P` is a compact set
on which the exit time of a flow is continuous, `L ⊆ P` is the exit set of the points of exit time
zero, and cup product with some class `u ∈ H^K(P, L)` is injective on `Hⁿ(P)`, then restriction
`Hⁿ(P) → Hⁿ(Inv P)` to the maximal invariant subset is injective. This file checks, on the
cylinder, that the cup-product hypothesis cannot be dropped.

On `S¹ × ℝ`, with `S¹ = ℝ / ℤ`, the flow `ϕ t (θ, y) = (θ, y + t)` of the field `∂_y`
(`TauCeti.Examples.VerticalFlow.verticalFlow`) moves every point up at unit speed. Let
`P = S¹ × [0, 1]` (`TauCeti.Examples.VerticalFlow.cylinder`).

* A point `(θ, y)` of `P` leaves `P` at time `1 - y`
  (`TauCeti.Examples.VerticalFlow.exitTime_verticalFlow`), so the exit set `L` is the upper circle
  `S¹ × {1}` (`TauCeti.Examples.VerticalFlow.exitTime_verticalFlow_eq_zero_iff`), and the exit time
  is continuous on `P` (`TauCeti.Examples.VerticalFlow.continuousOn_exitTime_verticalFlow`).
* Every point leaves `P`, so its maximal invariant subset is empty
  (`TauCeti.Examples.VerticalFlow.setOf_forall_verticalFlow_mem_cylinder_eq_empty`).
* The flow stopped at the exit after time `1` pushes all of `P` into `L`, and is homotopic to the
  identity of the pair `(P, L)`. So `H^K(P, L)` is a quotient of `H^K(P, P) = 0`, and vanishes
  in every degree and for all coefficients
  (`TauCeti.Examples.VerticalFlow.subsingleton_relativeCohomology_verticalFlow`).
* Hence for nontrivial coefficients, cup product with any class `u ∈ H^K(P, L)` is not injective
  on `H⁰(P) ≠ 0`: the hypothesis of the injectivity lemma fails for every `u`
  (`TauCeti.Examples.VerticalFlow.not_injective_relativeCohomologyCup_verticalFlow`). Its
  conclusion fails too: restriction `H⁰(P) → H⁰(∅) = 0` is not injective
  (`TauCeti.Examples.VerticalFlow.not_injective_cohomologyMap_subtypeVal_verticalFlow`).

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Inventiones Mathematicae 73 (1983), 33–49.
-/

public section

open Set TauCeti.AlexanderSpanier
open scoped ENNReal NNReal

namespace TauCeti.Examples.VerticalFlow

/-- The flow `ϕ t (θ, y) = (θ, y + t)` of the vertical unit field `∂_y` on the cylinder
`S¹ × ℝ`, `S¹ = ℝ / ℤ`: the product of the identity flow of the circle with the flow of the
constant field `1` on `ℝ`. -/
def verticalFlow : Flow ℝ (AddCircle (1 : ℝ) × ℝ) :=
  (Flow.id ℝ (AddCircle (1 : ℝ))).prod (constantVelocityFlow (1 : ℝ))

@[simp]
theorem verticalFlow_apply (t : ℝ) (z : AddCircle (1 : ℝ) × ℝ) :
    verticalFlow t z = (z.1, z.2 + t) := by
  simp [verticalFlow]

/-- The compact cylinder `P = S¹ × [0, 1]`. -/
def cylinder : Set (AddCircle (1 : ℝ) × ℝ) :=
  univ ×ˢ Icc 0 1

@[simp]
theorem mem_cylinder {z : AddCircle (1 : ℝ) × ℝ} : z ∈ cylinder ↔ z.2 ∈ Icc (0 : ℝ) 1 := by
  simp [cylinder]

/-- The cylinder is the band `g⁻¹[0, 1]` of the height `g (θ, y) = 1 - y`, which decreases at unit
speed along the flow. -/
private theorem cylinder_eq_preimage :
    cylinder = (fun z : AddCircle (1 : ℝ) × ℝ ↦ 1 - z.2) ⁻¹' Icc 0 1 := by
  ext z
  simp only [mem_cylinder, mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith

private theorem continuous_height : Continuous fun z : AddCircle (1 : ℝ) × ℝ ↦ 1 - z.2 :=
  continuous_const.sub continuous_snd

private theorem antitone_height (z : AddCircle (1 : ℝ) × ℝ) :
    Antitone fun t ↦ 1 - (verticalFlow t z).2 :=
  fun _ _ h ↦ by simp only [verticalFlow_apply]; linarith

private theorem height_lt {c : ℝ} (z : AddCircle (1 : ℝ) × ℝ) (hz : 1 - z.2 = c) (t : ℝ)
    (ht : 0 < t) : 1 - (verticalFlow t z).2 < c := by
  simp only [verticalFlow_apply]
  linarith

/-- The cylinder `S¹ × [0, 1]` is compact. -/
theorem isCompact_cylinder : IsCompact cylinder :=
  isCompact_univ.prod isCompact_Icc

/-- The cylinder `S¹ × [0, 1]` is closed in `S¹ × ℝ`. -/
theorem isClosed_cylinder : IsClosed cylinder :=
  isClosed_univ.prod isClosed_Icc

/-- **Check.** A point `(θ, y)` of the cylinder `S¹ × [0, 1]` leaves it under the flow of `∂_y` at
time `1 - y`. -/
theorem exitTime_verticalFlow {z : AddCircle (1 : ℝ) × ℝ} (hz : z ∈ cylinder) :
    verticalFlow.exitTime cylinder z = ENNReal.ofReal (1 - z.2) := by
  have h₁ : z.2 ≤ 1 := (mem_cylinder.1 hz).2
  rw [cylinder_eq_preimage] at hz ⊢
  exact (Flow.exitTime_preimage_Icc_eq_ofReal_iff continuous_height antitone_height
    (fun y hy ↦ height_lt y hy) hz (sub_nonneg.2 h₁)).2 (by simp)

/-- **Check.** A point of the cylinder leaves it at once exactly when it lies on the upper circle
`S¹ × {1}`: this circle is the exit set. -/
theorem exitTime_verticalFlow_eq_zero_iff {z : AddCircle (1 : ℝ) × ℝ} (hz : z ∈ cylinder) :
    verticalFlow.exitTime cylinder z = 0 ↔ z.2 = 1 := by
  rw [exitTime_verticalFlow hz, ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun h ↦ le_antisymm (mem_cylinder.1 hz).2 h, fun h ↦ h.ge⟩

/-- **Check.** The exit time from the cylinder is continuous on the cylinder. -/
theorem continuousOn_exitTime_verticalFlow :
    ContinuousOn (verticalFlow.exitTime cylinder) cylinder := by
  rw [cylinder_eq_preimage]
  exact Flow.continuousOn_exitTime_preimage_Icc continuous_height antitone_height
    (fun y hy ↦ height_lt y hy) (fun y hy ↦ height_lt y hy)

/-- **Check.** Every point leaves the cylinder: the maximal invariant subset
`Inv(P) = {z | ∀ t, ϕ t z ∈ P}` of `P = S¹ × [0, 1]` is empty. -/
theorem setOf_forall_verticalFlow_mem_cylinder_eq_empty :
    {z | ∀ t, verticalFlow t z ∈ cylinder} = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  have h₀ := (mem_cylinder.1 (hz 0)).1
  have h₂ := (mem_cylinder.1 (hz 2)).2
  simp only [verticalFlow_apply, add_zero] at h₀ h₂
  linarith

/-- **Check.** The relative cohomology of the cylinder `P = S¹ × [0, 1]` modulo its exit set `L`
for the flow of `∂_y`, the upper circle, vanishes in every degree and for all coefficients. -/
theorem subsingleton_relativeCohomology_verticalFlow {R : Type*} [Ring R] {M : Type*}
    [AddCommGroup M] [Module R M] {L : Set cylinder}
    (hL : ∀ x : cylinder, x ∈ L ↔ verticalFlow.exitTime cylinder x = 0) (K : ℕ) :
    Subsingleton (relativeCohomology R M L K) := by
  -- Every point of the cylinder leaves it by time `1`, so the flow stopped at the exit after
  -- time `1` makes `H^K(P, L)` a quotient of `H^K(P, P) = 0`.
  have hE : {x : cylinder | verticalFlow.exitTime cylinder x ≤ (1 : ℝ≥0)} = univ :=
    eq_univ_of_forall fun x ↦ by
      rw [mem_ofPred_eq, exitTime_verticalFlow x.property, ENNReal.coe_one]
      exact ENNReal.ofReal_le_one.2 (by linarith [(mem_cylinder.1 x.property).1])
  have hsurj := Flow.surjective_homologyMap_relativeCochainComplexMap_id (R := R) (M := M)
    isClosed_cylinder isCompact_cylinder continuousOn_exitTime_verticalFlow hL 1
    (hE ▸ mapsTo_univ _ _) K
  -- The set of points leaving by time `1` is `univ` only propositionally; generalize it to
  -- substitute `univ` in the dependent type of `hsurj`.
  revert hsurj
  generalize {x : cylinder | verticalFlow.exitTime cylinder x ≤ (1 : ℝ≥0)} = E at hE ⊢
  subst hE
  have := subsingleton_relativeCohomology_univ R M (X := cylinder) K
  exact fun hsurj ↦ hsurj.subsingleton

private instance : Nonempty cylinder :=
  ⟨⟨(0, 0), mem_cylinder.2 ⟨le_rfl, zero_le_one⟩⟩⟩

/-- **Check.** The hypothesis of the injectivity lemma fails for the flow of `∂_y` on the cylinder
`P = S¹ × [0, 1]`: for nontrivial coefficients and every class `u ∈ H^K(P, L)`, cup product with
`u` is not injective on `H⁰(P)`, since `H⁰(P) ≠ 0` while `H^K(P, L) = 0`. -/
theorem not_injective_relativeCohomologyCup_verticalFlow {R : Type*} [CommRing R] {Λ : Type*}
    [Ring Λ] [Algebra R Λ] [Nontrivial Λ] {L : Set cylinder}
    (hL : ∀ x : cylinder, x ∈ L ↔ verticalFlow.exitTime cylinder x = 0) {K : ℕ}
    (u : relativeCohomology R Λ L K) :
    ¬Function.Injective fun v : cohomology R cylinder Λ 0 ↦
      relativeCohomologyCup R Λ L 0 K (0 + K) rfl v u := by
  have := subsingleton_relativeCohomology_verticalFlow (R := R) (M := Λ) hL (0 + K)
  have := nontrivial_cohomology_zero R cylinder Λ
  exact fun h ↦ not_subsingleton _ h.subsingleton

/-- **Check.** The conclusion of the injectivity lemma fails for the flow of `∂_y` on the cylinder
`P = S¹ × [0, 1]`: for nontrivial coefficients, restriction from `H⁰(P)` to the cohomology of the
maximal invariant subset, which is empty, is not injective. -/
theorem not_injective_cohomologyMap_subtypeVal_verticalFlow {R : Type*} [Ring R] {M : Type*}
    [AddCommGroup M] [Module R M] [Nontrivial M] :
    ¬Function.Injective (cohomologyMap R M
      (ContinuousMap.subtypeVal {x : cylinder | ∀ t, verticalFlow t x ∈ cylinder}) 0).hom := by
  have : IsEmpty {x : cylinder | ∀ t, verticalFlow t x ∈ cylinder} :=
    ⟨fun x ↦ (setOf_forall_verticalFlow_mem_cylinder_eq_empty.subset x.property :
      (x : AddCircle (1 : ℝ) × ℝ) ∈ (∅ : Set _))⟩
  have := subsingleton_cohomology_of_isEmpty R M
    (X := {x : cylinder | ∀ t, verticalFlow t x ∈ cylinder}) 0
  have := nontrivial_cohomology_zero R cylinder M
  exact fun h ↦ not_subsingleton _ h.subsingleton

end TauCeti.Examples.VerticalFlow
