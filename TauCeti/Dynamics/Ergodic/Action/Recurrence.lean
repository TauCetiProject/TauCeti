/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.Topology.Instances.NNReal

/-!
# Recurrence inside a prescribed measurable set

At a point where the orbit map is open, returns to neighborhoods of the point
lift to elements of the monoid near its identity. The conservative map need not
come from the action.

Let a σ-compact topological group act continuously and transitively on a
Hausdorff Baire space with a finite nonzero invariant Borel measure.
Any continuous character into `ℝ≥0` that is trivial on one stabilizer is trivial
on the group. This applies to the modular character in the unimodularity criterion.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory.Conservative

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] {ν : Measure Y} {T : Y → Y}

/-- For almost every `y ∈ Q` with an open orbit map, each neighborhood `V` of the identity
gives infinitely many returns to `Q` of the form `g • y` with `g ∈ V`. -/
theorem ae_frequently_smul_return (G : Type*) [Monoid G] [TopologicalSpace G]
    [MulAction G Y]
    (hT : Conservative T ν) {Q : Set Y} (hQ : NullMeasurableSet Q ν) :
    ∀ᵐ y ∂ν, y ∈ Q → IsOpenMap (fun g : G ↦ g • y) → ∀ V ∈ 𝓝 (1 : G),
      ∃ᶠ n in atTop, T^[n] y ∈ Q ∧ ∃ g ∈ V, g • y = T^[n] y := by
  filter_upwards [hT.ae_frequently_mem_inter hQ] with y hy hyQ ho V hV
  have hm := ho.image_mem_nhds hV
  rw [one_smul] at hm
  exact hy hyQ _ hm

end MeasureTheory.Conservative

open scoped NNReal

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G]
  [TopologicalSpace X] [T2Space X] [BaireSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X]
  (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] [SMulInvariantMeasure G X μ]

include μ in
/-- Let a σ-compact topological group act continuously and transitively on a
Hausdorff Baire space with a finite nonzero invariant Borel measure.
A continuous character into `ℝ≥0` that is trivial on one stabilizer is trivial on the group. -/
theorem monoidHom_apply_eq_one_of_eq_one_on_stabilizer (χ : G →* ℝ≥0) (hc : Continuous χ)
    (x : X) (hker : ∀ h ∈ MulAction.stabilizer G x, χ h = 1) (g : G) : χ g = 1 := by
  have hfac : Function.FactorsThrough χ (fun b : G ↦ b • x) := by
    intro b c h
    exact χ.eq_iff.mpr (MonoidHom.mem_ker.mpr (hker _
      ((TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer x c b).mp h.symm)))
  obtain ⟨F, hF⟩ := (Function.factorsThrough_iff ⇑χ).mp hfac
  have hcont : Continuous F := by
    rw [(TauCeti.isOpenQuotientMap_smul_of_sigmaCompact G x).isQuotientMap.continuous_iff, ← hF]
    exact hc
  have hval (b : G) : F (b • x) = χ b := congrFun hF.symm b
  have hle (a : G) : χ a ≤ 1 := by
    by_contra! ha
    have hlt (y : X) : F y < F (a • y) := by
      obtain ⟨b, rfl⟩ := MulAction.exists_smul_eq G x y
      rw [← mul_smul, hval, hval, map_mul]
      exact lt_mul_of_one_lt_left ((Group.isUnit b).map χ).ne_zero.bot_lt ha
    obtain ⟨y, hy⟩ := ((measurePreserving_smul a μ).conservative.comp_ae_eq_of_ae_le_comp
      hcont.measurable.nullMeasurable (Eventually.of_forall fun y ↦ (hlt y).le)).exists
    exact (hlt y).ne hy.symm
  exact χ.eq_one_of_mem_of_forall_le (K := ⊤) (M := 1) (fun a _ ↦ hle a) (Subgroup.mem_top g)

end MeasureTheory
