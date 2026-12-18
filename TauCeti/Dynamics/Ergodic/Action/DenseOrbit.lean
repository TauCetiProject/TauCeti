/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.GroupTheory.Subgroup.OneParameterRange
import Mathlib.Dynamics.Ergodic.Conservative
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Dense orbits of ergodic actions

For an ergodic action, almost every orbit meets each open set of positive measure.
A countable basis then gives a single conull set of points whose orbits are dense
in the support. For a one-parameter group preserving a finite measure,
`TauCeti.ae_dense_forward_tails` gives this density for each forward tail.
-/

public section

open Filter Set MeasureTheory MulAction
open scoped Topology

variable {G X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

variable [Group G] [MulAction G X]

section DenseOrbit

variable (G) [OpensMeasurableSpace X] [ContinuousConstSMul G X] [ErgodicSMul G X μ]

/-- For an ergodic action, almost every orbit meets a given open set of positive measure. -/
@[to_additive
  /-- For an ergodic additive action, almost every orbit meets an open set of positive measure. -/]
theorem MeasureTheory.ae_exists_smul_mem_of_isOpen {s : Set X} (hs : IsOpen s)
    (hμs : μ s ≠ 0) : ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ s := by
  let A := {x : X | ∃ g : G, g • x ∈ s}
  have ho : IsOpen A := by
    have : A = ⋃ g : G, (g • ·) ⁻¹' s := by ext; simp [A]
    rw [this]
    exact isOpen_iUnion fun g ↦ hs.preimage (continuous_const_smul g)
  have hi (g : G) : (g • ·) ⁻¹' A =ᵐ[μ] A := by
    refine ae_of_all μ fun x ↦ ?_
    simp only [mem_preimage, A, mem_ofPred_eq]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rwa [mul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩
  refine MeasureTheory.ae_mem_of_forall_preimage_smul_ae_eq_of_measure_ne_zero
      (s := A) ho.measurableSet.nullMeasurableSet hi ?_
  intro hA
  apply hμs
  apply measure_mono_null _ hA
  exact fun x hx ↦ ⟨1, by rwa [one_smul]⟩

open TopologicalSpace in
/-- For an ergodic action with continuous translations on a second-countable space,
almost every orbit has closure equal to the support.
The acting group need not be countable. -/
@[to_additive ae_closure_addOrbit_eq_support
  /-- For an ergodic additive action with continuous translations on a second-countable space,
almost every orbit has closure equal to the support. -/]
theorem MeasureTheory.ae_closure_orbit_eq_support [SecondCountableTopology X] :
    ∀ᵐ x ∂μ, closure (orbit G x) = μ.support := by
  have hb := isBasis_countableBasis X
  have h : ∀ᵐ x ∂μ, ∀ s ∈ countableBasis X, μ s ≠ 0 → ∃ g : G, g • x ∈ s := by
    rw [ae_ball_iff (countable_countableBasis X)]
    intro s hs
    by_cases hμs : μ s = 0
    · simp [hμs]
    exact (ae_exists_smul_mem_of_isOpen G (hb.isOpen hs) hμs).mono fun _ hx _ ↦ hx
  filter_upwards [h, Measure.support_mem_ae (μ := μ)] with x hx hxs
  refine Subset.antisymm
    (closure_minimal (Measure.orbit_subset_support hxs) Measure.isClosed_support) ?_
  intro y hy
  refine hb.mem_closure_iff.mpr fun t ht hyt ↦ ?_
  have hμt := hb.nhds_hasBasis.mem_measureSupport.mp hy t ⟨ht, hyt⟩
  obtain ⟨g, hg⟩ := hx t ht hμt.ne'
  exact ⟨g • x, hg, g, rfl⟩

end DenseOrbit

namespace TauCeti

variable [BorelSpace X] [SecondCountableTopology X] [ContinuousConstSMul G X]
  {u : ℝ → G} (hm : ∀ s t, u (s + t) = u s * u t) [IsFiniteMeasure μ]

/-- Under an ergodic one-parameter action, almost every forward trajectory remains
dense in the support after any starting time. -/
theorem ae_dense_forward_tails [ErgodicSMul (Subgroup.oneParameterRange u hm) X μ] :
    ∀ᵐ y ∂μ, ∀ T : ℝ, μ.support ⊆ closure ((fun t ↦ u t • y) '' Ici T) := by
  let U := Subgroup.oneParameterRange u hm
  have hp : MeasurePreserving (u 1 • ·) μ μ :=
    measurePreserving_smul (⟨u 1, Subgroup.mem_oneParameterRange_self u hm 1⟩ : U) μ
  filter_upwards [MeasureTheory.ae_closure_orbit_eq_support U (μ := μ),
    hp.conservative.ae_frequently_mem_of_mem_nhds] with y hd hr
  intro T
  rw [← hd, orbit_oneParameterRange]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨s, rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro V hv
  have hv' := (continuous_const_smul (u s)).continuousAt hv
  obtain ⟨n, hn, ht⟩ := ((hr _ hv').and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T - s)))).exists
  let φ := MonoidHom.mk' (fun t : Multiplicative ℝ ↦ u t.toAdd)
    (fun s t ↦ hm s.toAdd t.toAdd)
  have he : u 1 ^ n = u n := by
    simpa [φ, toAdd_pow, nsmul_eq_mul] using
      (map_pow φ (Multiplicative.ofAdd 1) n).symm
  rw [smul_iterate, he] at hn
  exact ⟨_, hn, s + n, sub_le_iff_le_add'.mp ht, by simp [hm, mul_smul]⟩

end TauCeti
