/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Basic
public import TauCeti.MeasureTheory.Group.Action.Overlap
public import TauCeti.MeasureTheory.Constructions.BorelSpace.LocallyClosed
import TauCeti.Topology.Algebra.MulAction.Basic
public import TauCeti.MeasureTheory.Measure.Support.Projected
import TauCeti.Topology.Algebra.GroupAction.Covering
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# Left invariance of minimal supports

Inside an injective orbit chart, small translates of a positive piece
overlap it in positive measure. Minimality extends this overlap to
the entire algebraic set. The stabilizer is therefore open.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open TauCeti Filter MeasureTheory MulAction Set
open scoped Topology Pointwise

namespace TauCeti

namespace IsMinimalAlgebraicSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : IsMinimalAlgebraicSupport c x ν M) (ha : HasAlgebraicTranslates c) (hc : Continuous c)
  (U : Subgroup G) [SMulInvariantMeasure U X ν]

include hM ha hc

/-- Small elements of the acting group preserve the minimal support. -/
private theorem eventually_mapsTo : ∀ᶠ u : U in 𝓝 1, MapsTo (fun y ↦ u.val * y) M M := by
  let π : G → X := fun g ↦ g • x
  have hπ : Continuous π := TauCeti.continuous_smul_const x
  obtain ⟨a, h⟩ :=
    essentialLifts_nonempty π ν M (HereditarilyLindelofSpace.isLindelof _) hM.measure_ne_zero
  obtain ⟨W, hw, hi⟩ := isLocallyInjective_iff_nhds.mp
    (TauCeti.isLocallyInjective_smul_const (H := G) (y := x)) a
  have hf : Continuous (fun p : U × G ↦ p.1.val * p.2) := by fun_prop
  obtain ⟨D, hd, V, hv, hs⟩ := mem_nhds_prod_iff.mp
    ((hf.tendsto (1, a)) (show W ∈ 𝓝 ((1 : U).val * a) by simpa using hw))
  have hs' (u : U) (hu : u ∈ D) (y : G) (hy : y ∈ interior V) : u.val * y ∈ W :=
    hs (show (u, y) ∈ D ×ˢ V from ⟨hu, interior_subset hy⟩)
  have hvw : interior V ⊆ W := fun y hy ↦ by
    simpa using hs' 1 (mem_of_mem_nhds hd) y hy
  let S := π '' (M ∩ interior V)
  have hS : MeasurableSet S := hπ.measurableSet_image_of_isLocallyClosed
    ((hM.algebraic.isClosed hc).isLocallyClosed.inter isOpen_interior.isLocallyClosed)
  have hp : ν S ≠ 0 :=
    ((mem_essentialLifts_iff π ν M).mp h).2 _ (interior_mem_nhds.mpr hv)
  filter_upwards [hd, eventually_measure_inter_preimage_ne_zero U hS.nullMeasurableSet hp
    (measure_ne_top _ _)]
    with u hu hpos
  have hr : ν (π '' (M ∩ (fun y ↦ u.val * y * 1) ⁻¹' M)) ≠ 0 := by
    apply mt (measure_mono_null _)
    · exact hpos
    rintro _ ⟨⟨b, ⟨hb, hbV⟩, rfl⟩, ⟨z, ⟨hz, hzV⟩, hz'⟩⟩
    simp only [π, Subgroup.smul_def] at hz'
    have he : z = u.val * b := hi (hvw hzV) (hs' u hu b hbV)
      (by simpa only [mul_smul] using hz')
    exact ⟨b, ⟨hb, show u.val * b * 1 ∈ M by rw [mul_one, ← he]; exact hz⟩, rfl⟩
  simpa only [mul_one] using hM.mapsTo_of_measure_ne_zero ha u.val 1 hr

/-- Every element of the connected group `U` preserves the minimal support
by left multiplication. -/
theorem mul_mem [ConnectedSpace U] {u : G} (hu : u ∈ U) {a : G} (ha' : a ∈ M) : u * a ∈ M := by
  let H := stabilizer U M
  have he := hM.eventually_mapsTo ha hc U
  have hh : (H : Set U) ∈ 𝓝 (1 : U) := by
    filter_upwards [he, (continuous_inv.tendsto (1 : U)).eventually (by simpa using he)]
      with v hv hv'
    refine mem_stabilizer_set.mpr fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ hv hb⟩
    simpa using (show v.val⁻¹ * (v.val * b) ∈ M from hv' hb)
  have ho := H.isOpen_of_mem_nhds hh
  have hall : (H : Set U) = univ := IsClopen.eq_univ ⟨H.isClosed_of_isOpen ho, ho⟩
    ⟨1, H.one_mem⟩
  have hmem : (⟨u, hu⟩ : U) ∈ H := show _ ∈ (H : Set U) by rw [hall]; trivial
  exact (mem_stabilizer_set.mp hmem a).mpr ha'

end IsMinimalAlgebraicSupport

end TauCeti
