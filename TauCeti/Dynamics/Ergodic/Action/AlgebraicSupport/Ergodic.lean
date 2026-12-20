/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.RightInvariant
public import TauCeti.Dynamics.Ergodic.Action.ErgodicIntersection
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# Ergodicity relates essential lifts

An orbit segment connecting two small neighborhoods produces a right
translation of the minimal set. Passing to limits relates any two
essential lifts. A second use of minimality removes the restriction
on the destination.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open TauCeti Subgroup MeasureTheory Set MulAction Filter
open scoped Topology

namespace TauCeti.IsMinimalAlgebraicSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : IsMinimalAlgebraicSupport c x ν M) (ha : HasAlgebraicTranslates c) (hc : Continuous c)
  {U : Subgroup G} [ConnectedSpace U] [ErgodicSMul U X ν]
  {P : G → Prop} (hU : GeneratedByFlows U P)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, P (u t)) → HasPolynomialTranslates c u)

include hM ha hc hU hp

/-- A right translation between any two essential lifts preserves the set. -/
theorem mul_inv_mul_mem_of_essential {a b y : G}
    (ha' : a ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    (hb' : b ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    (hy : y ∈ M) : y * a⁻¹ * b ∈ M := by
  let π : G → X := fun g ↦ g • x
  have hπ : Continuous π := TauCeti.continuous_smul_const x
  have hclosed := hM.algebraic.isClosed hc
  have : SecondCountableTopology U := inferInstanceAs (SecondCountableTopology (U : Set G))
  have := countable_stabilizer_of_discrete (G := G) x
  by_contra hn
  have hcont : Continuous (fun p : G × G ↦ y * p.1⁻¹ * p.2) := by fun_prop
  obtain ⟨V, hv, W, hw, hs⟩ := mem_nhds_prod_iff.mp
    ((hcont.tendsto (a, b)) (hclosed.isOpen_compl.mem_nhds hn))
  have hA := ((mem_essentialLifts_iff π ν M).mp ha').2 V hv
  have hB := ((mem_essentialLifts_iff π ν M).mp hb').2 (interior W) (interior_mem_nhds.mpr hw)
  obtain ⟨u, hu⟩ := exists_measure_inter_preimage_smul_ne_zero U hA hB
    (hπ.measurableSet_image_of_isLocallyClosed
      (hclosed.isLocallyClosed.inter isOpen_interior.isLocallyClosed)).nullMeasurableSet
  have hg := (measurePreserving_smul u ν).quasiMeasurePreserving.ae (hM.ae_mul_right ha)
  obtain ⟨z, ⟨⟨v, ⟨hvM, hvV⟩, hvz⟩, ⟨w, ⟨hwM, hwW⟩, hwz⟩⟩, he, hright⟩ :=
    ((frequently_ae_iff.mpr hu).and_eventually ((ae_mem_essentialLifts π ν M).and hg)).exists
  have huv := hM.mul_mem ha hc U u.property hvM
  have heq : (u.val * v) • x = u • z := by
    rw [mul_smul]
    exact congrArg (fun z : X ↦ u • z) hvz
  have hr := hM.mul_group_mem ha hc hU hp (he v hvM hvz) hy u.property
  have hh := hright _ huv heq _ hwM hwz _ hr
  exact hs (show (v, w) ∈ V ×ˢ W from ⟨hvV, interior_subset hwW⟩)
    (by simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hh)

/-- Every right translation from an essential lift to a point in the set
preserves the entire set. -/
theorem mul_inv_mul_mem {a b y : G}
    (ha' : a ∈ essentialLifts (fun g : G ↦ g • x) ν M)
    (hb : b ∈ M) (hy : y ∈ M) : y * a⁻¹ * b ∈ M := by
  let π : G → X := fun g ↦ g • x
  have h : ν (π '' (M ∩ (fun z ↦ y * a⁻¹ * z * 1) ⁻¹' M)) ≠ 0 := by
    intro hz
    apply hM.positive
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_mem_essentialLifts π ν M, measure_eq_zero_iff_ae_notMem.mp hz]
      with z he hzero
    rintro ⟨w, hw, hwz⟩
    have hmem := hM.mul_inv_mul_mem_of_essential ha hc hU hp ha' (he _ hw hwz) hy
    exact hzero ⟨w, ⟨hw, by simpa using hmem⟩, hwz⟩
  simpa using hM.mapsTo_of_positive ha (y * a⁻¹) 1 h hb

end TauCeti.IsMinimalAlgebraicSupport
