/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Averages along the orbits of a group action

Let a group `G` with a measure `ν` act on `M`. The average of a map `φ` on `M` along the orbits is
the map `x ↦ ∫ φ (a • x) dν(a)`. If `ν` is right-invariant, it is constant on orbits
(`TauCeti.integral_smul_smul_eq`).

For a proper action and a continuous `β ≥ 0` whose support meets the preimage of every compact set
of orbits in a compact set, the average is positive at every point whose orbit meets the set where
`β` is nonzero (`TauCeti.integral_smul_pos`). So dividing `β` by its average gives a weight whose
integral along each of these orbits is one. Smoothness of such averages is in
`TauCeti.Geometry.Manifold.GroupAction.InvariantCutoff`.
-/

public section

open MeasureTheory MulAction Set

namespace TauCeti

/-- **Orbit averages are invariant.** The average `x ↦ ∫ φ (a • x) da` of a map along the orbits of
a group action, against a right-invariant measure, is invariant. -/
theorem integral_smul_smul_eq {G M V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MulAction G M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure G)
    [ν.IsMulRightInvariant] (φ : M → V) (b : G) (x : M) :
    ∫ a, φ (a • b • x) ∂ν = ∫ a, φ (a • x) ∂ν := by
  simpa only [smul_smul] using integral_mul_right_eq_self (μ := ν) (fun a ↦ φ (a • x)) b

/-- **Orbit averages are positive.** For a proper action, let `β ≥ 0` be continuous with support
meeting the preimage of every compact set of orbits in a compact set. The average `∫ β (a • x) da`
against a measure which is positive on nonempty open sets is positive if `β` is nonzero somewhere on
the orbit of `x`. -/
theorem integral_smul_pos {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [TopologicalSpace M] [MulAction G M] [ProperSMul G M] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] {β : M → ℝ} (hβc : Continuous β)
    (hβ0 : ∀ x, 0 ≤ β x)
    (hβ : ∀ ⦃L : Set (orbitRel.Quotient G M)⦄, IsCompact L →
      IsCompact (tsupport β ∩ Quotient.mk (orbitRel G M) ⁻¹' L))
    {a : G} {x : M} (hx : β (a • x) ≠ 0) : 0 < ∫ a, β (a • x) ∂ν := by
  have hc : Continuous fun b : G ↦ b • x := continuous_id.smul continuous_const
  -- The orbit map of `x` is proper, so `b ↦ β (b • x)` has compact support.
  have hKc : IsClosed ((fun b : G ↦ b • x) ⁻¹' tsupport β) := (isClosed_tsupport β).preimage hc
  have hK : IsCompact ((fun b : G ↦ b • x) ⁻¹' tsupport β) :=
    ((ProperSMul.isProperMap_smul_const (G := G) x).isCompact_preimage
      (hβ (isCompact_singleton (x := Quotient.mk _ x)))).of_isClosed_subset hKc
        fun b hb ↦ ⟨hb, Quotient.sound ⟨b, rfl⟩⟩
  exact (hβc.comp hc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (.intro' hK hKc fun _ hb ↦ image_eq_zero_of_notMem_tsupport (f := β) hb)
    (fun _ ↦ hβ0 _) hx

end TauCeti
