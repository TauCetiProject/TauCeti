/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.UniformSpace.Compact

/-!
# Approximating finite measurable labels by relabeling

On a compact uniform space with a weakly regular finite measure, every finite measurable
label agrees with a relabeling of any sufficiently fine partition outside a set of
arbitrarily small measure. Closed cores in its fibers can be separated by a single entourage.

The approximation is `Measurable.exists_mem_uniformity_relabel_measure_ne_le`.
-/

public section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Uniformity

namespace Measurable

variable {X A : Type*} [UniformSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
  [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- For every measurable finite label and every positive error tolerance, there is an
entourage such that any label with atoms small for that entourage can be relabeled to
agree with the original label outside a set of measure at most the tolerance. -/
theorem exists_mem_uniformity_relabel_measure_ne_le [Nonempty A] {a : X → A}
    (ha : Measurable a) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U ∈ 𝓤 X, ∀ {B : Type*} (b : X → B), (∀ x y, b x = b y → (x, y) ∈ U) →
      ∃ g : B → A, μ {x | a x ≠ g (b x)} ≤ ε := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨F, hFc, hFa, hμF⟩ := ha.exists_isClosed_measure_compl_iUnion_le (μ := μ) hε
  have hdisj : Pairwise (Disjoint on F) := fun i j hij ↦
    disjoint_left.2 fun _ hx hy ↦ hij ((hFa i hx).symm.trans (hFa j hy))
  obtain ⟨U, hU, hUdisj⟩ :=
    exists_mem_uniformity_disjoint_image (fun i ↦ (hFc i).isCompact) hFc hdisj
  refine ⟨U, hU, fun {B} b hb ↦ ?_⟩
  let G := ⋃ i, F i
  have hf : FactorsThrough (fun x : G ↦ a x) (fun x : G ↦ b x) := by
    intro x y hxy
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.property
    obtain ⟨j, hj⟩ := mem_iUnion.1 y.property
    have hij : i = j := by
      by_contra h
      exact disjoint_left.1 (hUdisj h)
        (SetRel.mem_image.2 ⟨x, hi, hb x y hxy⟩)
        (SetRel.mem_image.2 ⟨y, hj, refl_mem_uniformity hU⟩)
    exact (hFa i hi).trans (hij.trans (hFa j hj).symm)
  refine ⟨Function.extend (fun x : G ↦ b x) (fun x : G ↦ a x)
    (fun _ ↦ Classical.arbitrary A), (measure_mono ?_).trans hμF⟩
  exact fun x hx hxG ↦ hx (hf.extend_apply (fun _ ↦ Classical.arbitrary A) ⟨x, hxG⟩).symm

end Measurable
