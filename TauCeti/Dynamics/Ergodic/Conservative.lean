/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.CountableSeparating
import TauCeti.Topology.Sets.OuterInnerLimit

/-!
# Poincaré recurrence for open sets and invariance of sub-invariant functions

Let `f` be a conservative self-map of a topological space `α` with a measure `μ` for which open
sets are measurable, for instance a measurable map preserving a finite measure
(`MeasureTheory.MeasurePreserving.conservative`). Mathlib's Poincaré recurrence theorem
`MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem` says that almost every point of a
measurable set `s` returns to `s` infinitely often.

When `μ` has full support, that is, every nonempty open set has positive measure
(`MeasureTheory.Measure.IsOpenPosMeasure`), this gives the topological form of the recurrence
theorem: every nonempty open set `U` contains a point whose forward orbit returns to `U`
infinitely often (`MeasureTheory.Conservative.exists_mem_frequently_iterate_mem_of_isOpen`): by
`MeasureTheory.Conservative.frequently_ae_mem_and_frequently_image_mem`, the points of a set of
positive measure that return to it infinitely often form a set of positive measure. In particular
some point of `U` returns to `U` after a positive number of iterates. Together with the
almost-everywhere recurrence to every neighbourhood of the starting point on a second countable
space, `MeasureTheory.Conservative.ae_frequently_mem_of_mem_nhds`, this is the form in which the
recurrence theorem is applied to area-preserving maps of surfaces of finite area and to
symplectomorphisms of symplectic manifolds of finite volume.

No symplectic or smooth structure is involved: the statement is about measures alone.

For any conservative map `T`, Poincaré recurrence also implies that any null-measurable function
`h` into a second-countable order-topological linear order with `[OpensMeasurableSpace β]`
satisfying `h ≤ᵐ[μ] h ∘ T` is almost everywhere `T`-invariant
(`MeasureTheory.Conservative.comp_ae_eq_of_ae_le_comp`).

For a projection from a second-countable subspace, `Conservative.ae_exists_lift_return`
gives recurrent lifts near every point of almost every fiber. The proof adapts
Mathlib's `Conservative.ae_frequently_mem_of_mem_nhds` to images of basis elements.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.

* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 5.3.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 16.
-/

public section

open Filter Set

namespace MeasureTheory.Conservative

section Neighborhoods

open TopologicalSpace
open scoped Topology

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] {ν : Measure Y} {T : Y → Y}

/-- Almost every point of a null-measurable set returns to that set in every
neighborhood of the point. This uses the countable basis argument from Mathlib’s
`MeasureTheory.Conservative.ae_frequently_mem_of_mem_nhds` on the intersections with `Q`. -/
theorem ae_frequently_mem_inter (hT : Conservative T ν) {Q : Set Y}
    (hQ : NullMeasurableSet Q ν) :
    ∀ᵐ y ∂ν, y ∈ Q → ∀ V ∈ 𝓝 y, ∃ᶠ n in atTop, T^[n] y ∈ Q ∩ V := by
  have h : ∀ᵐ y ∂ν, ∀ W ∈ countableBasis Y, y ∈ Q ∩ W →
      ∃ᶠ n in atTop, T^[n] y ∈ Q ∩ W := by
    rw [ae_ball_iff (countable_countableBasis Y)]
    exact fun W hW ↦ hT.ae_mem_imp_frequently_image_mem
      (hQ.inter (isOpen_of_mem_countableBasis hW).measurableSet.nullMeasurableSet)
  filter_upwards [h] with y hy hyQ V hV
  obtain ⟨W, hW, hyW, hWV⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hV
  exact (hy W hW ⟨hyQ, hyW⟩).mono fun _ hn ↦ ⟨hn.1, hWV hn.2⟩

end Neighborhoods

section OpenPos

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  {f : α → α} {μ : Measure α} [μ.IsOpenPosMeasure] {U : Set α}

/-- **Poincaré recurrence for open sets.** If `f` is conservative for a measure of full support,
then every nonempty open set `U` contains a point whose forward orbit returns to `U` infinitely
often. -/
theorem exists_mem_frequently_iterate_mem_of_isOpen (hf : Conservative f μ) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, ∃ᶠ n in atTop, f^[n] x ∈ U :=
  (hf.frequently_ae_mem_and_frequently_image_mem hU.nullMeasurableSet
    (hU.measure_ne_zero μ hne)).exists

end OpenPos

/-- A null-measurable function `h` into a second-countable order-topological linear order with open
sets measurable (`[OpensMeasurableSpace β]`) satisfying `h ≤ᵐ[μ] h ∘ T` under a conservative map
`T` satisfies `h ∘ T =ᵐ[μ] h`. -/
theorem comp_ae_eq_of_ae_le_comp {α β : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (hT : Conservative T μ) {h : α → β} (hm : NullMeasurable h μ) (hle : h ≤ᵐ[μ] h ∘ T) :
    h ∘ T =ᵐ[μ] h := by
  refine Filter.EventuallyEq.of_forall_eventually_gt_iff fun q ↦ ?_
  let s : Set α := h ⁻¹' Set.Ioi q
  have hs : NullMeasurableSet s μ := hm measurableSet_Ioi
  have hsub : ∀ᵐ x ∂μ, x ∈ s → T x ∈ s := hle.mono fun _ hle' hx ↦ lt_of_lt_of_le hx hle'
  have horb : ∀ᵐ x ∂μ, ∀ k : ℕ, T^[k] x ∈ s → T^[k + 1] x ∈ s :=
    ae_all_iff.mpr fun k ↦ ((hT.toQuasiMeasurePreserving.iterate k).ae hsub).mono fun x hx hxs ↦ by
      simpa only [Function.iterate_succ_apply'] using hx hxs
  have hw : NullMeasurableSet (T ⁻¹' s \ s) μ :=
    (hs.preimage hT.toQuasiMeasurePreserving).diff hs
  filter_upwards [hsub, horb, hT.ae_mem_imp_frequently_image_mem hw] with x hxs horbx hrec
  refine ⟨fun hTx ↦ by_contra fun hxns ↦ ?_, hxs⟩
  have hstay : ∀ n : ℕ, 0 < n → T^[n] x ∈ s := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction m with
    | zero => exact hTx
    | succ m ih => exact horbx (m + 1) (ih (Nat.succ_pos m))
  obtain ⟨n, hnw, hn0⟩ := ((hrec ⟨hTx, hxns⟩).and_eventually (eventually_gt_atTop 0)).exists
  exact hnw.2 (hstay n hn0)

open TopologicalSpace
open scoped Topology

/-- For almost every base point, each of its lifts in `M` is a limit of lifts
of returns at times tending to infinity. Only the subspace `M` needs a countable basis. -/
theorem ae_exists_lift_return {G X : Type*} [TopologicalSpace G] [MeasurableSpace X]
    {π : G → X} {M : Set G} [SecondCountableTopology M] {ν : Measure X}
    (hπ : ∀ V, IsOpen V → NullMeasurableSet (π '' (M ∩ V)) ν)
    {T : X → X} (hT : Conservative T ν) :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x →
      ∃ (n : ℕ → ℕ) (b : ℕ → G), Tendsto n atTop atTop ∧ Tendsto b atTop (𝓝 a) ∧
        ∀ i, b i ∈ M ∧ π (b i) = T^[n i] x := by
  let p : M → X := π ∘ Subtype.val
  have h : ∀ᵐ x ∂ν, ∀ W ∈ countableBasis M,
      x ∈ p '' W → ∃ᶠ n in atTop, T^[n] x ∈ p '' W := by
    rw [ae_ball_iff (countable_countableBasis M)]
    intro W hW
    apply hT.ae_mem_imp_frequently_image_mem
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp (isOpen_of_mem_countableBasis hW)
    unfold p
    rw [Set.image_comp, Subtype.image_preimage_coe]
    exact hπ V hV
  filter_upwards [h] with x hx a ha he
  let C (n : ℕ) := {b : M | p b = T^[n] x}
  have ho : (⟨a, ha⟩ : M) ∈ TauCeti.outerLimit atTop C := by
    rw [(isBasis_countableBasis M).nhds_hasBasis.mem_outerLimit_iff]
    rintro W ⟨hW, hw⟩
    refine (hx W hW ⟨⟨a, ha⟩, hw, he⟩).mono ?_
    rintro n ⟨b, hb, heq⟩
    exact ⟨b, heq, hb⟩
  obtain ⟨n, hn, b, hb, ht⟩ := TauCeti.mem_outerLimit_iff_exists_seq.mp ho
  exact ⟨n, Subtype.val ∘ b, hn.tendsto_atTop, (continuous_subtypeVal.tendsto _).comp ht,
    fun i ↦ ⟨(b i).property, hb i⟩⟩

end MeasureTheory.Conservative
