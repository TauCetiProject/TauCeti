/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.CountableSeparating
import TauCeti.Dynamics.ForwardOrbit
public import TauCeti.Topology.Sets.OuterInnerLimit
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Poincaré recurrence for open sets and invariance of sub-invariant functions

Let `f` be a conservative self-map of a topological space `α` with a measure `μ` for which open
sets are measurable, for instance a measurable map preserving a finite measure
(`MeasureTheory.MeasurePreserving.conservative`). Mathlib's Poincaré recurrence theorem
`MeasureTheory.Conservative.ae_mem_imp_frequently_image_mem` says that almost every point of a
measurable set `s` returns to `s` infinitely often.

For a conservative pre-ergodic map, almost every orbit visits a fixed null-measurable
set of positive measure infinitely often. The total measure can be infinite.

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

The inverse of a conservative automorphism is conservative when it is nonsingular
(`MeasureTheory.Conservative.symm`), and the Birkhoff sums of a function that is positive almost
everywhere diverge almost everywhere under a conservative map
(`MeasureTheory.Conservative.ae_tendsto_birkhoffSum_atTop`). Under a conservative self-map on a
point-separating measurable space, every nonperiodic point has measure zero
(`MeasureTheory.Conservative.measure_singleton_eq_zero_of_notMem_periodicPts`).

For a projection from a second-countable subspace, `Conservative.ae_exists_lift_return`
gives recurrent lifts near every point of almost every fiber. The proof adapts
Mathlib's `Conservative.ae_frequently_mem_of_mem_nhds` to images of basis elements.

For almost every starting point, `Conservative.ae_innerLimit_subset_closure` puts the
inner limit of a measurable family of sets along the orbit in the closure of its initial
value. Suppose the linear endomorphism `F` maps `D x` into `D (T x)` for almost every `x`,
where `T` is conservative and `D` is a measurable family of submodules. If almost every
`D x` is closed, `Conservative.ae_innerLimit_map_pow_subset` gives an inclusion for almost
every `x`. The inner limit of the images of `D x` under `F ^ n` lies in `D x`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3 and §10.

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
neighborhood of the point. -/
theorem ae_frequently_mem_inter (hT : Conservative T ν) {Q : Set Y}
    (hQ : NullMeasurableSet Q ν) :
    ∀ᵐ y ∂ν, y ∈ Q → ∀ V ∈ 𝓝 y, ∃ᶠ n in atTop, T^[n] y ∈ Q ∩ V := by
  -- Apply the argument of Mathlib’s `Conservative.ae_frequently_mem_of_mem_nhds` to `Q ∩ W`.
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

/-- The inverse of a conservative automorphism is conservative, provided that it maps no set of
positive measure into a null set. -/
theorem symm {α : Type*} [MeasurableSpace α] {μ : Measure α} {e : α ≃ᵐ α} (he : Conservative e μ)
    (hq : QuasiMeasurePreserving e.symm μ μ) : Conservative e.symm μ := by
  refine ⟨hq, fun s hs h0 ↦ ?_⟩
  obtain ⟨x, hx, m, hm, hmx⟩ := he.exists_mem_iterate_mem' hs h0
  refine ⟨e^[m] x, hmx, m, hm, ?_⟩
  rwa [Function.LeftInverse.iterate e.symm_apply_apply m x]

/-- Under a conservative self-map on a point-separating measurable space, every nonperiodic point
has measure zero. -/
theorem measure_singleton_eq_zero_of_notMem_periodicPts {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.SeparatesPoints α] {μ : Measure α} {f : α → α} (hf : Conservative f μ)
    {x : α} (hx : x ∉ Function.periodicPts f) : μ {x} = 0 := by
  choose s hsm hxs hfx using fun n : ℕ ↦
    MeasurableSpace.exists_measurableSet_of_ne (x := x) (y := f^[n + 1] x) fun h ↦
      hx ⟨n + 1, Nat.succ_pos n, h.symm⟩
  have htm : MeasurableSet (⋂ n, s n) := MeasurableSet.iInter hsm
  refine measure_mono_null (fun y hy ↦ ?_)
    (hf.measure_mem_forall_ge_image_notMem_eq_zero htm.nullMeasurableSet 1)
  rw [mem_singleton_iff.mp hy]
  refine ⟨mem_iInter.mpr hxs, fun m hm hmem ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact hfx n (mem_iInter.mp hmem n)

/-- The Birkhoff sums of an almost everywhere positive function under a conservative map diverge
almost everywhere. -/
theorem ae_tendsto_birkhoffSum_atTop {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : Conservative f μ) {g : α → ℝ} (hg : AEMeasurable g μ) (hpos : ∀ᵐ x ∂μ, 0 < g x) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffSum f g n x) atTop atTop := by
  have hrec (k : ℕ) := hf.ae_mem_imp_frequently_image_mem
    (s := {x | 1 / ((k : ℝ) + 1) ≤ g x}) (nullMeasurableSet_le aemeasurable_const hg)
  filter_upwards [ae_all_iff.2 hrec, hpos,
    ae_all_iff.2 fun n ↦ (hf.toQuasiMeasurePreserving.iterate n).ae hpos] with x hx hx0 hxn
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx0
  -- the terms do not tend to zero, so the partial sums diverge
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n ↦ (hxn n).le).1 fun hs ↦ ?_
  exact hx k hk.le ((hs.tendsto_atTop_zero.eventually_lt_const Nat.one_div_pos_of_nat).mono
    fun n ↦ not_le.2)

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

section

open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

/-- For a conservative, pre-ergodic map, almost every orbit visits each fixed
null-measurable set of positive measure infinitely often. The measure can be infinite. -/
theorem MeasureTheory.Conservative.ae_frequently_image_mem
    (hc : Conservative T μ) (he : PreErgodic T μ)
    (hA : NullMeasurableSet A μ) (hp : μ A ≠ 0) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ A := by
  let R := {x | ∃ᶠ n in atTop, T^[n] x ∈ A}
  have hm : NullMeasurableSet R μ := by
    have hR : R = ⋂ k : ℕ, ⋃ n ≥ k, T^[n] ⁻¹' A := by
      ext x
      simp [R, frequently_atTop]
    rw [hR]
    exact NullMeasurableSet.iInter fun _ ↦ NullMeasurableSet.iUnion fun n ↦
      NullMeasurableSet.iUnion fun _ ↦ hA.preimage (hc.toQuasiMeasurePreserving.iterate n)
  have hi : T ⁻¹' R = R := by
    ext x
    simpa only [mem_preimage, R, mem_ofPred_eq, Function.iterate_one] using
      Function.frequently_iterate_mem_iff (f := T) (x := x) (s := A) 1
  have hfreq : ∃ᵐ x ∂μ, x ∈ R :=
    (hc.frequently_ae_mem_and_frequently_image_mem hA hp).mono fun _ hx ↦ hx.2
  exact (he.ae_mem_or_ae_notMem hm (by rw [hi])).resolve_right hfreq

/-- For a finite ergodic measure, almost every orbit visits a given null-measurable set of
positive measure infinitely often. -/
theorem Ergodic.ae_frequently_image_mem [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : NullMeasurableSet A μ) (hp : μ A ≠ 0) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ A :=
  hT.toMeasurePreserving.conservative.ae_frequently_image_mem hT.toPreErgodic hA hp

end

open TopologicalSpace

namespace MeasureTheory.Conservative

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
  [TopologicalSpace E] [SecondCountableTopology E]

/-- Let `T` be conservative. Let `D` be a family of subsets of a second-countable space.
For each open set `U`, suppose the set of `x` for which `D x` meets `U` is null-measurable.
Then for almost every `x`, the inner limit of `D (T^[n] x)` is a subset of the closure of `D x`. -/
theorem ae_innerLimit_subset_closure (ht : Conservative T μ) {D : X → Set E}
    (hm : ∀ U : Set E, IsOpen U → NullMeasurableSet {x | (U ∩ D x).Nonempty} μ) :
    ∀ᵐ x ∂μ, TauCeti.innerLimit atTop (fun n : ℕ ↦ D (T^[n] x)) ⊆ closure (D x) := by
  obtain ⟨B, hb, _, hB⟩ := exists_countable_basis E
  have hr : ∀ᵐ x ∂μ, ∀ U ∈ B, ¬(U ∩ D x).Nonempty →
      ∃ᶠ n in atTop, ¬(U ∩ D (T^[n] x)).Nonempty :=
    (ae_ball_iff hb).mpr fun U hu ↦ ht.ae_mem_imp_frequently_image_mem
      (hm _ (hB.isOpen hu)).compl
  filter_upwards [hr] with x hrx v hv
  by_contra hn
  obtain ⟨U, hu, hvU, hU⟩ := hB.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hn)
  have hmiss : ¬(U ∩ D x).Nonempty := fun ⟨_, ht, hw⟩ ↦ hU ht (subset_closure hw)
  have hit := TauCeti.mem_innerLimit_iff.mp hv U ((hB.isOpen hu).mem_nhds hvU)
  obtain ⟨n, h₁, w, hw, hU'⟩ := ((hrx U hu hmiss).and_eventually hit).exists
  exact h₁ ⟨w, hU', hw⟩

/-- Let `T` be conservative. Suppose that the linear endomorphism `F` maps `D x` into
`D (T x)` for almost every `x`. Assume that the family `D` has measurable hitting sets
up to null sets and that almost every `D x` is closed. Then for almost every `x`,
the inner limit of the images of `D x` under `F ^ n` lies in `D x`. -/
theorem ae_innerLimit_map_pow_subset {𝕜 : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (ht : Conservative T μ) {D : X → Submodule 𝕜 E} {F : Module.End 𝕜 E}
    (hm : ∀ U : Set E, IsOpen U → NullMeasurableSet {x | (U ∩ (D x : Set E)).Nonempty} μ)
    (hc : ∀ᵐ x ∂μ, IsClosed (D x : Set E))
    (he : ∀ᵐ x ∂μ, (D x).map F ≤ D (T x)) :
    ∀ᵐ x ∂μ, TauCeti.innerLimit atTop (fun n : ℕ ↦ ((D x).map (F ^ n) : Set E)) ⊆ D x := by
  have hi : ∀ᵐ x ∂μ, ∀ n : ℕ, (D x).map (F ^ n) ≤ D (T^[n] x) := by
    rw [ae_all_iff]
    intro n
    induction n with
    | zero =>
      refine Eventually.of_forall fun x ↦ ?_
      rw [pow_zero, Module.End.one_eq_id, Submodule.map_id, Function.iterate_zero_apply]
    | succ n ih =>
      filter_upwards [ih, (ht.toQuasiMeasurePreserving.iterate n).ae he] with x hx h
      rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      exact (Submodule.map_mono hx).trans h
  filter_upwards [hi, hc, ht.ae_innerLimit_subset_closure (D := fun x ↦ (D x : Set E)) hm]
    with x hx hclosed h
  rw [hclosed.closure_eq] at h
  exact (TauCeti.innerLimit_mono fun i ↦ SetLike.coe_subset_coe.mpr (hx i)).trans h

end MeasureTheory.Conservative
