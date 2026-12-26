/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.Piecewise
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Gluing strongly measurable functions along countably many sets

Let `S i` be countably many measurable sets and `f i` strongly measurable functions with values in
a topological space. There is a strongly measurable function whose value at each point of
`⋃ i, S i` is the value of some `f i` with the point in `S i`, and which is a prescribed strongly
measurable function off the union. If moreover `f i = f j` almost everywhere on `S i ∩ S j`, this
function agrees almost everywhere with `f i` on `S i`, for every `i`.

The codomain is an arbitrary topological space, so this is not a consequence of the corresponding
statement for measurable functions, `TauCeti.exists_measurable_eq_of_mem_iUnion`. That statement is
used only to choose the index `i` measurably; the pieces are then assembled along the countable
partition of the space by the value of this index. Because the glued function only takes values of
the pieces at the same point, every pointwise property of the pieces passes to it, for instance a
uniform bound on the norm.

## Main results

* `TauCeti.exists_stronglyMeasurable_eq_of_mem_iUnion`: the strongly measurable selection, with no
  compatibility required on overlaps.
* `TauCeti.exists_stronglyMeasurable_forall_ae_eq_restrict`: gluing of strongly measurable
  functions which agree almost everywhere on overlaps.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {α β ι : Type*} [MeasurableSpace α] [TopologicalSpace β] [Countable ι]
  {S : ι → Set α} {f : ι → α → β} {f₀ : α → β}

/-- Given countably many strongly measurable functions `f i` and measurable sets `S i`, there is a
strongly measurable function whose value at each point of `⋃ i, S i` is the value of some `f i`
with the point in `S i`, and which equals a given strongly measurable `f₀` off `⋃ i, S i`. No
agreement on overlaps is required. -/
theorem exists_stronglyMeasurable_eq_of_mem_iUnion (hS : ∀ i, MeasurableSet (S i))
    (hf : ∀ i, StronglyMeasurable (f i)) (hf₀ : StronglyMeasurable f₀) :
    ∃ g : α → β, StronglyMeasurable g ∧ (∀ x ∈ ⋃ i, S i, ∃ i, x ∈ S i ∧ g x = f i x) ∧
      ∀ x ∉ ⋃ i, S i, g x = f₀ x := by
  -- Select measurably an index among the `S i` and the complement of the union, which carries `f₀`.
  let T (o : Option ι) : Set α := o.elim (⋃ i, S i)ᶜ S
  have hT : ⋃ o, T o = univ := by
    simp only [T, iUnion_option, Option.elim_none, Option.elim_some, compl_union_self]
  let _ : MeasurableSpace (Option ι) := ⊤
  obtain ⟨σ, hσm, hσ⟩ := exists_measurable_eq_of_mem_iUnion (S := T) (f := fun o _ ↦ o)
    (Option.forall.2 ⟨(MeasurableSet.iUnion hS).compl, hS⟩) fun _ ↦ measurable_const
  have hσT (x : α) : x ∈ T (σ x) := by
    obtain ⟨o, hxo, ho⟩ := hσ x (hT ▸ mem_univ x)
    exact ho ▸ hxo
  -- The nonempty fibres of the selected index partition the space.
  let P : IndexedPartition fun o : range σ ↦ σ ⁻¹' {(o : Option ι)} :=
    { eq_of_mem := fun hi hj ↦ Subtype.ext (hi.symm.trans hj)
      some := fun o ↦ o.property.choose
      some_mem := fun o ↦ o.property.choose_spec
      index := fun x ↦ ⟨σ x, mem_range_self x⟩
      mem_index := fun _ ↦ rfl }
  let g : α → β := P.piecewise fun o ↦ (o : Option ι).elim f₀ f
  have hgm : StronglyMeasurable g := P.stronglyMeasurable_piecewise (fun _ ↦ hσm trivial)
    fun o ↦ Option.forall (p := fun o ↦ StronglyMeasurable (o.elim f₀ f)).2 ⟨hf₀, hf⟩ o
  have hg (x : α) : ∃ o, x ∈ T o ∧ g x = o.elim f₀ f x := ⟨σ x, hσT x, rfl⟩
  simp only [T, Option.exists, Option.elim_none, Option.elim_some] at hg
  exact ⟨g, hgm, fun x hx ↦ (hg x).resolve_left fun h ↦ h.1 hx, fun x hx ↦
    ((hg x).resolve_right fun ⟨i, hi, _⟩ ↦ hx (mem_iUnion_of_mem i hi)).2⟩

/-- **Gluing strongly measurable functions.** If the strongly measurable functions `f i` agree
almost everywhere on the overlaps `S i ∩ S j` of countably many measurable sets, there is a strongly
measurable function which agrees almost everywhere with `f i` on `S i` for every `i`. At each point
of `⋃ i, S i` its value is that of some `f i` with the point in `S i`, and off `⋃ i, S i` it equals
a given strongly measurable `f₀`. -/
theorem exists_stronglyMeasurable_forall_ae_eq_restrict {μ : Measure α}
    (hS : ∀ i, MeasurableSet (S i)) (hf : ∀ i, StronglyMeasurable (f i))
    (hf₀ : StronglyMeasurable f₀) (h : ∀ i j, f i =ᵐ[μ.restrict (S i ∩ S j)] f j) :
    ∃ g : α → β, StronglyMeasurable g ∧ (∀ i, g =ᵐ[μ.restrict (S i)] f i) ∧
      (∀ x ∈ ⋃ i, S i, ∃ i, x ∈ S i ∧ g x = f i x) ∧ ∀ x ∉ ⋃ i, S i, g x = f₀ x := by
  obtain ⟨g, hgm, hg, hg₀⟩ := exists_stronglyMeasurable_eq_of_mem_iUnion hS hf hf₀
  refine ⟨g, hgm, fun i ↦ ?_, hg, hg₀⟩
  have hall : ∀ᵐ x ∂μ, ∀ j, x ∈ S j ∩ S i → f j x = f i x :=
    ae_all_iff.2 fun j ↦ (ae_restrict_iff' ((hS j).inter (hS i))).1 (h j i)
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem (hS i)] with x hx hxi
  obtain ⟨j, hxj, hj⟩ := hg x (mem_iUnion_of_mem i hxi)
  exact hj.trans (hx j ⟨hxj, hxi⟩)

end TauCeti
