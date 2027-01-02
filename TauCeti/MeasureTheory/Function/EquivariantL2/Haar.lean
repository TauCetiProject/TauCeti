/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Function.EquivariantL2.Basic
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup

/-!
# Functions in `L²(H \ G, ω)` and Haar measure

Let `H` be a closed subgroup of a second countable locally compact Hausdorff group `G`, let `ω` be a
unitary character of `H`, and let `ρ` be a nonzero right invariant measure on `H \ G`, finite on
compact sets. The elements of `L²(H \ G, ω; ρ)` are represented by functions on `G`. This file
compares these functions for a Haar measure on `G`.

## Main results

* `TauCeti.IsEquivariantL2.ae_eq_of_toEquivariantL2_eq`: two functions with the same class agree
  almost everywhere on `G`.
* `TauCeti.IsEquivariantL2.locallyIntegrable`: the functions are locally integrable on `G`.
-/

public section

open MeasureTheory Measure MulAction

namespace TauCeti.IsEquivariantL2

variable {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {H : Subgroup G} [IsClosed (H : Set G)] {ω : H →* unitary 𝕜}
  {ρ : Measure (orbitRel.Quotient H G)} [IsFiniteMeasureOnCompacts ρ] [NeZero ρ]
  [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : G → E}

/-- Two functions with the same class in `L²(H \ G, ω; ρ)` agree almost everywhere on `G`, for a
Haar measure. -/
theorem ae_eq_of_toEquivariantL2_eq (hf : IsEquivariantL2 ω ρ f) (hg : IsEquivariantL2 ω ρ g)
    (h : hf.toEquivariantL2 = hg.toEquivariantL2) : f =ᵐ[μ] g := by
  filter_upwards [(H.quasiMeasurePreserving_quotient_mk_of_isHaarMeasure μ ρ).ae
    ((hf.toEquivariantL2_eq_iff hg).1 h)] with x hx
  rw [← sub_eq_zero, ← norm_eq_zero] at hx ⊢
  exact ((hf.sub hg).norm_apply_out_mk x).symm.trans hx

/-- A function in `L²(H \ G, ω; ρ)` is locally integrable on `G`, for a Haar measure. -/
theorem locallyIntegrable (hf : IsEquivariantL2 ω ρ f) : LocallyIntegrable f μ := by
  have : LocallyCompactSpace (orbitRel.Quotient H G) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have h := H.locallyIntegrable_comp_mk μ (hf.memLp_norm.locallyIntegrable one_le_two)
  simp only [hf.norm_apply_out_mk] at h
  exact h.mono hf.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp)

end TauCeti.IsEquivariantL2
