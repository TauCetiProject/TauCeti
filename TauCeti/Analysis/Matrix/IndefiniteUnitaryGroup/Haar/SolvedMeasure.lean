/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Measures solved in a block of coordinates

Let `A` carry a measure `dx = volume`. For a set `R ⊆ A`, the *box* of `R` in `A^κ` is the set
`univ.pi fun _ ↦ R` of vectors with all coordinates in `R`. For an injective `blk : B → κ`, a
measure `ρ` on `A^κ` is *solved in the block `blk`* with bound `M` on the box of `R`
(`TauCeti.IsSolvedIn`) if, after joining the coordinates `w` outside the block with those of the
block, it is `dw ⊗ ζ`, where `ζ` is an s-finite kernel from `w` to measures on `A^B` with
`ζ_w(box of R) ≤ M` for all `w`. Solved measures are the inputs of the kernel bounds between
measures on quadrics; only the measure `dx` of `A` enters their definition.

## Main definitions and results

* `TauCeti.IsSolvedIn`: the measure `ρ` is solved in the block `blk` with bound `M` on the box
  of `R`.
* `TauCeti.IsSolvedIn.mono`: the bound may be enlarged.
* `TauCeti.IsSolvedIn.injective`: the block of a solved measure is injective.
* `TauCeti.IsSolvedIn.sFinite`: a solved measure is s-finite.
* `TauCeti.isSolvedIn_volume`: Haar measure of `A^κ` is solved in every injective block, with any
  bound `M ≥ vol(R)^|B|`.

## Provenance

Adapted from `New.Floors.Place.IsSolvedIn` and `New.Floors.Place.isSolvedIn_volume` (file
`src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean`) of the folder `grh` of grh-lean
(`lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026
Anthropic, PBC). The definition is stated for any measure space `A`, not only for a place, and
the box is Mathlib's `Set.pi`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

namespace TauCeti

variable {A : Type*} [MeasureSpace A] {B : Type*} {κ : Type u}

/-- The measure `ρ` on `A^κ` is *solved in the block* `blk : B → κ` with bound `M` on the box of
`R`: there are a finite type `η` of coordinates outside the block, a bijection `e : η ⊕ B ≃ κ`
restricting to `blk` on `B`, and an s-finite kernel `ζ` from `A^η` to `A^B` with
`ζ_w(univ.pi fun _ ↦ R) ≤ M` for all `w`, such that joining the coordinates along `e` carries
`dw ⊗ ζ` to `ρ`. -/
def IsSolvedIn (blk : B → κ) (ρ : Measure (κ → A)) (R : Set A) (M : ℝ≥0∞) : Prop :=
  ∃ (η : Type u) (_ : Fintype η) (e : η ⊕ B ≃ κ) (ζ : Kernel (η → A) (B → A)),
    e ∘ Sum.inr = blk ∧ IsSFiniteKernel ζ ∧
    MeasurePreserving (fun p : (η → A) × (B → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
      ((volume : Measure (η → A)) ⊗ₘ ζ) ρ ∧
    ∀ w, ζ w (univ.pi fun _ ↦ R) ≤ M

variable {blk : B → κ} {ρ : Measure (κ → A)} {R : Set A} {M : ℝ≥0∞}

/-- The bound of a solved measure may be enlarged. -/
theorem IsSolvedIn.mono {M' : ℝ≥0∞} (h : IsSolvedIn blk ρ R M) (hM : M ≤ M') :
    IsSolvedIn blk ρ R M' := by
  obtain ⟨η, hη, e, ζ, he, hζ, hρ, hbox⟩ := h
  exact ⟨η, hη, e, ζ, he, hζ, hρ, fun w ↦ (hbox w).trans hM⟩

/-- The block of a solved measure is injective. -/
theorem IsSolvedIn.injective (h : IsSolvedIn blk ρ R M) : Function.Injective blk := by
  obtain ⟨η, -, e, -, he, -⟩ := h
  rw [← he]
  exact e.injective.comp Sum.inr_injective

/-- A solved measure is s-finite. -/
theorem IsSolvedIn.sFinite (h : IsSolvedIn blk ρ R M) : SFinite ρ := by
  obtain ⟨η, _, e, ζ, -, _, hρ, -⟩ := h
  rw [← hρ.map_eq]
  infer_instance

/-- An injective map to a finite type `κ` is the restriction of a bijection onto `κ` from the
disjoint union of its source with the complement of its range. -/
private theorem exists_equiv_comp_inr_eq [Finite κ] (hblk : Function.Injective blk) :
    ∃ (η : Type u) (_ : Fintype η) (e : η ⊕ B ≃ κ), e ∘ Sum.inr = blk := by
  classical
  exact ⟨{k // k ∉ range blk}, .ofFinite _, (Equiv.sumComm _ B).trans
    (((Equiv.ofInjective blk hblk).sumCongr (.refl _)).trans (.sumCompl (· ∈ range blk))),
    funext fun _ ↦ rfl⟩

/-- Haar measure of `A^κ` is solved in every injective block `blk : B → κ`, with any bound
`M ≥ vol(R)^|B|` on the box of `R`: it is `dw ⊗ dy` for the constant kernel `dy`. -/
theorem isSolvedIn_volume [Fintype κ] [Fintype B] [SigmaFinite (volume : Measure A)]
    (hblk : Function.Injective blk) (hM : volume R ^ Fintype.card B ≤ M) :
    IsSolvedIn blk (volume : Measure (κ → A)) R M := by
  obtain ⟨η, _, e, he⟩ := exists_equiv_comp_inr_eq hblk
  refine ⟨η, inferInstance, e, .const _ volume, he, inferInstance, ?_, fun _ ↦ ?_⟩
  · rw [Measure.compProd_const]
    exact (volume_measurePreserving_piCongrLeft (fun _ ↦ A) e.symm).symm.comp
      (volume_measurePreserving_sumPiEquivProdPi_symm fun _ ↦ A)
  · rwa [Kernel.const_apply, volume_pi_pi, Finset.prod_const, Finset.card_univ]

end TauCeti
