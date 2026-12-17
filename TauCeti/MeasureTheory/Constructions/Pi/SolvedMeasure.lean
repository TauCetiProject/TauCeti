/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Logic.Equiv.Set

/-!
# Measures solved in a block of coordinates

Let `A` carry a measure `dx = volume`. For a set `R ⊆ A`, the *box* of `R` in `A^κ` is the set
`univ.pi fun _ ↦ R` of vectors with all coordinates in `R`. For an injective `blk : B → κ`, a
measure `ρ` on `A^κ` is *solved in the block `blk`* with bound `M` on the box of `R`
(`TauCeti.IsSolvedIn`) if, after joining the coordinates `w` outside the block with those of the
block, it is `dw ⊗ ζ`, where `ζ` is an s-finite kernel from `w` to measures on `A^B` with
`ζ_w(box of R) ≤ M` for all `w`. Solved measures are the inputs of the kernel bounds
`TauCeti.HermitianPlace.FourierSqNormLe` between measures on quadrics at a place; only the
measure `dx` of `A` enters their definition, so it is stated for any measure space `A`.

## Main definitions and results

* `TauCeti.IsSolvedIn`: the measure `ρ` is solved in the block `blk` with bound `M` on the box
  of `R`.
* `TauCeti.isSolvedIn_iff`: the defining property, for building and using solved measures.
* `TauCeti.IsSolvedIn.mono`: the bound may be enlarged.
* `TauCeti.IsSolvedIn.injective`: the block of a solved measure is injective.
* `TauCeti.IsSolvedIn.sFinite`: a solved measure is s-finite.
* `TauCeti.isSolvedIn_volume`: the product measure `volume` of `A^κ` is solved in every injective
  block, with any bound `M ≥ vol(R)^|B|`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), folder
  `grh`, file `src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` (`New.Floors.Place.IsSolvedIn`,
  `New.Floors.Place.isSolvedIn_volume`). Generalized from a place to any measure
  space `A`; the box is Mathlib's `Set.pi`.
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

/-- Unfolding `IsSolvedIn`: the measure `ρ` is solved in the block `blk` with bound `M` on the box
of `R` iff for some finite `η`, bijection `e : η ⊕ B ≃ κ` with `e ∘ Sum.inr = blk` and s-finite
kernel `ζ` with `ζ_w(univ.pi fun _ ↦ R) ≤ M` for all `w`, joining the coordinates along `e`
carries `dw ⊗ ζ` to `ρ`. -/
theorem isSolvedIn_iff :
    IsSolvedIn blk ρ R M ↔
      ∃ (η : Type u) (_ : Fintype η) (e : η ⊕ B ≃ κ) (ζ : Kernel (η → A) (B → A)),
        e ∘ Sum.inr = blk ∧ IsSFiniteKernel ζ ∧
        MeasurePreserving (fun p : (η → A) × (B → A) ↦ Sum.elim p.1 p.2 ∘ e.symm)
          ((volume : Measure (η → A)) ⊗ₘ ζ) ρ ∧
        ∀ w, ζ w (univ.pi fun _ ↦ R) ≤ M :=
  Iff.rfl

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

/-- The product measure `volume` of `A^κ` is solved in every injective block `blk : B → κ`, with
any bound `M ≥ vol(R)^|B|` on the box of `R`: it is `dw ⊗ dy` for the constant kernel `dy`. When
`A` is a locally compact group whose `volume` is a Haar measure, this is Haar measure of `A^κ`. -/
theorem isSolvedIn_volume [Fintype κ] [Fintype B] [SigmaFinite (volume : Measure A)]
    (hblk : Function.Injective blk) (hM : volume R ^ Fintype.card B ≤ M) :
    IsSolvedIn blk (volume : Measure (κ → A)) R M := by
  let e := (Equiv.sumComm _ _).trans (Equiv.ofInjectiveSumCompl blk hblk)
  refine ⟨↥(range blk)ᶜ, .ofFinite _, e, .const _ volume, funext fun b ↦ by simp [e],
    inferInstance, ?_, fun _ ↦ ?_⟩
  · rw [Measure.compProd_const]
    convert (volume_measurePreserving_piCongrLeft (fun _ ↦ A) e).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm fun _ ↦ A) using 1
    funext p i
    -- at `i = e j`, both sides read coordinate `j` of `p`
    obtain ⟨j | j, rfl⟩ := e.surjective i <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        Equiv.sumPiEquivProdPi_symm_apply, Sum.elim_inl, Sum.elim_inr]
  · rwa [Kernel.const_apply, volume_pi_pi, Finset.prod_const, Finset.card_univ]

end TauCeti
