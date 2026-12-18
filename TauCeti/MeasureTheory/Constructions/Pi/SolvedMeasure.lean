/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Logic.Equiv.Set
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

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
* `TauCeti.IsSolvedIn.exists_inner_chart`: given inner coordinates `inner : ι → κ` off the block,
  the coordinates outside the block split into the inner ones and the rest, and `ρ` is the product
  measure `volume` in both times the kernel in the block.
* `TauCeti.IsSolvedIn.setLIntegral_le`: for a nonnegative measurable function `G` on `A^ι`, with
  values in `ℝ≥0∞`, the integral of `x ↦ G(x ∘ inner)` over the box of `R` is at most
  `vol(R) ^ (|κ| - |ι| - |B|) · M` times the integral of `G` over the box of `R` in `A^ι`.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), folder
  `grh`, file `src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` (`New.Floors.Place.IsSolvedIn`,
  `New.Floors.Place.isSolvedIn_volume`). Generalized from a place to any measure
  space `A`; the box is Mathlib's `Set.pi`.
* `TauCeti.IsSolvedIn.exists_inner_chart` and `TauCeti.IsSolvedIn.setLIntegral_le` are adapted
  from the same commit, file `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean`
  (`New.Floors.Place.IsSolvedIn.exists_blockChart`, `New.Floors.Place.IsSolvedIn.setLIntegral_le`),
  for any measure space `A` with σ-finite `dx`; the chart is written out instead of a named
  `blockChart`, and the change of base of the kernel is
  `MeasureTheory.Measure.map_prodMap_compProd_comap`.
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
  let : Fintype ↥(range blk)ᶜ := .ofFinite _
  let e := (Equiv.sumComm _ _).trans (Equiv.ofInjectiveSumCompl blk hblk)
  refine ⟨↥(range blk)ᶜ, inferInstance, e, .const _ volume, funext fun b ↦ by simp [e],
    inferInstance, ?_, fun _ ↦ ?_⟩
  · rw [Measure.compProd_const]
    exact volume_measurePreserving_sumElim_comp_symm e
  · rwa [Kernel.const_apply, volume_pi_pi, Finset.prod_const, Finset.card_univ]

/-- Splitting off inner coordinates. Let `ρ` be solved in the block `blk` with bound `M` on the box
of `R`, and let `inner : ι → κ` be such that `inner` and `blk` together are injective. Then there
are a finite type `η` of outer coordinates, a bijection `e : (η ⊕ ι) ⊕ B ≃ κ` restricting to
`inner` on `ι` and to `blk` on `B`, and an s-finite kernel `ζ` from `A^η × A^ι` to `A^B` with
`ζ_q(univ.pi fun _ ↦ R) ≤ M` for all `q`, such that joining the coordinates along `e` carries
`(dy × dw) ⊗ ζ` to `ρ`. -/
theorem IsSolvedIn.exists_inner_chart [SigmaFinite (volume : Measure A)] {ι : Type*} [Fintype ι]
    {inner : ι → κ} (h : IsSolvedIn blk ρ R M)
    (h_inj : Function.Injective (Sum.elim inner blk)) :
    ∃ (η : Type u) (_ : Fintype η) (e : (η ⊕ ι) ⊕ B ≃ κ)
      (ζ : Kernel ((η → A) × (ι → A)) (B → A)),
      e ∘ Sum.inl ∘ Sum.inr = inner ∧ e ∘ Sum.inr = blk ∧ IsSFiniteKernel ζ ∧
      MeasurePreserving
        (fun p : ((η → A) × (ι → A)) × (B → A) ↦ Sum.elim (Sum.elim p.1.1 p.1.2) p.2 ∘ e.symm)
        (((volume : Measure (η → A)).prod (volume : Measure (ι → A))) ⊗ₘ ζ) ρ ∧
      ∀ q, ζ q (univ.pi fun _ ↦ R) ≤ M := by
  classical
  obtain ⟨η₀, _, e₀, ζ, rfl, _, h_chart, h_mass⟩ := h
  -- Each inner coordinate is a coordinate `j i` outside the block.
  have h_free (i : ι) : ∃ k, e₀ (Sum.inl k) = inner i := by
    obtain ⟨k | k, hk⟩ := e₀.surjective (inner i)
    · exact ⟨k, hk⟩
    · exact absurd (h_inj (a₁ := .inr k) (a₂ := .inl i) hk) Sum.inr_ne_inl
  choose j hj using h_free
  have hj_inj : Function.Injective j := fun i i' h_eq ↦
    Sum.inl_injective (h_inj (a₁ := .inl i) (a₂ := .inl i') (by simp [← hj, h_eq]))
  let f := (Equiv.sumComm _ _).trans (Equiv.ofInjectiveSumCompl j hj_inj)
  let join (q : (↥(range j)ᶜ → A) × (ι → A)) : η₀ → A := Sum.elim q.1 q.2 ∘ f.symm
  have h_join : MeasurePreserving join (volume.prod volume) volume :=
    volume_measurePreserving_sumElim_comp_symm f
  refine ⟨↥(range j)ᶜ, inferInstance, (f.sumCongr (.refl B)).trans e₀,
    ζ.comap join h_join.measurable, funext fun i ↦ by simp [f, hj], funext fun b ↦ by simp,
    inferInstance, ?_, fun q ↦ h_mass (join q)⟩
  have h_base : MeasurePreserving (Prod.map join id)
      ((volume.prod volume) ⊗ₘ ζ.comap join h_join.measurable) (volume ⊗ₘ ζ) :=
    ⟨h_join.measurable.prodMap measurable_id,
      by rw [Measure.map_prodMap_compProd_comap, h_join.map_eq]⟩
  have h_eq : (fun p : ((↥(range j)ᶜ → A) × (ι → A)) × (B → A) ↦
      Sum.elim (Sum.elim p.1.1 p.1.2) p.2 ∘ ((f.sumCongr (.refl B)).trans e₀).symm) =
      (fun p ↦ Sum.elim p.1 p.2 ∘ e₀.symm) ∘ Prod.map join id := by
    ext p k
    obtain ⟨k | k, rfl⟩ := e₀.surjective k <;> simp [join]
  rw [h_eq]
  exact h_chart.comp h_base

/-- Let `ρ` be solved in the block `blk` with bound `M` on the box of a measurable `R`, and let
`inner : ι → κ` be such that `inner` and `blk` together are injective. For a nonnegative
measurable function `G : (ι → A) → ℝ≥0∞` of the inner coordinates, the integral of
`x ↦ G(x ∘ inner)` over the box of `R` is at most `vol(R) ^ (|κ| - |ι| - |B|) · M` times the
integral of `G` over the box of `R` in `A^ι`. -/
theorem IsSolvedIn.setLIntegral_le [Fintype κ] [Fintype B] [SigmaFinite (volume : Measure A)]
    {ι : Type*} [Fintype ι] {inner : ι → κ} (h : IsSolvedIn blk ρ R M) (hR : MeasurableSet R)
    (h_inj : Function.Injective (Sum.elim inner blk)) {G : (ι → A) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in univ.pi fun _ ↦ R, G (x ∘ inner) ∂ρ ≤
      volume R ^ (Fintype.card κ - Fintype.card ι - Fintype.card B) * M *
        ∫⁻ w in univ.pi fun _ ↦ R, G w := by
  obtain ⟨η, _, e, ζ, rfl, rfl, _, h_chart, h_mass⟩ := h.exists_inner_chart h_inj
  have h_card : Fintype.card η = Fintype.card κ - Fintype.card ι - Fintype.card B := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
    omega
  have h_pre : (fun p : ((η → A) × (ι → A)) × (B → A) ↦ Sum.elim (Sum.elim p.1.1 p.1.2) p.2 ∘
      e.symm) ⁻¹' univ.pi (fun _ ↦ R) =
      ((univ.pi fun _ ↦ R) ×ˢ (univ.pi fun _ ↦ R)) ×ˢ univ.pi fun _ ↦ R := by
    ext p
    simp [e.surjective.forall, Sum.forall]
  have h_inner (p : ((η → A) × (ι → A)) × (B → A)) :
      (Sum.elim (Sum.elim p.1.1 p.1.2) p.2 ∘ e.symm) ∘ e ∘ Sum.inl ∘ Sum.inr = p.1.2 := by
    ext i
    simp
  rw [← h_chart.setLIntegral_comp_preimage (.univ_pi fun _ ↦ hR)
    (f := fun x ↦ G (x ∘ e ∘ Sum.inl ∘ Sum.inr)) (hG.comp (by fun_prop)), h_pre]
  simp only [h_inner]
  calc ∫⁻ p in ((univ.pi fun _ ↦ R) ×ˢ (univ.pi fun _ ↦ R)) ×ˢ univ.pi fun _ ↦ R, G p.1.2
          ∂((volume : Measure (η → A)).prod (volume : Measure (ι → A))) ⊗ₘ ζ
      ≤ M * ∫⁻ q in (univ.pi fun _ ↦ R) ×ˢ (univ.pi fun _ ↦ R), G q.2 ∂(volume.prod volume) :=
        Measure.setLIntegral_compProd_comp_fst_le (F := fun q : (η → A) × (ι → A) ↦ G q.2)
          ((MeasurableSet.univ_pi fun _ ↦ hR).prod (.univ_pi fun _ ↦ hR)) (.univ_pi fun _ ↦ hR)
          (.of_forall fun q _ ↦ h_mass q) (by fun_prop)
    _ = _ := by
        rw [setLIntegral_prod (fun q : (η → A) × (ι → A) ↦ G q.2) (by fun_prop)]
        simp only [setLIntegral_const, volume_pi_pi, Finset.prod_const, Finset.card_univ, h_card]
        ring

end TauCeti
