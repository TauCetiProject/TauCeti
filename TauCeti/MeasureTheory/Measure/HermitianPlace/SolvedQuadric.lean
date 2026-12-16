/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Pi.SolvedMeasure
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Logic.Equiv.Set
import TauCeti.Logic.Equiv.Sum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Kernel.Randomization

/-!
# Solving quadric measures in an identity-row block

Let `A` be a place (`TauCeti.HermitianPlace`) and `T` a hermitian matrix on `A^κ` whose rows at an
injective block `blk : B → κ` agree with those of `1`. On a quadric `h(v, v) = δ⁻¹β` of a
hyperbolic plane plus `T`, the measure integrates over all complementary vectors `w` against Haar
measure (with possibly zero fiber measures) and places the block coordinates `z` on
`z*z = δ⁻¹(β - q(w))`, where `q(w)` is `TauCeti.HermitianPlace.quadricIndex` of the complementary
form at `w`. By `TauCeti.HermitianPlace.lintegral_lintegral_quadricIndex_comm`, any s-finite kernel
disintegrating Haar measure of `A^B` along `z ↦ z*z` with mass `≤ M` on the box of `R` shows that
`P.quadricMeasure T β` is solved in `Sum.inr ∘ Sum.inl ∘ blk` with bound `M` on the box of `R`.

## Main results

* `TauCeti.HermitianPlace.isSolvedIn_quadricMeasure`: a quadric measure for a hyperbolic plane plus
  hermitian `T` is solved in any identity-row block admitting an s-finite disintegration kernel for
  `z ↦ z*z`.

## Provenance

Adapted from `New.Floors.Place.IsDisintegration.isSolvedIn_quadricMeasure` in
`grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal ProbabilityTheory

universe u

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

/-! ### Solving quadric measures in an identity-row block -/

section Block

private def splitBlockEquiv {κ₂ B κ : Type*} (e : κ₂ ⊕ B ≃ κ) :
    SplitIndex 1 κ₂ ⊕ B ≃ SplitIndex 1 κ :=
  (Equiv.sumAssoc (Fin 1) (κ₂ ⊕ Fin 1) B).trans <| (Equiv.refl (Fin 1)).sumCongr <|
    (Equiv.sumRightComm κ₂ (Fin 1) B).trans (e.sumCongr (Equiv.refl (Fin 1)))

private theorem splitBlockEquiv_inr {κ₂ B κ : Type*} (e : κ₂ ⊕ B ≃ κ) (b : B) :
    splitBlockEquiv e (Sum.inr b) = Sum.inr (Sum.inl (e (Sum.inr b))) :=
  rfl

private theorem quadricChart_sumElim_comp_symm {κ₂ B κ : Type*} [Fintype κ₂] [Fintype B]
    [Fintype κ] [DecidableEq κ] {T : Matrix κ κ A} (hT : T.IsHermitian) (e : κ₂ ⊕ B ≃ κ)
    (h_orth : ∀ (i : B) (k : κ), T (e (Sum.inr i)) k = (1 : Matrix κ κ A) (e (Sum.inr i)) k)
    (β : skewAdjoint A) (t : A) (w : κ₂ → A) (z : B → A) (a : skewAdjoint A) :
    P.quadricChart T β (t, Sum.elim w z ∘ e.symm, a) =
      Sum.elim (P.quadricChart (T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
        (β - P.quadricIndex (star z ⬝ᵥ z)) (t, w, a)) z ∘ (splitBlockEquiv e).symm := by
  have hform := hT.star_sumElim_dotProduct_mulVec_of_apply_eq_one_apply e h_orth w z
  have hidx : (P.quadricIndex (star z ⬝ᵥ z) : A) = P.δ * (star z ⬝ᵥ z) :=
    P.coe_quadricIndex_of_isSelfAdjoint (Matrix.star_dotProduct z z).symm
  funext k
  obtain ⟨(i | i | i) | i, rfl⟩ := (splitBlockEquiv e).surjective k
  · simp [splitBlockEquiv, quadricChart_inl, hform, hidx, mul_sub, sub_sub, add_comm]
  all_goals simp [splitBlockEquiv]

private theorem measurePreserving_prodLeftComm {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ξ] :
    MeasurePreserving (fun p : α × β × γ ↦ (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod ξ)) (ν.prod (μ.prod ξ)) :=
  (measurePreserving_prodAssoc ν μ ξ).comp <|
    (Measure.measurePreserving_swap.prod (.id ξ)).comp
      (measurePreserving_prodAssoc μ ν ξ).symm

private theorem measurePreserving_join_quadricCoords [SecondCountableTopology A] [BorelSpace A]
    [ContinuousStar A] [T2Space A] {κ₂ B κ : Type*} [Fintype κ₂] [Fintype B] [Fintype κ]
    (e : κ₂ ⊕ B ≃ κ) :
    MeasurePreserving (fun p : (B → A) × A × (κ₂ → A) × skewAdjoint A ↦
        (p.2.1, Sum.elim p.2.2.1 p.1 ∘ e.symm, p.2.2.2))
      (volume.prod (volume.prod (volume.prod P.ν))) (volume.prod (volume.prod P.ν)) := by
  have := P.isAddHaarMeasure_volume
  -- Move `z` past `t`, then past `w`, and reassociate:
  -- `(z, (t, (w, a))) ↦ (t, (z, (w, a))) ↦ (t, (w, (z, a))) ↦ (t, ((w, z), a))`.
  have h1 : MeasurePreserving (fun p : (B → A) × A × (κ₂ → A) × skewAdjoint A ↦
      (p.2.1, (p.2.2.1, p.1), p.2.2.2))
      (volume.prod (volume.prod (volume.prod P.ν)))
      (volume.prod ((volume.prod volume).prod P.ν)) :=
    ((MeasurePreserving.id volume).prod
      (measurePreserving_prodAssoc volume volume P.ν).symm).comp <|
      ((MeasurePreserving.id volume).prod
        (measurePreserving_prodLeftComm volume volume P.ν)).comp <|
        measurePreserving_prodLeftComm volume volume (volume.prod P.ν)
  exact ((MeasurePreserving.id _).prod
    ((volume_measurePreserving_sumElim_comp_symm (A := A) e).prod (MeasurePreserving.id P.ν))).comp
    h1

private theorem map_compProd_eq_quadricMeasure [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    {κ₂ B κ : Type*} [Fintype κ₂] [Fintype B] [Fintype κ] [DecidableEq κ]
    {l : Kernel (skewAdjoint A) (B → A)} [IsSFiniteKernel l]
    (hl : ∀ f : A × (B → A) → ℝ≥0∞, Measurable f →
      ∫⁻ x : B → A, f (star x ⬝ᵥ x, x) = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν)
    {T : Matrix κ κ A} (hT : T.IsHermitian) (e : κ₂ ⊕ B ≃ κ)
    (h_orth : ∀ (i : B) (k : κ), T (e (Sum.inr i)) k = (1 : Matrix κ κ A) (e (Sum.inr i)) k)
    (β : skewAdjoint A) :
    let T₂ := T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let ζ : Kernel (SplitIndex 1 κ₂ → A) (B → A) :=
      l.comap (fun y ↦ β - P.quadricIndex (star y ⬝ᵥ splitGram 1 T₂ *ᵥ y)) (by fun_prop)
    ((volume : Measure (SplitIndex 1 κ₂ → A)) ⊗ₘ ζ).map
        (fun p : (SplitIndex 1 κ₂ → A) × (B → A) ↦ Sum.elim p.1 p.2 ∘ (splitBlockEquiv e).symm) =
      P.quadricMeasure T β := by
  have := P.isAddHaarMeasure_volume
  intro T₂ ζ
  let join : (SplitIndex 1 κ₂ → A) × (B → A) → SplitIndex 1 κ → A :=
    fun p ↦ Sum.elim p.1 p.2 ∘ (splitBlockEquiv e).symm
  have hjoin : Measurable join :=
    (volume_measurePreserving_sumElim_comp_symm (A := A) (splitBlockEquiv e)).measurable
  let q : Kernel (skewAdjoint A) (SplitIndex 1 κ₂ → A) :=
    (Kernel.id ×ₖ Kernel.const _ ((volume : Measure A).prod
      ((volume : Measure (κ₂ → A)).prod P.ν))).map (fun r ↦ P.quadricChart T₂ r.1 r.2)
  have hq (b : skewAdjoint A) : q b = P.quadricMeasure T₂ b := by
    rw [Kernel.map_id_prod_const_apply _ _ (P.measurable_quadricChart_uncurry T₂),
      quadricMeasure_def]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hcoords := P.measurePreserving_join_quadricCoords e
  have hmeas : Measurable fun p : A × (κ → A) × skewAdjoint A ↦ f (P.quadricChart T β p) :=
    hf.comp (P.measurable_quadricChart T β)
  calc ∫⁻ x, f x ∂(volume ⊗ₘ ζ).map join
      = ∫⁻ y, ∫⁻ z, f (join (y, z)) ∂ζ y ∂volume := by
        rw [lintegral_map hf hjoin,
          Measure.lintegral_compProd (f := fun p ↦ f (join p)) (hf.comp hjoin)]
    _ = ∫⁻ z, ∫⁻ y, f (join (y, z)) ∂q (β - P.quadricIndex (star z ⬝ᵥ z)) ∂volume := by
        simpa only [ζ, Kernel.comap_apply, Function.comp_apply] using
          P.lintegral_lintegral_quadricIndex_comm
            (q := fun y ↦ star y ⬝ᵥ splitGram 1 T₂ *ᵥ y) (q' := fun z ↦ star z ⬝ᵥ z)
            (μ := volume) (μ' := volume) (l := q) (l' := l)
            (fun g hg ↦ by
              simpa only [hq] using
                P.lintegral_splitGram_eq_lintegral_quadricMeasure (hT.submatrix _) hg)
            hl β (hf.comp hjoin)
    _ = ∫⁻ z, ∫⁻ p, f (P.quadricChart T β (p.1, Sum.elim p.2.1 z ∘ e.symm, p.2.2))
          ∂((volume : Measure A).prod ((volume : Measure (κ₂ → A)).prod P.ν)) ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        rw [hq, quadricMeasure_def,
          lintegral_map (f := fun y ↦ f (join (y, z)))
            (hf.comp (hjoin.comp measurable_prodMk_right)) (P.measurable_quadricChart T₂ _)]
        exact lintegral_congr fun ⟨t, w, a⟩ ↦
          congrArg f (P.quadricChart_sumElim_comp_symm hT e h_orth β t w z a).symm
    _ = ∫⁻ x, f x ∂P.quadricMeasure T β := by
        rw [← lintegral_prod (fun p : (B → A) × A × (κ₂ → A) × skewAdjoint A ↦
            f (P.quadricChart T β (p.2.1, Sum.elim p.2.2.1 p.1 ∘ e.symm, p.2.2.2)))
            (hmeas.comp hcoords.measurable).aemeasurable,
          hcoords.lintegral_comp hmeas, quadricMeasure_def,
          lintegral_map hf (P.measurable_quadricChart T β)]

/-- **Quadrics are solved in an identity-row block**: let `l` be an s-finite kernel disintegrating
Haar measure of `A^B` along `z ↦ z*z` (in the sense of the disintegration integral identity) with
`l_β (box of R) ≤ M` for all `β`. For a hermitian matrix `T` on `A^κ` and an injective block
`blk : B → κ` whose rows of `T` agree with those of `1`, the quadric measure `P.quadricMeasure T β`
is solved in the block `Sum.inr ∘ Sum.inl ∘ blk` with bound `M` on the box of `R`. -/
theorem isSolvedIn_quadricMeasure [ContinuousStar A] [PolishSpace A] [BorelSpace A]
    {B : Type*} {κ : Type u} [Fintype B] [Fintype κ] [DecidableEq κ]
    {R : Set A} {M : ℝ≥0∞} {l : Kernel (skewAdjoint A) (B → A)} [IsSFiniteKernel l]
    (hl : ∀ f : A × (B → A) → ℝ≥0∞, Measurable f →
      ∫⁻ x : B → A, f (star x ⬝ᵥ x, x) = ∫⁻ β, ∫⁻ x, f (↑P.δ⁻¹ * β, x) ∂l β ∂P.ν)
    (hM : ∀ β : skewAdjoint A, l β (Set.univ.pi fun _ ↦ R) ≤ M)
    {T : Matrix κ κ A} (hT : T.IsHermitian)
    {blk : B → κ} (hblk : Function.Injective blk)
    (h_orth : ∀ (i : B) (k : κ), T (blk i) k = (1 : Matrix κ κ A) (blk i) k)
    (β : skewAdjoint A) :
    IsSolvedIn (Sum.inr ∘ Sum.inl ∘ blk) (P.quadricMeasure T β) R M := by
  have := P.isAddHaarMeasure_volume
  let e : ↥(range blk)ᶜ ⊕ B ≃ κ := (Equiv.sumComm _ _).trans (Equiv.ofInjectiveSumCompl blk hblk)
  have he (b : B) : e (Sum.inr b) = blk b := by simp [e]
  have h_orth' (i : B) (k : κ) :
      T (e (Sum.inr i)) k = (1 : Matrix κ κ A) (e (Sum.inr i)) k := by
    rw [he]; exact h_orth i k
  let T₂ := T.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let ζ : Kernel (SplitIndex 1 ↥(range blk)ᶜ → A) (B → A) :=
    l.comap (fun y ↦ β - P.quadricIndex (star y ⬝ᵥ splitGram 1 T₂ *ᵥ y)) (by fun_prop)
  rw [isSolvedIn_iff]
  refine ⟨SplitIndex 1 ↥(range blk)ᶜ, inferInstance, splitBlockEquiv e, ζ,
    funext fun b ↦ by simp [splitBlockEquiv_inr, he], inferInstance,
    ⟨(volume_measurePreserving_sumElim_comp_symm (A := A) (splitBlockEquiv e)).measurable,
      P.map_compProd_eq_quadricMeasure hl hT e h_orth' β⟩, fun w ↦ ?_⟩
  dsimp only [ζ]
  rw [Kernel.comap_apply']
  exact hM _

end Block

end TauCeti.HermitianPlace
