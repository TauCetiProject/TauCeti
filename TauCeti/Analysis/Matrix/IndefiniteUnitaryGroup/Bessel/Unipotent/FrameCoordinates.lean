/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Volume
public import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Frame coordinates for the measure on the Bessel unipotent group

The free entries of `U` split into two lists. The first consists of the strictly upper entries
of the block on the frame. The others have exactly the indices of the free entries of the
frame fixer `U⁰`. The resulting chart carries `besselUVolume` to product Lebesgue measure.
This lets one restrict the frame block in an integral while leaving the other entries free.

## Provenance

[ShortProof] is lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
The frame variables come from `New.lintegral_mul_le_of_frameMatrix_le` in
`grh/src/New/Spanning/Bessel/SobolevBound.lean`. Here we split the matrix entries before
changing variables in each fiber to multiplication by elements of the frame fixer.
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*}

/-- The frame, middle and dual columns partition the free complex positions. -/
private def frameIndex (ϱ : ℕ) (κ : Type*) :
    FinStrictUpper (ϱ + 1) ⊕ (Fin ϱ × κ) ⊕ FinStrictUpper ϱ ≃
      {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} where
  toFun
    | .inl ⟨(a, b), h⟩ => ⟨(a.castPred (Fin.ne_last_of_lt h), besselFrame b),
        by dsimp only at h; simp; omega⟩
    | .inr (.inl (a, i)) => ⟨(a, .inr (.inl (.inl i))), by simp; omega⟩
    | .inr (.inr ⟨(a, b), h⟩) => ⟨(a, .inr (.inr b)),
        by dsimp only at h; simp; omega⟩
  invFun
    | ⟨(a, .inl b), h⟩ => .inl ⟨(a.castSucc, b.castSucc), by
        simp at h
        simp
        omega⟩
    | ⟨(a, .inr (.inl (.inl i))), _⟩ => .inr (.inl (a, i))
    | ⟨(a, .inr (.inl (.inr ⟨⟩))), _⟩ =>
        .inl ⟨(a.castSucc, Fin.last ϱ), Fin.castSucc_lt_last a⟩
    | ⟨(a, .inr (.inr b)), h⟩ => .inr (.inr ⟨(a, b), by
        simp at h
        dsimp only
        omega⟩)
  left_inv := by
    rintro (⟨⟨a, b⟩, h⟩ | ⟨a, i⟩ | ⟨⟨a, b⟩, h⟩)
    · cases b using Fin.lastCases <;> simp [BesselIndex.z]
    · rfl
    · rfl
  right_inv := by
    rintro ⟨⟨a, b | (i | ⟨⟩) | b⟩, h⟩ <;> simp [BesselIndex.z]

/-- Reindex the complex entries and retain the imaginary diagonal coordinates. -/
private noncomputable def splitEntries (ϱ : ℕ) (κ : Type*) :
    BesselUFreeCoords ϱ κ ≃ᵐ (FinStrictUpper (ϱ + 1) → ℂ) × BesselFreeCoords ϱ κ :=
  let e := (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (frameIndex ϱ κ)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi _).trans (.prodCongr (.refl _)
      ((MeasurableEquiv.sumPiEquivProdPi _).trans
        (.prodCongr (.curry (Fin ϱ) κ ℂ) (.refl _)))))
  (e.prodCongr (.refl _)).trans
    (MeasurableEquiv.prodAssoc.trans (.prodCongr (.refl _) .prodAssoc))

variable [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]

/-- Read the strict upper triangle on the frame and the remaining free entries of `U`. -/
noncomputable def besselUFrameFreeEntries (hN : star N = N) :
    besselU ϱ (middleGram (κ := κ) N) ≃ᵐ
      (FinStrictUpper (ϱ + 1) → ℂ) × BesselFreeCoords ϱ κ :=
  (besselUFreeEntriesMeasurableEquiv hN).trans (splitEntries ϱ κ)

/-- Both components read entries of the original matrix, without a change of basis. -/
@[simp] theorem besselUFrameFreeEntries_apply (hN : star N = N)
    (u : besselU ϱ (middleGram (κ := κ) N)) :
    besselUFrameFreeEntries hN u =
      (fun p ↦ ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        (besselFrame p.val.1) (besselFrame p.val.2),
        besselFreeEntries
          ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) := by
  simp only [besselUFrameFreeEntries, MeasurableEquiv.trans_apply,
    besselUFreeEntriesMeasurableEquiv_apply, besselFreeEntries_def]
  have read (p : FinStrictUpper (ϱ + 1) ⊕ (Fin ϱ × κ) ⊕ FinStrictUpper ϱ) :=
    (Equiv.piCongrLeft_symm_apply (fun _ ↦ ℂ) (frameIndex ϱ κ)
      (besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1 p).trans (besselUFreeEntries_fst_apply _ _)
  refine Prod.ext (funext fun ⟨⟨a, b⟩, h⟩ ↦ ?_) (Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
    (Prod.ext (funext fun p ↦ ?_) ?_))
  -- In splitEntries, prodAssoc and prodCongr reduce to pairing the projections.
  -- Each sumPiEquivProdPi restricts along inl or inr, and piCongrLeft.symm
  -- is definitionally the Equiv map in read. The first restriction selects the frame.
  · dsimp only
    conv_rhs => rw [← Fin.castSucc_castPred a (Fin.ne_last_of_lt h), besselFrame_castSucc]
    exact read (.inl ⟨(a, b), h⟩)
  -- On the middle restriction curry evaluates at the pair (i, j) by definition.
  · exact read (.inr (.inl (i, j)))
  -- The dual restriction passes p unchanged through refl.
  · exact read (.inr (.inr p))
  -- The outer prodCongr uses refl on the diagonal, so this is the original second projection.
  · exact funext (besselUFreeEntries_snd_apply _)

/-- The frame entries and the remaining free entries have product Lebesgue measure. -/
theorem measurePreserving_besselUFrameFreeEntries (hN : star N = N) :
    MeasurePreserving (besselUFrameFreeEntries (ϱ := ϱ) (κ := κ) hN)
      (besselUVolume ϱ κ N) volume := by
  have hc := measurePreserving_curry fun (_ : Fin ϱ) (_ : κ) ↦ (volume : Measure ℂ)
  -- Coercing trans gives function composition (MeasurableEquiv.coe_trans).
  -- The underlying functions of prodCongr and refl are Prod.map and id by definition.
  refine (measurePreserving_besselUFreeEntriesMeasurableEquiv hN).trans ?_
  unfold splitEntries
  dsimp only
  refine MeasurePreserving.trans (μb := volume) ?_ ?_
  · refine MeasurePreserving.prod ?_ (MeasurePreserving.id _)
    exact ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) (frameIndex ϱ κ)).symm _).trans
      ((volume_measurePreserving_sumPiEquivProdPi _).trans <| (MeasurePreserving.id _).prod <|
        (volume_measurePreserving_sumPiEquivProdPi _).trans <| hc.prod (MeasurePreserving.id _))
  · refine MeasurePreserving.trans (μb := volume) volume_preserving_prodAssoc ?_
    -- Without local instances for the two complex factors, SFinite search for the
    -- nested product fails. The real diagonal factor is inferred directly.
    have : SigmaFinite (volume : Measure (Fin ϱ → κ → ℂ)) := inferInstance
    have : SigmaFinite (volume : Measure (FinStrictUpper ϱ → ℂ)) := inferInstance
    exact (MeasurePreserving.id (volume : Measure (FinStrictUpper (ϱ + 1) → ℂ))).prod
      (measurePreserving_prodAssoc (volume : Measure (Fin ϱ → κ → ℂ))
        (volume : Measure (FinStrictUpper ϱ → ℂ)) (volume : Measure (Fin ϱ → ℝ)))

end TauCeti
