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

The frame variables are those of `New.lintegral_mul_le_of_frameMatrix_le` in [ShortProof],
`New/Spanning/Bessel/SobolevBound.lean`. Here we split the matrix entries directly, before
changing variables in each fiber to multiplication by elements of the frame fixer.
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*}

private abbrev UpperPos (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The frame, middle and dual columns partition the free complex positions. -/
private def frameIndex (ϱ : ℕ) (κ : Type*) :
    UpperPos (ϱ + 1) ⊕ (Fin ϱ × κ) ⊕ UpperPos ϱ ≃
      {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} where
  -- In each triangular block, reduce the pair projections in the strict inequality.
  toFun
    | .inl ⟨(a, b), h⟩ => ⟨(⟨a, by change a < b at h; omega⟩, besselFrame b),
        by change a < b at h; simp; omega⟩
    | .inr (.inl (a, i)) => ⟨(a, .inr (.inl (.inl i))), by simp; omega⟩
    | .inr (.inr ⟨(a, b), h⟩) => ⟨(a, .inr (.inr b)),
        by change a < b at h; simp; omega⟩
  invFun := by
    rintro ⟨⟨a, j⟩, h⟩
    rcases j with b | (i | ⟨⟩) | b <;> simp at h
    · exact .inl ⟨(a.castSucc, b.castSucc), by simp; omega⟩
    · exact .inr (.inl (a, i))
    · exact .inl ⟨(a.castSucc, Fin.last ϱ), Fin.castSucc_lt_last a⟩
    · exact .inr (.inr ⟨(a, b), by change a < b; omega⟩)
  left_inv := by
    rintro (⟨⟨a, b⟩, h⟩ | ⟨a, i⟩ | ⟨⟨a, b⟩, h⟩)
    · dsimp only
      -- Revert the position proof so the column can be rewritten under the dependent match.
      generalize_proofs ha _ _ _ hp
      revert hp
      cases b using Fin.lastCases
      · rw [besselFrame_last]
        intro
        rfl
      · rw [besselFrame_castSucc]
        intro
        rfl
    · rfl
    · rfl
  right_inv := by
    rintro ⟨⟨a, b | (i | ⟨⟩) | b⟩, h⟩ <;> simp [BesselIndex.z]

/-- Reindex the complex entries and retain the imaginary diagonal coordinates. -/
private noncomputable def splitEntries (ϱ : ℕ) (κ : Type*) :
    BesselUFreeCoords ϱ κ ≃ᵐ (UpperPos (ϱ + 1) → ℂ) × BesselFreeCoords ϱ κ :=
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
      ({p : Fin (ϱ + 1) × Fin (ϱ + 1) // p.1 < p.2} → ℂ) × BesselFreeCoords ϱ κ :=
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
  have read (p : UpperPos (ϱ + 1) ⊕ (Fin ϱ × κ) ⊕ UpperPos ϱ) :=
    (Equiv.piCongrLeft_symm_apply (fun _ ↦ ℂ) (frameIndex ϱ κ)
      (besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).1 p).trans (besselUFreeEntries_fst_apply _ _)
  refine Prod.ext (funext fun ⟨⟨a, b⟩, h⟩ ↦ ?_) (Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
    (Prod.ext (funext fun p ↦ ?_) ?_))
  · cases a using Fin.lastCases
    · exact False.elim (not_lt_of_ge (Fin.le_last b) h)
    · rename_i i
      simp only [besselFrame_castSucc]
      exact read (.inl ⟨(i.castSucc, b), h⟩)
  · exact read (.inr (.inl (i, j)))
  · exact read (.inr (.inr p))
  · exact funext (besselUFreeEntries_snd_apply _)

/-- The frame entries and the remaining free entries have product Lebesgue measure. -/
theorem measurePreserving_besselUFrameFreeEntries (hN : star N = N) :
    MeasurePreserving (besselUFrameFreeEntries (ϱ := ϱ) (κ := κ) hN)
      (besselUVolume ϱ κ N) volume := by
  have hc := measurePreserving_curry fun (_ : Fin ϱ) (_ : κ) ↦ (volume : Measure ℂ)
  refine (measurePreserving_besselUFreeEntriesMeasurableEquiv hN).trans ?_
  unfold splitEntries
  dsimp only
  refine MeasurePreserving.trans (μb := volume) ?_ ?_
  · refine MeasurePreserving.prod ?_ (MeasurePreserving.id _)
    exact ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) (frameIndex ϱ κ)).symm _).trans
      ((volume_measurePreserving_sumPiEquivProdPi _).trans <| (MeasurePreserving.id _).prod <|
        (volume_measurePreserving_sumPiEquivProdPi _).trans <| hc.prod (MeasurePreserving.id _))
  · refine MeasurePreserving.trans (μb := volume) volume_preserving_prodAssoc ?_
    -- Resolve finiteness of the factors before assembling the nested product.
    have : SigmaFinite (volume : Measure (Fin ϱ → κ → ℂ)) := inferInstance
    have : SigmaFinite (volume : Measure (UpperPos ϱ → ℂ)) := inferInstance
    have last := (MeasurePreserving.id (volume : Measure (UpperPos (ϱ + 1) → ℂ))).prod
      (measurePreserving_prodAssoc (volume : Measure (Fin ϱ → κ → ℂ))
        (volume : Measure (UpperPos ϱ → ℂ)) (volume : Measure (Fin ϱ → ℝ)))
    exact last

end TauCeti
