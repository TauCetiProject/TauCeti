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

* `TauCeti.besselUFreePosEquiv`: the free complex positions of `U` as the frame positions and the
  positions of the free entries of `U⁰`.
* `TauCeti.besselFreeCoordsMeasurableEquiv`: the coordinates of `U⁰` with all complex entries in
  one family; it preserves Lebesgue measure.
* `TauCeti.besselUFrameFreeEntriesEquiv`: the chart of `U`, as a bijection.
* `TauCeti.besselUFrameFreeEntries`: the chart of `U`, as a measurable equivalence, with
  `TauCeti.measurePreserving_besselUFrameFreeEntries`. It is the same function as the bijection
  (`TauCeti.coe_besselUFrameFreeEntries`).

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

/-- The frame, middle and dual columns partition the free complex positions of `U`: the frame
positions are the pairs `a < b` of frame indices, and the others are the positions `(e_a, x_i)` and
`(e_a, e*_b)`, `a < b`, of the complex free entries of `U⁰`. -/
def besselUFreePosEquiv (ϱ : ℕ) (κ : Type*) :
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

/-- A pair `a < b` of frame indices gives the free position in row `a` and column `b`. -/
@[simp] theorem val_besselUFreePosEquiv_inl (p : FinStrictUpper (ϱ + 1)) :
    (besselUFreePosEquiv ϱ κ (.inl p)).val =
      (p.val.1.castPred (Fin.ne_last_of_lt p.property), besselFrame p.val.2) :=
  (rfl)

/-- A pair `(a, i)` gives the free position `(e_a, x_i)`. -/
@[simp] theorem val_besselUFreePosEquiv_inr_inl (q : Fin ϱ × κ) :
    (besselUFreePosEquiv ϱ κ (.inr (.inl q))).val = (q.1, .inr (.inl (.inl q.2))) :=
  (rfl)

/-- A pair `a < b` gives the free position `(e_a, e*_b)`. -/
@[simp] theorem val_besselUFreePosEquiv_inr_inr (p : FinStrictUpper ϱ) :
    (besselUFreePosEquiv ϱ κ (.inr (.inr p))).val = (p.val.1, .inr (.inr p.val.2)) :=
  (rfl)

/-- The free coordinates of `U⁰`, with the complex entries collected in one family. -/
noncomputable def besselFreeCoordsMeasurableEquiv (ϱ : ℕ) (κ : Type*) :
    ((Fin ϱ × κ) ⊕ FinStrictUpper ϱ → ℂ) × (Fin ϱ → ℝ) ≃ᵐ BesselFreeCoords ϱ κ :=
  (((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℂ).trans
    (.prodCongr (.curry (Fin ϱ) κ ℂ) (.refl _))).prodCongr (.refl _)).trans .prodAssoc

/-- `TauCeti.besselFreeCoordsMeasurableEquiv` separates the two families of complex entries. -/
@[simp] theorem besselFreeCoordsMeasurableEquiv_apply
    (q : ((Fin ϱ × κ) ⊕ FinStrictUpper ϱ → ℂ) × (Fin ϱ → ℝ)) :
    besselFreeCoordsMeasurableEquiv ϱ κ q =
      (fun a i ↦ q.1 (.inl (a, i)), fun p ↦ q.1 (.inr p), q.2) :=
  (rfl)

/-- The free entries of `U⁰` of a matrix are its free entries of `U` outside the frame
positions. -/
theorem besselFreeCoordsMeasurableEquiv_besselUFreeEntries
    (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    besselFreeCoordsMeasurableEquiv ϱ κ
      ((besselUFreeEntries M).1 ∘ besselUFreePosEquiv ϱ κ ∘ .inr, (besselUFreeEntries M).2) =
      besselFreeEntries M := by
  simp [besselFreeEntries_def, funext_iff]

/-- `TauCeti.besselFreeCoordsMeasurableEquiv` preserves Lebesgue measure. -/
theorem measurePreserving_besselFreeCoordsMeasurableEquiv [Fintype κ] :
    MeasurePreserving (besselFreeCoordsMeasurableEquiv ϱ κ) := by
  have hc := measurePreserving_curry fun (_ : Fin ϱ) (_ : κ) ↦ (volume : Measure ℂ)
  -- Without local instances for the two complex factors, SFinite search for the
  -- nested product fails. The real diagonal factor is inferred directly.
  have : SigmaFinite (volume : Measure (Fin ϱ → κ → ℂ)) := inferInstance
  have : SigmaFinite (volume : Measure (FinStrictUpper ϱ → ℂ)) := inferInstance
  exact (((volume_measurePreserving_sumPiEquivProdPi _).trans
    (hc.prod (MeasurePreserving.id _))).prod (MeasurePreserving.id _)).trans
      (measurePreserving_prodAssoc (volume : Measure (Fin ϱ → κ → ℂ))
        (volume : Measure (FinStrictUpper ϱ → ℂ)) (volume : Measure (Fin ϱ → ℝ)))

/-- Reindex the complex entries and retain the imaginary diagonal coordinates. -/
private noncomputable def splitEntries (ϱ : ℕ) (κ : Type*) :
    BesselUFreeCoords ϱ κ ≃ᵐ (FinStrictUpper (ϱ + 1) → ℂ) × BesselFreeCoords ϱ κ :=
  (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (besselUFreePosEquiv ϱ κ)).symm.trans
    (.sumPiEquivProdPi _)).prodCongr (.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans (.prodCongr (.refl _) (besselFreeCoordsMeasurableEquiv ϱ κ)))

/-- `splitEntries` separates the free entries of a matrix into the entries above the diagonal of its
frame block and its free entries of `U⁰`. -/
private theorem splitEntries_besselUFreeEntries (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    splitEntries ϱ κ (besselUFreeEntries M) =
      (fun p ↦ M (besselFrame p.val.1) (besselFrame p.val.2), besselFreeEntries M) := by
  rw [besselFreeEntries_def]
  have read (p : FinStrictUpper (ϱ + 1) ⊕ (Fin ϱ × κ) ⊕ FinStrictUpper ϱ) :=
    (Equiv.piCongrLeft_symm_apply (fun _ ↦ ℂ) (besselUFreePosEquiv ϱ κ)
      (besselUFreeEntries M).1 p).trans (besselUFreeEntries_fst_apply _ _)
  refine Prod.ext (funext fun ⟨⟨a, b⟩, h⟩ ↦ ?_) (Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
    (Prod.ext (funext fun p ↦ ?_) ?_))
  -- In splitEntries, prodAssoc, prodCongr and besselFreeCoordsMeasurableEquiv reduce to pairing the
  -- projections.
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

variable [Fintype κ] [DecidableEq κ] {N : ℂ} [NeZero N]

private theorem bijective_besselUFreeEntries (hN : star N = N) :
    Function.Bijective fun u : besselU ϱ (middleGram (κ := κ) N) ↦
      besselUFreeEntries ((u : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :=
  ⟨injective_besselUFreeEntries (NeZero.ne N), surjective_besselUFreeEntries (NeZero.ne N) hN⟩

/-- The bijection from `U` onto the pairs of a strictly upper triangular array, the entries of the
frame block above the diagonal, and a family of free entries of `U⁰`, the remaining free entries. -/
noncomputable def besselUFrameFreeEntriesEquiv (hN : star N = N) :
    besselU ϱ (middleGram (κ := κ) N) ≃ (FinStrictUpper (ϱ + 1) → ℂ) × BesselFreeCoords ϱ κ :=
  (Equiv.ofBijective _ (bijective_besselUFreeEntries hN)).trans (splitEntries ϱ κ).toEquiv

/-- Both components read entries of the original matrix, without a change of basis. -/
@[simp] theorem besselUFrameFreeEntriesEquiv_apply (hN : star N = N)
    (u : besselU ϱ (middleGram (κ := κ) N)) :
    besselUFrameFreeEntriesEquiv hN u =
      (fun p ↦ ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        (besselFrame p.val.1) (besselFrame p.val.2),
        besselFreeEntries
          ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) := by
  rw [besselUFrameFreeEntriesEquiv, Equiv.trans_apply, Equiv.ofBijective_apply,
    MeasurableEquiv.coe_toEquiv, splitEntries_besselUFreeEntries]

variable [MeasurableSpace (besselU ϱ (middleGram (κ := κ) N))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) N))]

/-- Read the strict upper triangle on the frame and the remaining free entries of `U`. -/
noncomputable def besselUFrameFreeEntries (hN : star N = N) :
    besselU ϱ (middleGram (κ := κ) N) ≃ᵐ
      (FinStrictUpper (ϱ + 1) → ℂ) × BesselFreeCoords ϱ κ :=
  (besselUFreeEntriesMeasurableEquiv hN).trans (splitEntries ϱ κ)

/-- The two forms of the chart of `U`, as a measurable equivalence and as a bijection, are the same
function. -/
@[simp] theorem coe_besselUFrameFreeEntries (hN : star N = N) :
    ⇑(besselUFrameFreeEntries (ϱ := ϱ) (κ := κ) hN) = besselUFrameFreeEntriesEquiv hN := by
  funext u
  rw [besselUFrameFreeEntries, MeasurableEquiv.trans_apply, besselUFreeEntriesMeasurableEquiv_apply,
    splitEntries_besselUFreeEntries, besselUFrameFreeEntriesEquiv_apply]

/-- Both components read entries of the original matrix, without a change of basis. -/
theorem besselUFrameFreeEntries_apply (hN : star N = N)
    (u : besselU ϱ (middleGram (κ := κ) N)) :
    besselUFrameFreeEntries hN u =
      (fun p ↦ ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        (besselFrame p.val.1) (besselFrame p.val.2),
        besselFreeEntries
          ((u : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)) := by
  rw [coe_besselUFrameFreeEntries, besselUFrameFreeEntriesEquiv_apply]

/-- The frame entries and the remaining free entries have product Lebesgue measure. -/
theorem measurePreserving_besselUFrameFreeEntries (hN : star N = N) :
    MeasurePreserving (besselUFrameFreeEntries (ϱ := ϱ) (κ := κ) hN)
      (besselUVolume ϱ κ N) volume := by
  -- Coercing trans gives function composition (MeasurableEquiv.coe_trans).
  -- The underlying functions of prodCongr and refl are Prod.map and id by definition.
  refine (measurePreserving_besselUFreeEntriesMeasurableEquiv hN).trans ?_
  unfold splitEntries
  refine MeasurePreserving.trans (μb := volume) ?_ (volume_preserving_prodAssoc.trans
    ((MeasurePreserving.id _).prod measurePreserving_besselFreeCoordsMeasurableEquiv))
  exact (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) (besselUFreePosEquiv ϱ κ)).symm _).trans
    (volume_measurePreserving_sumPiEquivProdPi _)).prod (MeasurePreserving.id _)

end TauCeti
