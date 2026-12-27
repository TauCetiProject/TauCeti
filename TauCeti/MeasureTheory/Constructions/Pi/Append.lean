/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Concatenating tuples preserves product measures

For σ-finite measures `μ i` on `T`, `i : Fin (m + k)`, concatenation of tuples
`(s, u) ↦ Fin.append s u` is a measurable equivalence (`MeasurableEquiv.finAppend`) and carries
the product of `Measure.pi` over the first `m` factors and `Measure.pi` over the last `k` factors
to `Measure.pi μ` on `Fin (m + k) → T` (`MeasureTheory.measurePreserving_finAppend`). It also has
reindexed forms along any equality `h : N = m + k`
(`MeasureTheory.measurableEmbedding_finAppend_comp_cast`,
`MeasureTheory.measurePreserving_finAppend_comp_cast`). This lets an integral over `Fin N → T`
be computed by Fubini's theorem over the first `m` and the last `k` coordinates.
-/

public section

namespace MeasurableEquiv

/-- Concatenating a tuple of length `m` and a tuple of length `k` as a measurable equivalence
`(Fin m → T) × (Fin k → T) ≃ᵐ (Fin (m + k) → T)`. -/
def finAppend (m k : ℕ) (T : Type*) [MeasurableSpace T] :
    (Fin m → T) × (Fin k → T) ≃ᵐ (Fin (m + k) → T) where
  toFun z := Fin.append z.1 z.2
  invFun w := (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd m j))
  left_inv z := by
    ext i
    · exact Fin.append_left z.1 z.2 i
    · exact Fin.append_right z.1 z.2 i
  right_inv w := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact Fin.append_left _ _ j
    · exact Fin.append_right _ _ j
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Fin.append_left]
      fun_prop
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Fin.append_right]
      fun_prop
  measurable_invFun := by
    dsimp only [Equiv.coe_fn_symm_mk]
    fun_prop

/-- Applying `finAppend` concatenates the two tuples via `Fin.append`. -/
@[simp]
theorem finAppend_apply (m k : ℕ) (T : Type*) [MeasurableSpace T]
    (z : (Fin m → T) × (Fin k → T)) :
    finAppend m k T z = Fin.append z.1 z.2 :=
  (rfl)

/-- As a function, `finAppend` is `fun z ↦ Fin.append z.1 z.2`. -/
theorem coe_finAppend (m k : ℕ) (T : Type*) [MeasurableSpace T] :
    ⇑(finAppend m k T) = fun z ↦ Fin.append z.1 z.2 :=
  (rfl)

/-- The inverse of `finAppend` splits a tuple of length `m + k` into its first `m` and last `k`
coordinates. -/
@[simp]
theorem finAppend_symm_apply (m k : ℕ) (T : Type*) [MeasurableSpace T] (w : Fin (m + k) → T) :
    (finAppend m k T).symm w = (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd m j)) :=
  (rfl)

end MeasurableEquiv

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T]

/-- Concatenation of tuples carries the product of the product measures over the first `m` and
the last `k` coordinates to the product measure over all `m + k` coordinates. -/
theorem measurePreserving_finAppend {m k : ℕ} (μ : Fin (m + k) → Measure T)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2)
      ((Measure.pi fun i ↦ μ (Fin.castAdd k i)).prod (Measure.pi fun j ↦ μ (Fin.natAdd m j)))
      (Measure.pi μ) := by
  -- Concatenation is reindexing along `finSumFinEquiv` after merging the two tuples.
  have h := (measurePreserving_piCongrLeft (α := fun _ ↦ T) μ finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm fun b ↦ μ (finSumFinEquiv b))
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h
  convert h using 1
  funext z i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i <;>
    simp [MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
      Equiv.piCongrLeft_apply_eq_cast]

/-- Concatenation of tuples followed by reindexing along `h : N = m + k` is a measurable
embedding. -/
theorem measurableEmbedding_finAppend_comp_cast {m k N : ℕ} (h : N = m + k) :
    MeasurableEmbedding
      (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2 ∘ Fin.cast h) := by
  subst h
  simpa only [Fin.cast_refl, Function.comp_id, ← MeasurableEquiv.coe_finAppend] using
    (MeasurableEquiv.finAppend m k T).measurableEmbedding

/-- Concatenation of tuples followed by reindexing along `h : N = m + k` carries the product of
the product measures over the first `m` and last `k` coordinates to `Measure.pi μ`. -/
theorem measurePreserving_finAppend_comp_cast {m k N : ℕ} (h : N = m + k) (μ : Fin N → Measure T)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2 ∘ Fin.cast h)
      ((Measure.pi fun i ↦ μ ((Fin.castAdd k i).cast h.symm)).prod
        (Measure.pi fun j ↦ μ ((Fin.natAdd m j).cast h.symm)))
      (Measure.pi μ) := by
  subst h
  simpa [Fin.cast_refl] using measurePreserving_finAppend μ

end MeasureTheory
