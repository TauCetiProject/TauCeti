/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Basic.Complex.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Rescaling

/-!
# Regression examples: relevant pairs of hermitian spaces

These examples exercise `TauCeti.SignedHermitianSpace.IsRelevantPair` and
`TauCeti.SignedHermitianSpace.RelevantFrame` over the split algebra `ℚ × ℚ`, whose involution
exchanges the factors:

* the zero space in the line `⟨1⟩` is a relevant pair of codimension `1` (`r = 0`), so relevance
  allows a smaller space of rank zero;
* the zero space in `H ⊥ ⟨1⟩` is a relevant pair of codimension `3` (`r = 1`), and the frame
  gives rank `3`;
* on the split line `⟨1⟩`, the nonzero vector `(1, 0)` has norm `0`, so it is the line vector of
  no frame, whereas `(1, 1)` has norm `1` and `(2, 1)` has norm `2`.

Over `ℂ` with complex conjugation, negating the forms (rescaling by `c = -1`) keeps the zero space
in `H ⊥ ⟨1⟩` a relevant pair, and sends the line vector of its standard frame, of norm `1`, to a
line vector of norm `-1`: rescaling by `-1` exchanges the two signs of the line.
-/

open Module TauCeti SignedHermitianSpace

-- The zero space in the split line `⟨1⟩`, embedded by `0`, is a relevant pair with `r = 0`.
example (σ : ℚ × ℚ →+* ℚ × ℚ) [RingHomInvPair σ σ] :
    IsRelevantPair (diagonal σ 1 (fun _ : Fin 0 ↦ 1) (fun _ ↦ by simp) fun _ ↦ one_mem _)
      (relevantComplement (ℚ × ℚ) σ 0 1 (map_one σ) isUnit_one) 0 0 :=
  ⟨by simp, 1, map_one σ, isUnit_one, LinearMap.id, fun _ _ ↦ rfl, by simp⟩

-- The zero space in `H ⊥ ⟨1⟩` over `ℚ × ℚ` has a frame, so the ambient space has rank `3`.
example (σ : ℚ × ℚ →+* ℚ × ℚ) [RingHomInvPair σ σ] :
    finrank (ℚ × ℚ) ((Fin 0 → ℚ × ℚ) × (((Fin 1 → ℚ × ℚ) × (Fin 1 → ℚ × ℚ)) × (Fin 1 → ℚ × ℚ))) =
      3 := by
  rw [(RelevantFrame.standard
    (diagonal σ 1 (fun _ : Fin 0 ↦ 1) (fun _ ↦ by simp) fun _ ↦ one_mem _) 1 1 (map_one σ)
    isUnit_one).finrank_eq]
  simp

-- On the split line `⟨1⟩`, a frame never has line vector `(1, 0)`: its norm is `0`.
example (σ : ℚ × ℚ →+* ℚ × ℚ) [RingHomInvPair σ σ] (hσ : ∀ x, σ x = x.swap)
    (f : RelevantFrame (diagonal σ 1 (fun _ : Fin 0 ↦ 1) (fun _ ↦ by simp) fun _ ↦ one_mem _)
      (relevantComplement (ℚ × ℚ) σ 0 1 (map_one σ) isUnit_one) 0 0) :
    f.e ≠ (0, fun _ ↦ (1, 0)) := by
  intro he
  have := f.isUnit_form_self
  simp [he, hσ, Prod.isUnit_iff] at this

-- On the split line `⟨1⟩`, the vectors `(1, 1)` and `(2, 1)` have norms `1` and `2`.
example (σ : ℚ × ℚ →+* ℚ × ℚ) [RingHomInvPair σ σ] (hσ : ∀ x, σ x = x.swap) :
    (relevantComplement (ℚ × ℚ) σ 0 1 (map_one σ) isUnit_one).form (0, fun _ ↦ (1, 1))
        (0, fun _ ↦ (1, 1)) = 1 ∧
      (relevantComplement (ℚ × ℚ) σ 0 1 (map_one σ) isUnit_one).form (0, fun _ ↦ (2, 1))
        (0, fun _ ↦ (2, 1)) = 2 := by
  constructor <;> ext <;> simp [hσ]

-- Over `ℂ`, the zero space in `H ⊥ ⟨1⟩` stays a relevant pair, with `r = 1`, for the negated forms.
example :
    let HW := diagonal (starRingEnd ℂ) 1 (fun _ : Fin 0 ↦ 1) (fun _ ↦ by simp) fun _ ↦ one_mem _
    let HV := relevantComplement ℂ (starRingEnd ℂ) 1 1 (map_one _) isUnit_one
    IsRelevantPair (HW.unitsSMul (ε' := 1) (-1) (by simp)) (HV.unitsSMul (ε' := 1) (-1) (by simp))
      0 1 :=
  (isRelevantPair_unitsSMul_iff (-1) (by simp)).2 ⟨by simp, 1, map_one _, isUnit_one,
    LinearMap.id, fun _ _ ↦ rfl, by simp⟩

-- Over `ℂ`, negating the forms sends the line vector of norm `1` of the standard frame of
-- `0 ↪ ⟨1⟩` to a line vector of norm `-1`.
example :
    let HW := diagonal (starRingEnd ℂ) 1 (fun _ : Fin 0 ↦ 1) (fun _ ↦ by simp) fun _ ↦ one_mem _
    let HV := HW.prod (relevantComplement ℂ (starRingEnd ℂ) 0 1 (map_one _) isUnit_one)
    let f := RelevantFrame.unitsSMulEquiv (-1) (by simp)
      (RelevantFrame.standard HW 0 1 (map_one (starRingEnd ℂ)) isUnit_one)
    (HV.unitsSMul (ε' := 1) (-1) (by simp)).form f.e f.e = -1 := by
  simp
