/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.RelevantPair.Basic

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
