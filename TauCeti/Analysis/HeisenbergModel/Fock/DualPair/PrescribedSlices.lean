/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PrescribedSlices
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Fock vectors with values in the orbits of the unitary pair action

Let `T` be a finite type of places and let `h` be a mixed model with values in the Fock space of
the signs `(w, r, c) ↦ ε r * ε' c`, on which the pairs `(u, v)` of families of `U(ε)` and `U(ε')`
act by `TauCeti.Fock.piPairWeil`. For `τ` smooth with compact support and `u`, `v` smooth families,
some Fock vector with finite moments has the values `τ(x) ω(u(x), v(x)) ξ`.

## Main results

* `TauCeti.Fock.MixedModel.exists_hasFiniteMoments_slice_eq_piPairWeil`: vectors with the values
  `τ(x) ω(u(x), v(x)) ξ`.

## Provenance

Adapted from the proof of `New.Exchange.exists_isSchwartzVector_exchangeSection` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which treats the exchange section.
-/

public noncomputable section

open scoped ContDiff

namespace TauCeti.Fock

variable {R C T : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Fintype T] {ε : R → ℤˣ} {ε' : C → ℤˣ}

variable {ι' p : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype p] [DecidableEq p] [DecidableEq T]
  {ε₁ : ι' → ℤˣ}

/-- **Fock vectors with prescribed values in the orbits of the pair action.** Let `τ` be smooth with
compact support, `u` and `v` families of unitary matrices with smooth entries and `ξ` a Fock vector
with finite moments. In a mixed model with values in the Fock space of `ξ`, some Fock vector with
finite moments has the value `τ(x) ω(u(x), v(x)) ξ` at every `x`. -/
theorem MixedModel.exists_hasFiniteMoments_slice_eq_piPairWeil
    (h : MixedModel p ε₁ (blockSign T (pairSigns ε ε'))) (γ γ' : T → ℤ) {τ : (p → ℂ) → ℂ}
    (hτ : ContDiff ℝ ∞ τ) (hτ_supp : HasCompactSupport τ) {u : (p → ℂ) → T → unitaryGroup ε}
    {v : (p → ℂ) → T → unitaryGroup ε'}
    (hu : ∀ w i j, ContDiff ℝ ∞ fun x ↦ ((u x w : GL R ℂ) : Matrix R R ℂ) i j)
    (hv : ∀ w i j, ContDiff ℝ ∞ fun x ↦ ((v x w : GL C ℂ) : Matrix C C ℂ) i j)
    {ξ : FockSpace (blockSign T (pairSigns ε ε'))} (hξ : HasFiniteMoments ξ) :
    ∃ Φ : FockSpace ε₁, HasFiniteMoments Φ ∧
      ∀ x, h.slice x Φ = τ x • piPairWeil ε ε' T γ γ' (u x, v x) ξ := by
  obtain ⟨Φ, hΦ, h_eq⟩ := h.exists_hasFiniteMoments_slice_eq
    (hτ.mul (contDiff_piPairCharacter γ γ' hu hv)) hτ_supp.mul_right
    (u := fun x ↦ piPairHom ε ε' T (u x, v x)) (contDiff_piPairHom_apply hu hv) hξ
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  rw [h_eq, piPairWeil_def, _root_.smul_apply, smul_smul]

end TauCeti.Fock
