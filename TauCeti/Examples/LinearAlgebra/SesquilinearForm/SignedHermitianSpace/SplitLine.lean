/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Witt
import TauCeti.Algebra.Ring.Prod

/-!
# Regression examples: the split hermitian line is anisotropic

Examples of the notion of isotropic vector over the split algebra `E = F × F` of a field `F`,
with the involution `σ (a, b) = (b, a)`. On the line `⟨1⟩ = E`, with form `h(x, y) = σ x * y`:

* the vector `x = (1, 0)` has `h(x, x) = 0`, but `E x` is not free: `(0, 1) • x = 0`;
* so `x` is not isotropic in the sense of `TauCeti.SignedHermitianSpace.IsIsotropic`, and it is
  not the first vector of any hyperbolic pair in `⟨1⟩`
  (`TauCeti.SignedHermitianSpace.IsHyperbolicFrame.isIsotropic_left`);
* `⟨1⟩` is anisotropic, as an instance of `TauCeti.SignedHermitianSpace.anisotropic_split_iff`
  (a space over `F × F` of rank at most one is anisotropic).

The naive notion "`x ≠ 0` and `h(x, x) = 0`" would call `(1, 0)` isotropic, and the statement
that every isotropic vector lies in a hyperbolic plane would fail.
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.Examples.SplitLine

variable {F : Type*} [Field F]

/-- The involution `(a, b) ↦ (b, a)` is its own inverse. -/
local instance instRingHomInvPairProdComm :
    RingHomInvPair ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F)
      ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F) :=
  RingHomInvPair.of_forall_eq_swap fun _ ↦ rfl

variable (F) in
/-- The split hermitian line `⟨1⟩` over `F × F`, with form `h(x, y) = σ (x 0) * y 0`. -/
noncomputable abbrev line : SignedHermitianSpace (F × F) (Fin 1 → F × F)
    ((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F) 1 :=
  diagonal _ 1 ![1] (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; exact one_mem _)

/-- The form of `⟨1⟩` at `x = (a, b)` is `(a b, a b)`. -/
theorem line_form_self (x : Fin 1 → F × F) :
    (line F).form x x = ((x 0).1 * (x 0).2, (x 0).1 * (x 0).2) := by
  simp only [diagonal_form_apply, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one]
  ext <;> simp [mul_comm]

/-- The vector `(1, 0)` of `⟨1⟩`. -/
abbrev e₁ : Fin 1 → F × F := fun _ ↦ (1, 0)

-- `h((1, 0), (1, 0)) = 0`.
example : (line F).form e₁ e₁ = 0 := by
  rw [line_form_self]
  simp

-- The nonzero scalar `(0, 1)` kills `(1, 0)`: `E (1, 0)` is not free.
example : ((0, 1) : F × F) • (e₁ : Fin 1 → F × F) = 0 := by
  funext i
  simp

/-- **`⟨1⟩` over `F × F` is anisotropic**, since it has rank one
(`TauCeti.SignedHermitianSpace.anisotropic_split_iff`). -/
theorem anisotropic_line : (line F).Anisotropic :=
  ((line F).anisotropic_split_iff fun _ ↦ rfl).2 (by simp)

/-- **The vector `(1, 0)` is not the first vector of any hyperbolic pair in `⟨1⟩`.** -/
theorem not_isHyperbolicFrame (y : Fin 1 → Fin 1 → F × F) :
    ¬(line F).IsHyperbolicFrame (fun _ ↦ e₁) y := fun h ↦
  (anisotropic_iff.1 anisotropic_line) _ (h.isIsotropic_left 0)

end TauCeti.Examples.SplitLine

end
