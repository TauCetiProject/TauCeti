/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Witt
import TauCeti.Algebra.Ring.Prod

/-!
# Regression examples: a split hermitian space of rank three is `H ⊥ ⟨1⟩`

Over the split algebra `E = F × F` of a field `F`, with the involution `σ (a, b) = (b, a)`, every
hermitian space of rank three is isometric to `H ⊥ ⟨1⟩`, a hyperbolic plane plus the line
`⟨1⟩ = E` with form `σ x * y` (`TauCeti.SignedHermitianSpace.equivalent_hyperbolic_prod_split`).
That such a space has Witt index `⌊3 / 2⌋ = 1` follows from the general
`TauCeti.SignedHermitianSpace.wittIndex_split`; the example `⟨1, 1, 1⟩` over `ℚ × ℚ` is checked in
`TauCeti/Examples/LinearAlgebra/SesquilinearForm/WittDecomposition.lean`.
-/

public section

open Module TauCeti SignedHermitianSpace

namespace TauCeti.Examples.SplitHyperbolicProdLine

variable {F : Type*} [Field F]

/-- The involution `(a, b) ↦ (b, a)` of `F × F`. -/
abbrev swapHom : F × F →+* F × F := (RingEquiv.prodComm : F × F ≃+* F × F)

/-- The involution `swapHom` swaps the two coordinates. -/
theorem swapHom_apply (x : F × F) : swapHom x = x.swap := by
  rw [RingEquiv.coe_toRingHom, RingEquiv.coe_prodComm]

/-- The involution `(a, b) ↦ (b, a)` is its own inverse. -/
local instance instRingHomInvPairSwapHom : RingHomInvPair (swapHom (F := F)) swapHom :=
  RingHomInvPair.of_forall_eq_swap swapHom_apply

variable (F) in
/-- The split hermitian line `⟨1⟩` over `F × F`, with form `h(x, y) = σ (x 0) * y 0`. -/
noncomputable abbrev line : SignedHermitianSpace (F × F) (Fin 1 → F × F) swapHom 1 :=
  diagonal _ 1 ![1] (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; exact one_mem _)

variable (F) in
/-- The hermitian space `H ⊥ ⟨1⟩` of rank three over `F × F`. -/
noncomputable abbrev hyperbolicProdLine :
    SignedHermitianSpace (F × F) (((Fin 1 → F × F) × (Fin 1 → F × F)) × (Fin 1 → F × F))
      swapHom 1 :=
  (hyperbolic (F × F) swapHom 1 (Fin 1)).prod (line F)

variable {V : Type*} [AddCommGroup V] [Module (F × F) V] [Module.Free (F × F) V]
  [Module.Finite (F × F) V]

/-- **Every hermitian space of rank three over `F × F` is isometric to `H ⊥ ⟨1⟩`.** -/
theorem equivalent_hyperbolicProdLine (H : SignedHermitianSpace (F × F) V swapHom 1)
    (hV : finrank (F × F) V = 3) : Equivalent H (hyperbolicProdLine F) := by
  have h := H.equivalent_hyperbolic_prod_split swapHom_apply (line F) (by simp [hV])
  rw [hV] at h
  simp only [Nat.reduceDiv] at h
  exact h

end TauCeti.Examples.SplitHyperbolicProdLine

end
