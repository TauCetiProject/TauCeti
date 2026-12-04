/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Witt
import TauCeti.Algebra.Ring.Prod

/-!
# Regression examples: a split hermitian space of rank three has Witt index one

Over the split algebra `E = F × F` of a field `F`, with the involution `σ (a, b) = (b, a)`, a
hermitian space of rank `n` has Witt index `⌊n / 2⌋`
(`TauCeti.SignedHermitianSpace.wittIndex_split`). For `n = 3`:

* the space `H ⊥ ⟨1⟩`, a hyperbolic plane plus the line `⟨1⟩ = E` with form `σ x * y`, has rank
  three and Witt index `1`: not `0` (it is not anisotropic) and not `3 / 2`;
* every hermitian space of rank three over `F × F` is isometric to `H ⊥ ⟨1⟩`
  (`TauCeti.SignedHermitianSpace.equivalent_hyperbolic_prod_split`), so has Witt index `1`.
-/

public section

open Module TauCeti SignedHermitianSpace

namespace TauCeti.Examples.SplitWittIndex

variable {F : Type*} [Field F]

/-- The involution `(a, b) ↦ (b, a)` of `F × F`. -/
abbrev swapHom : F × F →+* F × F := (RingEquiv.prodComm : F × F ≃+* F × F)

/-- The involution `(a, b) ↦ (b, a)` is its own inverse. -/
local instance instRingHomInvPairSwapHom : RingHomInvPair (swapHom (F := F)) swapHom :=
  RingHomInvPair.of_forall_eq_swap fun _ ↦ rfl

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

/-- `H ⊥ ⟨1⟩` has rank three over `F × F`. -/
theorem finrank_hyperbolicProdLine :
    finrank (F × F) (((Fin 1 → F × F) × (Fin 1 → F × F)) × (Fin 1 → F × F)) = 3 := by
  simp [finrank_prod]

/-- **`H ⊥ ⟨1⟩` over `F × F` has Witt index `1`**, `⌊3 / 2⌋`. -/
theorem wittIndex_hyperbolicProdLine : (hyperbolicProdLine F).wittIndex = 1 := by
  rw [(hyperbolicProdLine F).wittIndex_split fun _ ↦ rfl, finrank_hyperbolicProdLine]

/-- **`H ⊥ ⟨1⟩` over `F × F` is not anisotropic**: its Witt index is not `0`. -/
theorem not_anisotropic_hyperbolicProdLine : ¬(hyperbolicProdLine F).Anisotropic := by
  rw [(hyperbolicProdLine F).anisotropic_split_iff fun _ ↦ rfl, finrank_hyperbolicProdLine]
  decide

/-- Twice the Witt index of `H ⊥ ⟨1⟩` is `2`, not the rank `3`: the space is not hyperbolic. -/
theorem two_mul_wittIndex_hyperbolicProdLine_ne :
    2 * (hyperbolicProdLine F).wittIndex ≠
      finrank (F × F) (((Fin 1 → F × F) × (Fin 1 → F × F)) × (Fin 1 → F × F)) := by
  rw [wittIndex_hyperbolicProdLine, finrank_hyperbolicProdLine]
  decide

variable {V : Type*} [AddCommGroup V] [Module (F × F) V] [Module.Free (F × F) V]
  [Module.Finite (F × F) V]

/-- **Every hermitian space of rank three over `F × F` is isometric to `H ⊥ ⟨1⟩`.** -/
theorem equivalent_hyperbolicProdLine (H : SignedHermitianSpace (F × F) V swapHom 1)
    (hV : finrank (F × F) V = 3) : Equivalent H (hyperbolicProdLine F) := by
  have h := H.equivalent_hyperbolic_prod_split (fun _ ↦ rfl) (line F) (by simp [hV])
  rwa [hV] at h

/-- **Every hermitian space of rank three over `F × F` has Witt index `1`.** -/
theorem wittIndex_eq_one (H : SignedHermitianSpace (F × F) V swapHom 1)
    (hV : finrank (F × F) V = 3) : H.wittIndex = 1 := by
  rw [H.wittIndex_split fun _ ↦ rfl, hV]

end TauCeti.Examples.SplitWittIndex

end
