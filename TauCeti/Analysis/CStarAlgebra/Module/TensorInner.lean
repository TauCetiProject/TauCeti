/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Semidef

/-!
# Inner-product identities on algebraic tensors

Let `ι : M ⊗[ℂ] N → E` and `Q : M ⊗[ℂ] N → G` be complex linear maps into positive semidefinite
modules over `A` and `D`, and `π : A → D` an additive map, for instance a `⋆`-homomorphism or a
state. If `⟨Q s, Q t⟩ = π ⟨ι s, ι t⟩` holds for elementary tensors `s` and `t`, it holds for all
algebraic tensors (`CStarModule.inner_map_of_tmul`). This is the hypothesis of the quotient
identifications in `TauCeti.Analysis.CStarAlgebra.Module.Quotient.Extension`. Right modules over `C`
are covered by taking `π.op : Cᵐᵒᵖ →⋆ₙₐ[ℂ] Dᵐᵒᵖ`.
-/

public section

open scoped TensorProduct
open TauCeti (PosSemidefCStarModule IsPosSemidefCStarModuleAlong)

namespace CStarModule

variable {A D E G M N F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [PartialOrder A]
  [Norm A] [NonUnitalRing D] [StarRing D] [Module ℂ D] [PartialOrder D] [Norm D]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [PosSemidefCStarModule A E]
  [AddCommGroup G] [Module ℂ G] [SMul D G] [Norm G] [PosSemidefCStarModule D G]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [FunLike F A D] [AddMonoidHomClass F A D] (π : F) {ι : M ⊗[ℂ] N →ₗ[ℂ] E} {Q : M ⊗[ℂ] N →ₗ[ℂ] G}
  (h : ∀ m n m' n', inner D (Q (m ⊗ₜ n)) (Q (m' ⊗ₜ n')) = π (inner A (ι (m ⊗ₜ n)) (ι (m' ⊗ₜ n'))))

include h in
/-- An inner-product identity on elementary tensors extends to all algebraic tensors. -/
theorem inner_map_of_tmul (s t : M ⊗[ℂ] N) : inner D (Q s) (Q t) = π (inner A (ι s) (ι t)) := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    simp only [map_add, IsPosSemidefCStarModuleAlong.inner_add_left (NonUnitalStarAlgHom.id ℂ A),
      IsPosSemidefCStarModuleAlong.inner_add_left (NonUnitalStarAlgHom.id ℂ D), h₁, h₂]
  | tmul m n =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, PosSemidefCStarModule.inner_add_right, h₁, h₂]
    | tmul m' n' => exact h m n m' n'

end CStarModule
