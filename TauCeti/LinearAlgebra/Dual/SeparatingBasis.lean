/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Separating families of linear forms with few nonzero members

Let `βₖ` be a finite family of linear forms on a vector space `V` which separates the points of `V`.
Then `V` is finite-dimensional, and at least `dim V` of the forms are nonzero. If at most `dim V` of
them are nonzero, then the nonzero ones are exactly the coordinates of a basis of `V`. Further facts
about bases and linear forms are in `TauCeti.LinearAlgebra.Dual.Basis`.

## Main statements

* `TauCeti.exists_basis_repr_eq_of_separating`: the basis whose coordinates are the nonzero forms.
-/

public section

open Function Module Set

namespace TauCeti

/-- If at most `dim V` linear forms `βₖ` on `V` are nonzero and together they separate the points
of `V`, then the nonzero ones are the coordinates of a basis of `V`. -/
theorem exists_basis_repr_eq_of_separating {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] {β : ι → Dual K V}
    (hcard : {k | β k ≠ 0}.ncard ≤ finrank K V) (hsep : ∀ ξ, (∀ k, β k ξ = 0) → ξ = 0) :
    ∃ (κ : Fin (finrank K V) → ι) (b : Basis (Fin (finrank K V)) K V),
      Injective κ ∧ (∀ k ∉ range κ, β k = 0) ∧ ∀ ξ i, b.repr ξ i = β (κ i) ξ := by
  let W := {k // β k ≠ 0}
  let φ : V →ₗ[K] W → K := LinearMap.pi fun k ↦ β k
  have hφ : Injective φ := (injective_iff_map_eq_zero φ).2 fun ξ hξ ↦ hsep ξ fun k ↦ by
    by_cases hk : β k = 0
    · simp [hk]
    · simpa [φ] using congrFun hξ ⟨k, hk⟩
  have hWf : finrank K (W → K) = Nat.card W := by
    have := Fintype.ofFinite W
    rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hW : Nat.card W = finrank K V := by
    refine le_antisymm hcard ?_
    exact (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq hWf
  let ε : Fin (finrank K V) ≃ W := (finCongr hW.symm).trans (Finite.equivFin W).symm
  let ψ : V ≃ₗ[K] Fin (finrank K V) → K :=
    (LinearEquiv.ofInjectiveOfFinrankEq φ hφ (hW.symm.trans hWf.symm)).trans
      (LinearEquiv.funCongrLeft K K ε)
  refine ⟨fun i ↦ ε i, .ofEquivFun ψ, Subtype.val_injective.comp ε.injective, fun k hk ↦ ?_,
    fun ξ i ↦ ?_⟩
  · by_contra hk0
    exact hk ⟨ε.symm ⟨k, hk0⟩, congrArg Subtype.val (ε.apply_symm_apply _)⟩
  · rw [Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, ← LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_ofInjectiveOfFinrankEq, LinearMap.pi_apply]

end TauCeti
