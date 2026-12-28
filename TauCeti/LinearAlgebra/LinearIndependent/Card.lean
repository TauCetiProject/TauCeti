/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Counting linearly independent families in finite vector spaces

`TauCeti.natCard_linearIndependent` extends Mathlib's `card_linearIndependent` to arbitrary finite
index types and all family lengths. This counts independent rows even when a matrix has too many
rows to have full row rank.

`TauCeti.natCard_linearMap_injective` counts the injective linear maps between two
finite-dimensional spaces, which are the independent families of images of a basis of the source.
-/

public section

namespace TauCeti

open Module

/-- The number of independent families indexed by a finite type of size `k` in a finite
`n`-dimensional vector space over a division ring of order `q` is `∏_{i<k} (q^n - q^i)`,
including zero for `n < k`. -/
theorem natCard_linearIndependent (K V : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] (ι : Type*) [Finite ι] :
    Nat.card {s : ι → V // LinearIndependent K s} =
      ∏ i : Fin (Nat.card ι), (Nat.card K ^ finrank K V - Nat.card K ^ i.val) := by
  classical
  let e := Finite.equivFin ι
  let reindex := Equiv.piCongrLeft' (fun _ ↦ V) e
  let families := reindex.subtypeEquiv
    (p := fun s ↦ LinearIndependent K s) (q := fun s ↦ LinearIndependent K s)
    (fun s ↦ by
      have h : s ∘ e.symm = reindex s := by
        funext i
        simp only [reindex, Equiv.piCongrLeft'_apply, Function.comp_apply]
      exact (linearIndependent_equiv' (R := K) e.symm h).symm)
  rw [Nat.card_congr families]
  generalize Nat.card ι = k
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card (α := K)]
  rcases le_or_gt k (finrank K V) with hk | hk
  · exact card_linearIndependent hk
  · have hempty : IsEmpty {s : Fin k → V // LinearIndependent K s} :=
      ⟨fun s ↦ hk.not_ge ((Fintype.card_fin k).symm.trans_le s.property.fintype_card_le_finrank)⟩
    rw [Nat.card_eq_zero.mpr (.inl hempty)]
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨_, hk⟩ : Fin k)) (Nat.sub_self _)).symm

/-- **Counting injective linear maps.** For finite-dimensional spaces `W` of dimension `k` and `V`
of dimension `n` over a division ring with `q` elements, the injective linear maps `W → V` number
`∏_{i<k} (q^n - q^i)`, which is zero for `n < k`. -/
theorem natCard_linearMap_injective (K W V : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Nat.card {φ : W →ₗ[K] V // Function.Injective φ} =
      ∏ i : Fin (finrank K W), (Nat.card K ^ finrank K V - Nat.card K ^ i.val) := by
  have : Finite V := Module.finite_of_finite K
  let b := finBasis K W
  let e : (W →ₗ[K] V) ≃ (Fin (finrank K W) → V) := (b.constr ℕ).symm.toEquiv
  have he (φ : W →ₗ[K] V) : e φ = φ ∘ b := funext fun i ↦ b.constr_symm_apply ℕ φ i
  have h (φ : W →ₗ[K] V) : Function.Injective φ ↔ LinearIndependent K (e φ) := by
    refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
    · rw [he]
      exact b.linearIndependent.map' φ (LinearMap.ker_eq_bot.mpr hφ)
    simpa [e] using b.injective_constr_of_linearIndependent (R₂ := ℕ) hφ
  rw [Nat.card_congr (e.subtypeEquiv (q := fun v ↦ LinearIndependent K v) h),
    natCard_linearIndependent, Nat.card_fin]

end TauCeti
