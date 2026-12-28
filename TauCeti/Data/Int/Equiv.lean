/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Parity reindexing of integer pairs

`TauCeti.parityEquivProd` partitions `ℤ × ℤ` by the parity of the sum of the coordinates.
The two copies of `ℤ × ℤ` parametrize the even and odd parts by sum and difference.
This reindexes double sums by sum and difference, as in Watson's theta identities.
`TauCeti.parityEquivPi` applies this splitting in each coordinate of a pair of integer vectors.

`TauCeti.parityEquivProd` is adapted from the equivalence of the same name in
`DLMF/Theta/Identities/AdditionAndLanden.lean` of B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).
-/

public section

namespace TauCeti

/-- The parity splitting `(ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ`, sending `(j, k)` on the left to
`(j + k, j − k)` and on the right to `(j + k + 1, j − k)`. -/
def parityEquivProd : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun p := if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv := by
    rintro (⟨j, k⟩ | ⟨j, k⟩) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    · simp only [Sum.inl.injEq, Prod.mk.injEq]; omega
    · omega
    · omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv := by
    rintro ⟨m, n⟩
    dsimp only
    split_ifs
    · simp only [Sum.elim_inl, Prod.mk.injEq]; omega
    · simp only [Sum.elim_inr, Prod.mk.injEq]; omega

/-- The left copy parametrizes pairs whose coordinate sum is even. -/
@[simp]
theorem parityEquivProd_inl (p : ℤ × ℤ) :
    parityEquivProd (Sum.inl p) = (p.1 + p.2, p.1 - p.2) := (rfl)

/-- The right copy parametrizes pairs whose coordinate sum is odd. -/
@[simp]
theorem parityEquivProd_inr (p : ℤ × ℤ) :
    parityEquivProd (Sum.inr p) = (p.1 + p.2 + 1, p.1 - p.2) := (rfl)

/-- Recover the sum-and-difference coordinates, selecting the copy by parity. -/
theorem parityEquivProd_symm_apply (p : ℤ × ℤ) :
    parityEquivProd.symm p =
      if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
      else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2) := (rfl)

/-- Recover the left coordinates from a pair with even coordinate sum. -/
@[simp]
theorem parityEquivProd_symm_apply_even (j k : ℤ) :
    parityEquivProd.symm (j + k, j - k) = Sum.inl (j, k) := by
  rw [← parityEquivProd_inl (j, k), Equiv.symm_apply_apply]

/-- Recover the right coordinates from a pair with odd coordinate sum. -/
@[simp]
theorem parityEquivProd_symm_apply_odd (j k : ℤ) :
    parityEquivProd.symm (j + k + 1, j - k) = Sum.inr (j, k) := by
  rw [← parityEquivProd_inr (j, k), Equiv.symm_apply_apply]

/-- The coordinatewise parity splitting `{0, 1}^ι × (ℤ^ι)² ≃ (ℤ^ι)²`, sending `(a, p, q)` to
`(p + q + a, p − q)`. The vector `a` is the parity of the sum of the two vectors in the image. -/
def parityEquivPi (ι : Type*) :
    (ι → Fin 2) × (ι → ℤ) × (ι → ℤ) ≃ (ι → ℤ) × (ι → ℤ) :=
  ((Equiv.refl _).prodCongr (Equiv.arrowProdEquivProdArrow ι _ _).symm).trans <|
    (Equiv.arrowProdEquivProdArrow ι _ _).symm.trans <|
      (Equiv.piCongrRight fun _ ↦ (finTwoEquiv.prodCongr (Equiv.refl _)).trans <|
        (Equiv.boolProdEquivSum _).trans parityEquivProd).trans <|
          Equiv.arrowProdEquivProdArrow ι _ _

/-- The coordinates of the pair with parity vector `a` and parameters `p`. -/
@[simp]
theorem parityEquivPi_apply {ι : Type*} (a : ι → Fin 2) (p : (ι → ℤ) × (ι → ℤ)) :
    parityEquivPi ι (a, p) = (fun i ↦ p.1 i + p.2 i + (a i : ℕ), fun i ↦ p.1 i - p.2 i) := by
  have key (b : Fin 2) (x : ℤ × ℤ) :
      parityEquivProd (Equiv.boolProdEquivSum _ (finTwoEquiv b, x)) =
        (x.1 + x.2 + (b : ℕ), x.1 - x.2) := by
    match b with
    | 0 => simp [finTwoEquiv]
    | 1 => simp [finTwoEquiv]
  exact Prod.ext (funext fun i ↦ congrArg Prod.fst (key (a i) (p.1 i, p.2 i)))
    (funext fun i ↦ congrArg Prod.snd (key (a i) (p.1 i, p.2 i)))

/-- Recover the parity vector and the parameters of a pair from its image. -/
@[simp]
theorem parityEquivPi_symm_apply_add_sub {ι : Type*} (a : ι → Fin 2) (p q : ι → ℤ) :
    (parityEquivPi ι).symm (fun i ↦ p i + q i + (a i : ℕ), fun i ↦ p i - q i) = (a, p, q) := by
  rw [← parityEquivPi_apply a (p, q), Equiv.symm_apply_apply]

/-- The inverse of the coordinatewise parity splitting: the parity vector of `(n, m)` is the parity
of `n + m`, and the parameters are the integer parts of `(n + m) / 2` and `(n − m) / 2`. -/
theorem parityEquivPi_symm_apply {ι : Type*} (p : (ι → ℤ) × (ι → ℤ)) :
    (parityEquivPi ι).symm p =
      (fun i ↦ if (p.1 i + p.2 i) % 2 = 0 then 0 else 1,
        fun i ↦ (p.1 i + p.2 i) / 2, fun i ↦ (p.1 i - p.2 i) / 2) := by
  rw [Equiv.symm_apply_eq, parityEquivPi_apply]
  ext i <;> dsimp only
  · split_ifs <;> simp <;> omega
  · omega

end TauCeti
