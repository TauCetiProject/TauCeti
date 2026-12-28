/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Folding.EvenTypeA.Basic
public import TauCeti.LinearAlgebra.RootSystem.TypeA.Coordinates

/-!
# Classical coordinates for the even type-A orbit-sum fold

Under the type-A coordinate equivalence, the short fold axes become the vectors
`TauCeti.zeroSumFoldAxis`, given by `eᵢ - e_{2n-i}`.
The interval description of the orbit sums gives the classical type-B roots in these coordinates.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, plates I and II.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] (n : ℕ)

/-- The short axis of the even type-A reversal is the difference of the coordinate vectors
at opposite letters, numbered from the outside toward the middle. -/
def zeroSumFoldAxis (i : Fin n) : Fin (2 * n + 1) → R :=
  Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
    Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1

/-- The short axis is the difference of opposite coordinate vectors. -/
theorem zeroSumFoldAxis_eq (i : Fin n) :
    zeroSumFoldAxis (R := R) n i = Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
      Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1 := (rfl)

/-- Every short fold axis has coordinate sum zero. -/
theorem zeroSumFoldAxis_mem_singleParityCheckCode (i : Fin n) :
    zeroSumFoldAxis (R := R) n i ∈ singleParityCheckCode R (Fin (2 * n + 1)) := by
  rw [zeroSumFoldAxis_eq]
  exact single_sub_single_mem_singleParityCheckCode _ _

end TauCeti

namespace RootPairing.Base

open TauCeti Finset

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem]
  {b : P.Base} {σ : P.Aut} {n : ℕ} (e : Fin (2 * n) ≃ b.support)

/-- The short axis of the even type-A fold in the sum-zero hyperplane is the difference of
coordinate vectors at opposite letters. -/
@[simp]
theorem coe_typeAWeightEquiv_typeAFoldAxis (i : Fin n) :
    (b.typeAWeightEquiv e (b.typeAFoldAxis e i) : Fin (2 * n + 1) → R) =
      zeroSumFoldAxis n i := by
  rw [zeroSumFoldAxis_eq, typeAFoldAxis_eq_sum, map_sum, Submodule.coe_sum]
  simp only [apply_ite, map_zero, coe_typeAWeightEquiv_root, Submodule.coe_zero]
  let a : Fin (2 * n + 1) := i.castLE (by omega)
  have ha : a ≤ a.rev := by simp [a, Fin.le_def, Fin.val_rev]; omega
  simpa only [a, Fin.val_castLE, Fin.val_rev, Nat.succ_sub_succ_eq_sub] using
    sum_ite_zeroSumSimpleRoot (R := R) (2 * n) ha

/-- The simple orbit sums in classical coordinates are consecutive differences of the short axes,
with the last axis itself as the last simple root. -/
theorem coe_typeAWeightEquiv_orbitSum_simple [Finite ι]
    (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev) (i : Fin n) :
    (b.typeAWeightEquiv e (P.orbitSum σ (e (i.castLE (by omega)))) : Fin (2 * n + 1) → R) =
      if h : i.val + 1 < n then zeroSumFoldAxis n i - zeroSumFoldAxis n ⟨i.val + 1, h⟩
      else zeroSumFoldAxis n i := by
  rw [orbitSum_simple_of_evenTypeA hrev]
  split <;> simp only [map_sub, Submodule.coe_sub, coe_typeAWeightEquiv_typeAFoldAxis]

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R] [CharZero R]
  (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n) i j)

include hrev he in
/-- The positive orbit sums in classical coordinates are exactly the short axes `fᵢ`, and
`fᵢ ± fⱼ` for `i < j`. Each displayed vector has a positive root lift. -/
theorem exists_isPos_orbitSum_eq_iff_typeAWeightEquiv {x : M} :
    (∃ r, b.IsPos r ∧ P.orbitSum σ r = x) ↔
      ∃ i, (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = zeroSumFoldAxis n i ∨ ∃ j, i < j ∧
        ((b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) =
          zeroSumFoldAxis n i - zeroSumFoldAxis n j ∨
          (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) =
            zeroSumFoldAxis n i + zeroSumFoldAxis n j) := by
  rw [Base.exists_isPos_orbitSum_eq_iff_of_evenTypeA hrev he]
  simp only [← coe_typeAWeightEquiv_typeAFoldAxis e, ← Submodule.coe_sub,
    ← Submodule.coe_add, ← map_sub, ← map_add, Subtype.coe_inj,
    (b.typeAWeightEquiv e).injective.eq_iff]

end RootPairing.Base

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem]
  {b : P.Base} {σ : P.Aut} {n : ℕ} {e : Fin (2 * n) ≃ b.support}
  [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R] [CharZero R]
  (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n) i j)

include hrev he in
/-- In classical coordinates on the hyperplane of `2n + 1` letters, the distinct orbit sums
under reversal are precisely the vectors `±fᵢ`, `±(fᵢ - fⱼ)` and `±(fᵢ + fⱼ)` for `i < j`, where
`fᵢ = eᵢ - e_{2n-i}`. -/
theorem mem_foldedIndices_iff_typeAWeightEquiv {x : M} :
    x ∈ P.foldedIndices σ ↔
      ∃ y, ((b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = y ∨
        (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = -y) ∧
        ∃ i, y = zeroSumFoldAxis n i ∨ ∃ j, i < j ∧
          (y = zeroSumFoldAxis n i - zeroSumFoldAxis n j ∨
            y = zeroSumFoldAxis n i + zeroSumFoldAxis n j) := by
  have hsign (v : M) :
      (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) =
        (b.typeAWeightEquiv e v : Fin (2 * n + 1) → R) ∨
      (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) =
        -(b.typeAWeightEquiv e v : Fin (2 * n + 1) → R) ↔ x = v ∨ x = -v := by
    simp only [← Submodule.coe_neg, ← map_neg, Subtype.coe_inj,
      (b.typeAWeightEquiv e).injective.eq_iff]
  rw [RootPairing.mem_foldedIndices_iff_of_evenTypeA hrev he]
  simp only [← Base.coe_typeAWeightEquiv_typeAFoldAxis e, ← Submodule.coe_sub,
    ← Submodule.coe_add, ← map_sub, ← map_add]
  constructor
  · rintro ⟨y, hxy, i, rfl | ⟨j, hij, rfl | rfl⟩⟩
    · exact ⟨_, (hsign _).mpr hxy, i, Or.inl rfl⟩
    · exact ⟨_, (hsign _).mpr hxy, i, Or.inr ⟨j, hij, Or.inl rfl⟩⟩
    · exact ⟨_, (hsign _).mpr hxy, i, Or.inr ⟨j, hij, Or.inr rfl⟩⟩
  · rintro ⟨y, hxy, i, rfl | ⟨j, hij, rfl | rfl⟩⟩
    · exact ⟨_, (hsign _).mp hxy, i, Or.inl rfl⟩
    · exact ⟨_, (hsign _).mp hxy, i, Or.inr ⟨j, hij, Or.inl rfl⟩⟩
    · exact ⟨_, (hsign _).mp hxy, i, Or.inr ⟨j, hij, Or.inr rfl⟩⟩

end RootPairing
