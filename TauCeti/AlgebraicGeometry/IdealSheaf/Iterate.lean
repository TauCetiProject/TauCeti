/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.CategoryTheory.Endomorphism

/-!
# Products of successive pullbacks of an ideal sheaf

For an endomorphism `σ`, `I.iterIdeal σ n` cuts out the sum of the first `n` pullbacks
of the divisor of `I`. On an invariant open complement this product has the original
open complement whenever `n` is positive.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.End (pow_zero_asHom pow_succ_asHom)

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X X' : Scheme.{u}}

/-- The ideal sheaf `∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom` defining the pole
divisor `D + σ^* D + ⋯ + (σ^{n - 1})^* D` for the `n`-fold iterate of a shift `σ`. -/
def iterIdeal (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) : X.IdealSheafData :=
  ∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom

theorem iterIdeal_def (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    I.iterIdeal σ n = ∏ k ∈ Finset.range n, I.comap ((End.of σ) ^ k).asHom := (rfl)

@[simp]
theorem iterIdeal_zero (I : X.IdealSheafData) (σ : X ⟶ X) : iterIdeal I σ 0 = ⊤ := by
  simp [iterIdeal]

@[simp]
theorem iterIdeal_one (I : X.IdealSheafData) (σ : X ⟶ X) : iterIdeal I σ 1 = I := by
  simp [iterIdeal]

theorem iterIdeal_succ (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    iterIdeal I σ (n + 1) = iterIdeal I σ n * I.comap ((End.of σ) ^ n).asHom := by
  simp [iterIdeal, Finset.prod_range_succ]

theorem iterIdeal_succ' (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    iterIdeal I σ (n + 1) = I * (iterIdeal I σ n).comap σ := by
  rw [iterIdeal, Finset.prod_range_succ', pow_zero_asHom, Scheme.IdealSheafData.comap_id, mul_comm]
  congr 1
  rw [iterIdeal, Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, ← pow_succ_asHom]

theorem iterIdeal_add (I : X.IdealSheafData) (σ : X ⟶ X) (m n : ℕ) :
    iterIdeal I σ (m + n) = iterIdeal I σ m * (iterIdeal I σ n).comap ((End.of σ) ^ m).asHom := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, iterIdeal_succ', iterIdeal_succ', ih, Scheme.IdealSheafData.comap_mul,
      ← Scheme.IdealSheafData.comap_comp, ← pow_succ_asHom, mul_assoc]

/-- The support of `iterIdeal I σ n` is the supremum of the supports of its pullback factors. -/
theorem support_iterIdeal (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (iterIdeal I σ n).support =
      (Finset.range n).sup fun k ↦ (I.comap ((End.of σ) ^ k).asHom).support := by
  rw [iterIdeal, Scheme.IdealSheafData.support_finset_prod]

theorem compl_support_iterIdeal_succ' (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (iterIdeal I σ (n + 1)).support.compl =
      I.support.compl ⊓ σ ⁻¹ᵁ (iterIdeal I σ n).support.compl := by
  rw [iterIdeal_succ', compl_support_mul, compl_support_comap]

/-- Enlarging the open complement is preserved by `iterIdeal`. -/
theorem compl_support_iterIdeal_mono (σ : X ⟶ X) {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl) (n : ℕ) :
    (iterIdeal I' σ n).support.compl ≤ (iterIdeal I σ n).support.compl := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [compl_support_iterIdeal_succ', compl_support_iterIdeal_succ']
    exact inf_le_inf h (σ.preimage_mono ih)

/-- Pullback along an equivariant morphism commutes with `iterIdeal`. -/
theorem comap_iterIdeal {σ : X ⟶ X} {σ' : X' ⟶ X'} {h : X' ⟶ X}
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) (n : ℕ) :
    (iterIdeal I σ n).comap h = iterIdeal (I.comap h) σ' n := by
  rw [iterIdeal, iterIdeal, Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, End.pow_asHom_comm_of_comp_eq hcomm k,
    Scheme.IdealSheafData.comap_comp]

/-- The iterated divisor is effective Cartier precisely when each factor is. -/
theorem isEffectiveCartier_iterIdeal_iff (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (I.iterIdeal σ n).IsEffectiveCartier ↔
      ∀ k < n, (I.comap ((End.of σ) ^ k).asHom).IsEffectiveCartier := by
  simp only [iterIdeal, TauCeti.isEffectiveCartier_prod_iff, Finset.mem_range]

/-- If `I` is effective Cartier and `σ` is flat, each `I.iterIdeal σ n` is effective Cartier. -/
theorem isEffectiveCartier_iterIdeal_of_flat {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (σ : X ⟶ X) [Flat σ] (n : ℕ) : (I.iterIdeal σ n).IsEffectiveCartier :=
  (I.isEffectiveCartier_iterIdeal_iff σ n).mpr fun k _ ↦ hI.comap ((End.of σ) ^ k).asHom

/-- If the complement of `V(I)` is forward-invariant under `σ`, then it is contained in the
complement of `V(iterIdeal I σ n)` for every `n`. -/
theorem compl_support_le_compl_support_iterIdeal_of_invariant {σ : X ⟶ X} {I : X.IdealSheafData}
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    I.support.compl ≤ (iterIdeal I σ n).support.compl := by
  induction n with
  | zero =>
    simp only [iterIdeal_zero, support_top]
    exact fun x _ ↦ Set.mem_compl_iff _ _ |>.mpr (by simp)
  | succ n ih =>
    rw [compl_support_iterIdeal_succ']
    exact le_inf le_rfl (hinv.trans (σ.preimage_mono ih))

/-- On a forward-invariant pole complement, `iterIdeal I σ n` has the same open complement as `I`
for every `n ≠ 0`. -/
theorem compl_support_iterIdeal_eq_of_invariant {σ : X ⟶ X} {I : X.IdealSheafData}
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) {n : ℕ} (hn : n ≠ 0) :
    (iterIdeal I σ n).support.compl = I.support.compl := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    refine le_antisymm ?_ (compl_support_le_compl_support_iterIdeal_of_invariant hinv (n + 1))
    rw [compl_support_iterIdeal_succ']
    exact inf_le_left

end AlgebraicGeometry.Scheme.IdealSheafData
