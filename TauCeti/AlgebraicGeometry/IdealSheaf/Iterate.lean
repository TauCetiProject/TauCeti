/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.CategoryTheory.Endomorphism

/-!
# Products of successive pullbacks of an ideal sheaf

For an endomorphism `σ`, `I.iterIdeal σ n` is the product of the first `n` pullbacks of `I`.
When each factor defines an effective Cartier divisor, the product defines their sum.
For positive `n`, an invariant open complement of `I` is also the complement of the product.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.End (pow_zero_asHom pow_succ_asHom)

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X X' : Scheme.{u}}

/-- The nonvanishing locus of a product with a pullback maps into the nonvanishing locus
of the second factor. -/
theorem compl_support_mul_comap_le_preimage_right {X Y : Scheme} {σ₁ : X ⟶ Y}
    (I₁ : X.IdealSheafData) (I₂ : Y.IdealSheafData) :
    (I₁ * I₂.comap σ₁).support.compl ≤ σ₁ ⁻¹ᵁ I₂.support.compl :=
  (compl_support_mul_le_right I₁ (I₂.comap σ₁)).trans (compl_support_comap I₂ σ₁).le

/-- The product of the ideals obtained by pulling back `I` along the first `n` powers of `σ`.
If each factor defines an effective Cartier divisor, this product defines the sum
`D + σ^* D + ⋯ + (σ^{n - 1})^* D`, where `D` is defined by `I`. -/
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

theorem iterIdeal_succ' (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    iterIdeal I σ (n + 1) = I * (iterIdeal I σ n).comap σ := by
  rw [iterIdeal, Finset.prod_range_succ', pow_zero_asHom, Scheme.IdealSheafData.comap_id, mul_comm]
  congr 1
  rw [iterIdeal, Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp, ← pow_succ_asHom]

theorem iterIdeal_add (I : X.IdealSheafData) (σ : X ⟶ X) (m n : ℕ) :
    iterIdeal I σ (m + n) = iterIdeal I σ m * (iterIdeal I σ n).comap ((End.of σ) ^ m).asHom := by
  rw [iterIdeal, Finset.prod_range_add, iterIdeal, iterIdeal, Scheme.IdealSheafData.comap_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.add_comm m k, pow_add, End.mul_asHom, Scheme.IdealSheafData.comap_comp]

/-- Append the last pullback factor. -/
theorem iterIdeal_succ (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    iterIdeal I σ (n + 1) = iterIdeal I σ n * I.comap ((End.of σ) ^ n).asHom := by
  rw [iterIdeal_add, iterIdeal_one]

/-- The support of `iterIdeal I σ n` is the supremum of the supports of its pullback factors. -/
theorem support_iterIdeal (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (iterIdeal I σ n).support =
      (Finset.range n).sup fun k ↦ (I.comap ((End.of σ) ^ k).asHom).support := by
  rw [iterIdeal, Scheme.IdealSheafData.support_finset_prod]

theorem compl_support_iterIdeal_succ (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (iterIdeal I σ (n + 1)).support.compl =
      (iterIdeal I σ n).support.compl ⊓ ((End.of σ) ^ n).asHom ⁻¹ᵁ I.support.compl := by
  rw [iterIdeal_succ, compl_support_mul, compl_support_comap]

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
