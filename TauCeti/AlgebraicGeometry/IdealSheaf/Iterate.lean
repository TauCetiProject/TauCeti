/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.CategoryTheory.Endomorphism.Power
import TauCeti.Topology.Sets.Closeds

/-!
# Products of successive pullbacks of an ideal sheaf

For an endomorphism `σ`, `I.iterIdeal σ n` is the product of the first `n` pullbacks of `I`.
When each factor defines an effective Cartier divisor, the product defines their sum.
For positive `n`, an invariant open complement of `I` is also the complement of the product.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X X' : Scheme.{u}}

/-- The product of the ideals obtained by pulling back `I` along the first `n` powers of `σ`.
If each factor defines an effective Cartier divisor, this product defines the sum
`∑ k < n, (σ^k)^* D`, where `D` is defined by `I`. For `n = 0` this is the zero divisor. -/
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

/-- Split the product after the first `m` factors and pull back the remaining product by `σ^m`. -/
theorem iterIdeal_add (I : X.IdealSheafData) (σ : X ⟶ X) (m n : ℕ) :
    iterIdeal I σ (m + n) = iterIdeal I σ m * (iterIdeal I σ n).comap ((End.of σ) ^ m).asHom := by
  simp only [iterIdeal_def, Finset.prod_range_add, Scheme.IdealSheafData.comap_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.add_comm m k, pow_add, End.mul_asHom, Scheme.IdealSheafData.comap_comp]

/-- Prepend the first factor to the product pulled back along `σ`. -/
theorem iterIdeal_succ' (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    iterIdeal I σ (n + 1) = I * (iterIdeal I σ n).comap σ := by
  simpa only [Nat.add_comm 1 n, iterIdeal_one, pow_one] using iterIdeal_add I σ 1 n

/-- Append the last pullback factor. -/
theorem iterIdeal_succ (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    iterIdeal I σ (n + 1) = iterIdeal I σ n * I.comap ((End.of σ) ^ n).asHom := by
  rw [iterIdeal_add, iterIdeal_one]

/-- The successor pole complement intersects the previous one with the pullback of the
original complement along `σ^n`. -/
theorem compl_support_iterIdeal_succ (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (iterIdeal I σ (n + 1)).support.compl =
      (iterIdeal I σ n).support.compl ⊓ ((End.of σ) ^ n).asHom ⁻¹ᵁ I.support.compl := by
  rw [iterIdeal_succ, compl_support_mul, compl_support_comap]

/-- The successor pole complement intersects the original one with the pullback of the
previous complement along `σ`. -/
theorem compl_support_iterIdeal_succ' (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) :
    (iterIdeal I σ (n + 1)).support.compl =
      I.support.compl ⊓ σ ⁻¹ᵁ (iterIdeal I σ n).support.compl := by
  rw [iterIdeal_succ', compl_support_mul, compl_support_comap]

/-- A point belongs to the iterated pole complement if its images under the powers
`σ^k` for `0 ≤ k < n` all belong to the original pole complement. -/
theorem mem_compl_support_iterIdeal (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) (x : X) :
    x ∈ (iterIdeal I σ n).support.compl ↔
      ∀ k < n, ((End.of σ) ^ k).asHom x ∈ I.support.compl := by
  induction n with
  | zero => rw [iterIdeal_zero, support_top, TopologicalSpace.Closeds.compl_bot]; simp
  | succ n ih =>
    rw [compl_support_iterIdeal_succ, TopologicalSpace.Opens.mem_inf, ih,
      Nat.forall_lt_succ_right, Scheme.Hom.mem_preimage]

/-- A point avoids the support of an iterated ideal exactly when each of its first `n` images
avoids the original support. -/
@[simp] theorem notMem_support_iterIdeal (I : X.IdealSheafData) (σ : X ⟶ X) (n : ℕ) (x : X) :
    x ∉ (iterIdeal I σ n).support ↔ ∀ k < n, ((End.of σ) ^ k).asHom x ∉ I.support := by
  simpa only [TopologicalSpace.Closeds.mem_compl] using mem_compl_support_iterIdeal I σ n x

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
  simp only [iterIdeal_def, Scheme.IdealSheafData.comap_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Scheme.IdealSheafData.comap_comp,
    End.pow_asHom_comm_of_comp_eq (End.of σ) (End.of σ') hcomm k, Scheme.IdealSheafData.comap_comp]

/-- If the complement of `V(I)` is forward-invariant under `σ`, then it is contained in the
complement of `V(iterIdeal I σ n)` for every `n`. -/
theorem compl_support_le_compl_support_iterIdeal_of_invariant {σ : X ⟶ X} {I : X.IdealSheafData}
    (hinv : I.support.compl ≤ σ ⁻¹ᵁ I.support.compl) (n : ℕ) :
    I.support.compl ≤ (iterIdeal I σ n).support.compl := by
  induction n with
  | zero => rw [iterIdeal_zero, support_top, TopologicalSpace.Closeds.compl_bot]; exact le_top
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
