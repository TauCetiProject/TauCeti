/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Grid
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Pi

/-!
# The iterated matrix Leibniz rule on the integer lattice

For lattice functions `w : (Fin n → ℤ) → M` with values in a real vector space, `fwdQuotFunₗ h d`
is the forward difference quotient `fwdQuotFun h d w = h⁻¹ (w(· + d) − w)` as a linear
endomorphism, and for a multi-index `α : Fin n → ℕ`, `fwdQuotFunPow h α = ∏ᵢ D₊ᵢ^{αᵢ}` is the
iterated forward quotient in the coordinate directions (`D₊ᵢ = fwdQuotFunₗ h (Pi.single i 1)`),
the monomial `TauCeti.multiIndexPow` in these commuting quotients. This is the plain-function
counterpart of the iterated quotient `fwdQuotPow` of finitely supported states; it applies to
lattice matrix fields.

The main result is the iterate of the matrix Leibniz rule `fwdQuot_fieldMulVec_apply`: for a
lattice matrix field `a` and a state `v`, with `(a v)(j) = a j *ᵥ v j`,

    D₊^α (a v) (j) = Σ_{β ≤ α} (α choose β) (D₊^{α − β} a)(j + β) *ᵥ D₊^β v (j),

where `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)` (`fwdQuotPow_fieldMulVec_apply`). The coefficient field is
evaluated at the shifted point `j + β`.

This is the iterated Leibniz rule of SymmetricHyperbolicSystems §3.1.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-! ### Iterated forward quotients of lattice functions -/

/-- The forward difference quotient `fwdQuotFun h d` of lattice functions with values in a real
vector space, as a linear endomorphism. -/
noncomputable def fwdQuotFunₗ (h : ℝ) (d : Fin n → ℤ) : Module.End ℝ ((Fin n → ℤ) → M) where
  toFun := fwdQuotFun h d
  map_add' v w := by
    ext j
    simp only [fwdQuotFun_apply, Pi.add_apply]
    module
  map_smul' c w := by
    ext j
    simp only [fwdQuotFun_apply, Pi.smul_apply, RingHom.id_apply]
    module

/-- Applying `fwdQuotFunₗ` is taking the forward difference quotient. -/
@[simp] theorem fwdQuotFunₗ_apply (h : ℝ) (d : Fin n → ℤ) (w : (Fin n → ℤ) → M) :
    fwdQuotFunₗ h d w = fwdQuotFun h d w :=
  (rfl)

/-- Forward difference quotients of lattice functions in two directions commute. -/
theorem commute_fwdQuotFunₗ (h : ℝ) (d d' : Fin n → ℤ) :
    Commute (fwdQuotFunₗ (M := M) h d) (fwdQuotFunₗ h d') := by
  refine LinearMap.ext fun w ↦ funext fun j ↦ ?_
  simp only [mul_apply_eq_comp, fwdQuotFunₗ_apply, fwdQuotFun_apply, add_right_comm j d d']
  module

/-- The iterated forward difference quotient `D₊^α = ∏ᵢ D₊ᵢ^{αᵢ}` of lattice functions with values
in a real vector space, for a multi-index `α`, where `D₊ᵢ = fwdQuotFunₗ h (Pi.single i 1)`. -/
noncomputable def fwdQuotFunPow (h : ℝ) (α : Fin n → ℕ) : Module.End ℝ ((Fin n → ℤ) → M) :=
  multiIndexPow (fun i ↦ fwdQuotFunₗ h (Pi.single i 1)) (fun _ _ ↦ commute_fwdQuotFunₗ h _ _) α

/-- The iterated quotient of order zero is the identity. -/
@[simp] theorem fwdQuotFunPow_zero (h : ℝ) : fwdQuotFunPow (M := M) (n := n) h 0 = 1 :=
  multiIndexPow_zero _ _

/-- Adding the unit multi-index at `i` applies one more forward quotient in direction `i`. -/
theorem fwdQuotFunPow_add_single (h : ℝ) (α : Fin n → ℕ) (i : Fin n) (w : (Fin n → ℤ) → M) :
    fwdQuotFunPow h (α + Pi.single i 1) w = fwdQuotFun h (Pi.single i 1) (fwdQuotFunPow h α w) := by
  rw [fwdQuotFunPow, multiIndexPow_add_single', mul_apply_eq_comp, fwdQuotFunₗ_apply]
  rfl

/-- The iterated quotient of a finitely supported state agrees with that of its underlying lattice
function. -/
theorem coe_fwdQuotPow (h : ℝ) (α : Fin n → ℕ) (v : State n N) :
    (fwdQuotPow h α v : (Fin n → ℤ) → Fin N → ℝ) = fwdQuotFunPow h α v := by
  induction α using multiIndex_induction_add_single with
  | zero => simp
  | add_single α i ih =>
    rw [fwdQuotPow_add_single, fwdQuotFunPow_add_single, ← ih]
    ext j : 1
    simp

/-! ### The iterated Leibniz rule -/

/-- The multi-index binomial coefficient `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)`. -/
def multiIndexChoose (α β : Fin n → ℕ) : ℕ := ∏ i, (α i).choose (β i)

/-- The multi-index binomial coefficient vanishes unless `β ≤ α`. -/
theorem multiIndexChoose_eq_zero_of_not_le {α β : Fin n → ℕ} (h : ¬β ≤ α) :
    multiIndexChoose α β = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, α i < β i := by simpa [Pi.le_def] using h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Pascal's rule in the `i`th coordinate: if `βᵢ > 0`, then
`(α + eᵢ choose β) = (α choose β − eᵢ) + (α choose β)`. -/
theorem multiIndexChoose_add_single_of_pos (α β : Fin n → ℕ) (i : Fin n) (hβ : 0 < β i) :
    multiIndexChoose (α + Pi.single i 1) β =
      multiIndexChoose α (β - Pi.single i 1) + multiIndexChoose α β := by
  classical
  simp only [multiIndexChoose, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.add_apply,
    Pi.sub_apply, Pi.single_eq_same, Nat.choose_succ_left _ _ hβ, add_mul]
  congr 2 <;> refine Finset.prod_congr rfl fun l hl ↦ ?_ <;>
    simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl)]

/-- Pascal's rule in the `i`th coordinate when `βᵢ = 0`: `(α + eᵢ choose β) = (α choose β)`. -/
theorem multiIndexChoose_add_single_of_eq_zero (α β : Fin n → ℕ) (i : Fin n) (hβ : β i = 0) :
    multiIndexChoose (α + Pi.single i 1) β = multiIndexChoose α β := by
  classical
  simp only [multiIndexChoose, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.add_apply, hβ,
    Nat.choose_zero_right, one_mul]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl)]

/-- Pascal's rule in the `i`th coordinate:
`(α + eᵢ choose β) = [βᵢ > 0] (α choose β − eᵢ) + (α choose β)`. -/
theorem multiIndexChoose_add_single (α β : Fin n → ℕ) (i : Fin n) :
    multiIndexChoose (α + Pi.single i 1) β =
      (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) + multiIndexChoose α β := by
  split_ifs with hβ
  · exact multiIndexChoose_add_single_of_pos α β i hβ
  · rw [zero_add, multiIndexChoose_add_single_of_eq_zero α β i (Nat.eq_zero_of_not_pos hβ)]

/-- The lattice point of `β + eᵢ` is the lattice point of `β` plus `eᵢ`. -/
private theorem natCast_add_single (β : Fin n → ℕ) (i : Fin n) :
    (fun l ↦ ((β + Pi.single i 1 : Fin n → ℕ) l : ℤ)) = (fun l ↦ (β l : ℤ)) + Pi.single i 1 := by
  ext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [Pi.single_eq_of_ne hl]

/-- Reindexing the second Pascal summand by `β ↦ β + eᵢ`. -/
private theorem sum_Iic_add_single_pascal {E : Type*} [AddCommMonoid E] (α : Fin n → ℕ)
    (i : Fin n) (f : (Fin n → ℕ) → E) :
    ∑ β ∈ Finset.Iic (α + Pi.single i 1),
        (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) • f β =
      ∑ β ∈ Finset.Iic α, multiIndexChoose α β • f (β + Pi.single i 1) := by
  classical
  have hinj : Set.InjOn (fun β : Fin n → ℕ ↦ β + Pi.single i 1) (Finset.Iic α) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  rw [← Finset.sum_subset (s₁ := (Finset.Iic α).image fun β ↦ β + Pi.single i 1),
    Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hβ : β + Pi.single i 1 - Pi.single i 1 = β := by
      ext l
      simp
    simp [hβ]
  · intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hβ
    exact Finset.mem_Iic.2 fun l ↦ Nat.add_le_add_right (Finset.mem_Iic.1 hγ l) _
  · intro β hβ hβ'
    split_ifs with hpos
    · refine absurd (Finset.mem_image.2 ⟨β - Pi.single i 1, Finset.mem_Iic.2 fun l ↦ ?_, ?_⟩) hβ'
      · have := Finset.mem_Iic.1 hβ l
        by_cases hl : l = i
        · subst hl
          simp only [Pi.add_apply, Pi.single_eq_same] at this
          simp only [Pi.sub_apply, Pi.single_eq_same]
          omega
        · simpa [Pi.single_eq_of_ne hl] using this
      · ext l
        by_cases hl : l = i
        · subst hl
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne hl]
    · simp

/-- Pascal's rule summed over multi-indices:
`Σ_{β ≤ α + eᵢ} (α + eᵢ choose β) T β = Σ_{β ≤ α} (α choose β) (T (β + eᵢ) + T β)`. -/
private theorem sum_Iic_add_single_multiIndexChoose {E : Type*} [AddCommMonoid E] (α : Fin n → ℕ)
    (i : Fin n) (T : (Fin n → ℕ) → E) :
    ∑ β ∈ Finset.Iic (α + Pi.single i 1), multiIndexChoose (α + Pi.single i 1) β • T β =
      ∑ β ∈ Finset.Iic α, multiIndexChoose α β • (T (β + Pi.single i 1) + T β) := by
  classical
  simp only [multiIndexChoose_add_single, add_smul, Finset.sum_add_distrib,
    sum_Iic_add_single_pascal, smul_add]
  congr 1
  refine (Finset.sum_subset
    (fun β hβ ↦ Finset.mem_Iic.2 fun l ↦ (Finset.mem_Iic.1 hβ l).trans (Nat.le_add_right _ _))
    fun β _ hβ ↦ ?_).symm
  rw [multiIndexChoose_eq_zero_of_not_le (mt Finset.mem_Iic.2 hβ), zero_smul]

/-- **Iterated matrix Leibniz rule.** For a lattice matrix field `a` and a state `v`,
`D₊^α (a v)(j) = Σ_{β ≤ α} (α choose β) (D₊^{α − β} a)(j + β) *ᵥ D₊^β v (j)`. The coefficient
field is evaluated at the shifted point `j + β`. -/
theorem fwdQuotPow_fieldMulVec_apply (h : ℝ) (α : Fin n → ℕ)
    (a : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) (j : Fin n → ℤ) :
    fwdQuotPow h α (fieldMulVec a v) j =
      ∑ β ∈ Finset.Iic α, multiIndexChoose α β •
        (fwdQuotFunPow h (α - β) a (j + fun l ↦ (β l : ℤ)) *ᵥ fwdQuotPow h β v j) := by
  classical
  induction α using multiIndex_induction_add_single generalizing j with
  | zero =>
    have h0 : Finset.Iic (0 : Fin n → ℕ) = {0} := by
      ext β
      simp [funext_iff]
    have h00 : (0 : Fin n → ℕ) - 0 = 0 := by
      ext
      simp
    simp [h0, multiIndexChoose, h00, show (fun _ : Fin n ↦ (0 : ℤ)) = 0 from rfl]
  | add_single α i ih =>
    refine Eq.trans ?_ (sum_Iic_add_single_multiIndexChoose α i fun β ↦
      fwdQuotFunPow h (α + Pi.single i 1 - β) a (j + fun l ↦ (β l : ℤ)) *ᵥ
        fwdQuotPow h β v j).symm
    rw [fwdQuotPow_add_single, fwdQuot_apply, ih, ih, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβα : β ≤ α := Finset.mem_Iic.1 hβ
    have h1 : α + Pi.single i 1 - (β + Pi.single i 1) = α - β := by
      ext l
      simp only [Pi.add_apply, Pi.sub_apply]
      omega
    have h2 : α + Pi.single i 1 - β = α - β + Pi.single i 1 := by
      ext l
      simp only [Pi.add_apply, Pi.sub_apply]
      exact Nat.sub_add_comm (hβα l)
    rw [h1, h2, natCast_add_single, fwdQuotPow_add_single, fwdQuotFunPow_add_single,
      fwdQuot_apply, fwdQuotFun_apply, add_right_comm j, ← add_assoc]
    simp only [smul_mulVec, mulVec_smul, mulVec_sub, sub_mulVec, smul_sub, smul_comm h⁻¹]
    module

end TauCeti.SymmetricHyperbolic.LatticeGrid
