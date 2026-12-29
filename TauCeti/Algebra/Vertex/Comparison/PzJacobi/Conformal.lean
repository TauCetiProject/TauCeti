/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.State
public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.Coefficient

/-! # The conformal brackets of the actual completed evaluation -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D) (l z : ℂ) (c : ℂ)

private theorem conformalTerm (p i : ℕ) (x : M) (y : N) :
    let I := evaluateCompleted hB hC F l
    (↑(nativeJacobiTerm A.conformalVector_mem_grading_two 0 F c p hB hC l z i x y) : P) =
      (if i = 0 then D.L ((p : ℤ) - 1) (I x y (c + ((p : ℤ) - 1 : ℤ)) : P) else 0) -
      ((p.choose i : ℂ) * z ^ ((p : ℤ) - i)) • (I (B.L ((i : ℤ) - 1) x) y c : P) -
      (if i = 0 then (I x (C.L ((p : ℤ) - 1) y) c : P) else 0) := by
  rw [coe_nativeJacobiTerm_apply]
  dsimp only
  rw [TauCeti.VertexOperator.Pz.iterate_signed_choose, Ring.choose_natCast]
  have hmode (k : ℤ) : k - 1 + 1 = k := by omega
  by_cases hi : i = 0
  · subst i
    have hidx : (c - ((2 - ((p : ℤ) + 0 - (0 : ℕ)) - 1 : ℤ) : ℂ)) =
        c + ((p : ℤ) - 1 : ℤ) := by push_cast; ring
    rw [hidx]
    simp [L_def, hmode]
  · have hz : Ring.choose (0 : ℤ) i = 0 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi), Nat.cast_zero]
    simp [hi, hz, L_def, hmode]

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)]
  (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
  (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

/-- Taking the two indicated Laurent coefficients of the conformal-vector Jacobi equation
gives the bracket with the actual native conformal modes at each completed projection. -/
theorem completed_conformalBracket (p : ℕ) (x : M) (y : N)
    (h : stateJacobiCoeff hB hC F 0 p l z c hF hz htr A.conformalVector = 0) :
    let I := evaluateCompleted hB hC F l
    D.L ((p : ℤ) - 1) (I x y (c + ((p : ℤ) - 1 : ℤ)) : P) =
      (I x (C.L ((p : ℤ) - 1) y) c : P) +
      ∑ t ∈ Finset.range (p + 1),
        ((p.choose t : ℂ) * z ^ t) • (I (B.L ((p : ℤ) - 1 - t) x) y c : P) := by
  dsimp only
  let w (i : ℕ) := nativeJacobiTerm A.conformalVector_mem_grading_two 0 F c p hB hC l z i x y
  obtain ⟨_, _, he⟩ := nativeJacobiCoeff_eq_finsum A.conformalVector_mem_grading_two 0 F c p
    hB hC l z hF hz htr x y
  rw [stateJacobiCoeff_of_mem hB hC F 0 p l z c hF hz htr A.conformalVector_mem_grading_two] at h
  change (∑ᶠ i, w i) = _ at he
  have htail : Function.support w ⊆ Finset.range (p + 1) := by
    intro i hi
    by_contra hn
    have hpi : p < i := by
      have hb : i ∉ Finset.range (p + 1) := hn
      rw [Finset.mem_range] at hb
      omega
    apply hi
    apply Subtype.ext
    simp only [w, Submodule.coe_zero, conformalTerm, Nat.choose_eq_zero_of_lt hpi,
      Nat.cast_zero, zero_mul, zero_smul, ite_eq_right (by omega : i ≠ 0), sub_zero]
  rw [finsum_eq_sum_of_support_subset _ htail, h, LinearMap.zero_apply, LinearMap.zero_apply] at he
  have hP := congrArg (fun v : Weight D c ↦ (v : P)) he
  simp only [Submodule.coe_sum, w, conformalTerm, Submodule.coe_zero, Finset.sum_sub_distrib] at hP
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true] at hP
  have hreflect :
      (∑ i ∈ Finset.range (p + 1),
          ((p.choose i : ℂ) * z ^ ((p : ℤ) - i)) •
            (evaluateCompleted hB hC F l (B.L ((i : ℤ) - 1) x) y c : P)) =
      ∑ t ∈ Finset.range (p + 1),
          ((p.choose t : ℂ) * z ^ t) •
            (evaluateCompleted hB hC F l (B.L ((p : ℤ) - 1 - t) x) y c : P) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro t ht
    have htp : t ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    rw [Nat.add_sub_cancel, Nat.choose_symm htp, Nat.cast_sub htp]
    have h₁ : (p : ℤ) - ((p : ℤ) - t) = t := by omega
    have h₂ : (p : ℤ) - t - 1 = (p : ℤ) - 1 - t := by omega
    rw [h₁, h₂, zpow_natCast]
  rw [hreflect] at hP
  rw [sub_eq_zero, sub_eq_iff_eq_add] at hP
  simpa only [add_comm] using hP

end TauCeti.VertexOperator.WeightCompletion
