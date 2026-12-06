/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs

/-!
# The pentagon for inverse F-matrices

The F-matrices express left-associated fusion bases in right-associated ones. Consequently,
the forward associator of the graded matrix model uses the inverse F-matrices. This file
derives their pentagon equation (`TauCeti.FSymbols.pentagon_inv`) from the pentagon for F
and the two inverse laws.

The proof regards the five elementary changes of fusion coordinates as equivalences of
coefficient functions. The F-pentagon identifies the composites along the two paths around
the pentagon; taking inverse equivalences gives the corresponding identity for Finv.
All fusion multiplicities are allowed, including zero, and no nontriviality assumption on
the coefficient semiring is needed.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, equation (177) and Fig. 17a, for the F-matrix convention and pentagon.
-/

public section

open scoped Matrix

namespace TauCeti.FSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {R : Type v} [CommSemiring R] {N : FusionRules ι} (P : FSymbols R N)

private abbrev LeftComb (A B C D E : ι) :=
  Σ p, Fin (N.N A B p) × N.Left p C D E

private abbrev PairPairs (A B C D E : ι) :=
  Σ p, Fin (N.N A B p) × N.Right p C D E

private abbrev RightComb (A B C D E : ι) :=
  Σ r, Fin (N.N C D r) × N.Right A B r E

private abbrev LeftMiddle (A B C D E : ι) :=
  Σ q, N.Right A B C q × Fin (N.N q D E)

private abbrev RightMiddle (A B C D E : ι) :=
  Σ s, N.Left B C D s × Fin (N.N A s E)

variable (A B C D E : ι)

-- The short path: ((AB)C)D → (AB)(CD) → A(B(CD)).
private def short₁ : (PairPairs (N := N) A B C D E → R) ≃ (LeftComb (N := N) A B C D E → R) where
  toFun x v := (P.F v.1 C D E *ᵥ fun y ↦ x ⟨v.1, v.2.1, y⟩) v.2.2
  invFun x v := (P.Finv v.1 C D E *ᵥ fun y ↦ x ⟨v.1, v.2.1, y⟩) v.2.2
  left_inv x := by
    funext v
    simpa only [P.Finv_mul_F, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨v.1, v.2.1, y⟩)
        (P.Finv v.1 C D E) (P.F v.1 C D E)) v.2.2
  right_inv x := by
    funext v
    simpa only [P.F_mul_Finv, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨v.1, v.2.1, y⟩)
        (P.F v.1 C D E) (P.Finv v.1 C D E)) v.2.2

private def short₂ : (RightComb (N := N) A B C D E → R) ≃ (PairPairs (N := N) A B C D E → R) where
  toFun x v := (P.F A B v.2.2.1 E *ᵥ fun y ↦ x ⟨v.2.2.1, v.2.2.2.1, y⟩)
    ⟨v.1, v.2.1, v.2.2.2.2⟩
  invFun x v := (P.Finv A B v.1 E *ᵥ fun y ↦ x ⟨y.1, y.2.1, v.1, v.2.1, y.2.2⟩) v.2.2
  left_inv x := by
    funext v
    simpa only [P.Finv_mul_F, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨v.1, v.2.1, y⟩)
        (P.Finv A B v.1 E) (P.F A B v.1 E)) v.2.2
  right_inv x := by
    funext v
    simpa only [P.F_mul_Finv, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨y.1, y.2.1, v.2.2.1, v.2.2.2.1, y.2.2⟩)
        (P.F A B v.2.2.1 E) (P.Finv A B v.2.2.1 E)) ⟨v.1, v.2.1, v.2.2.2.2⟩

-- The long path: ((AB)C)D → (A(BC))D → A((BC)D) → A(B(CD)).
private def long₁ : (LeftMiddle (N := N) A B C D E → R) ≃ (LeftComb (N := N) A B C D E → R) where
  toFun x v := (P.F A B C v.2.2.1 *ᵥ fun y ↦ x ⟨v.2.2.1, y, v.2.2.2.2⟩)
    ⟨v.1, v.2.1, v.2.2.2.1⟩
  invFun x v := (P.Finv A B C v.1 *ᵥ fun y ↦ x ⟨y.1, y.2.1, v.1, y.2.2, v.2.2⟩) v.2.1
  left_inv x := by
    funext v
    simpa only [P.Finv_mul_F, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨v.1, y, v.2.2⟩)
        (P.Finv A B C v.1) (P.F A B C v.1)) v.2.1
  right_inv x := by
    funext v
    simpa only [P.F_mul_Finv, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨y.1, y.2.1, v.2.2.1, y.2.2, v.2.2.2.2⟩)
        (P.F A B C v.2.2.1) (P.Finv A B C v.2.2.1)) ⟨v.1, v.2.1, v.2.2.2.1⟩

private def long₂ : (RightMiddle (N := N) A B C D E → R) ≃ (LeftMiddle (N := N) A B C D E → R) where
  toFun x v := (P.F A v.2.1.1 D E *ᵥ fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)
    ⟨v.1, v.2.1.2.2, v.2.2⟩
  invFun x v := (P.Finv A v.2.1.1 D E *ᵥ fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)
    ⟨v.1, v.2.1.2.2, v.2.2⟩
  left_inv x := by
    funext v
    simpa only [P.Finv_mul_F, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)
        (P.Finv A v.2.1.1 D E) (P.F A v.2.1.1 D E)) ⟨v.1, v.2.1.2.2, v.2.2⟩
  right_inv x := by
    funext v
    simpa only [P.F_mul_Finv, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)
        (P.F A v.2.1.1 D E) (P.Finv A v.2.1.1 D E)) ⟨v.1, v.2.1.2.2, v.2.2⟩

private def long₃ : (RightComb (N := N) A B C D E → R) ≃ (RightMiddle (N := N) A B C D E → R) where
  toFun x v := (P.F B C D v.1 *ᵥ fun y ↦ x ⟨y.1, y.2.1, v.1, y.2.2, v.2.2⟩) v.2.1
  invFun x v := (P.Finv B C D v.2.2.1 *ᵥ fun y ↦ x ⟨v.2.2.1, y, v.2.2.2.2⟩)
    ⟨v.1, v.2.1, v.2.2.2.1⟩
  left_inv x := by
    funext v
    simpa only [P.Finv_mul_F, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨y.1, y.2.1, v.2.2.1, y.2.2, v.2.2.2.2⟩)
        (P.Finv B C D v.2.2.1) (P.F B C D v.2.2.1)) ⟨v.1, v.2.1, v.2.2.2.1⟩
  right_inv x := by
    funext v
    simpa only [P.F_mul_Finv, Matrix.one_mulVec] using
      congrFun (Matrix.mulVec_mulVec (fun y ↦ x ⟨v.1, y, v.2.2⟩)
        (P.F B C D v.1) (P.Finv B C D v.1)) v.2.1

private theorem pentagon_equiv :
    (short₂ P A B C D E).trans (short₁ P A B C D E) =
      ((long₃ P A B C D E).trans (long₂ P A B C D E)).trans (long₁ P A B C D E) := by
  apply Equiv.ext
  intro x
  funext v
  rcases v with ⟨p, i₁, q, i₂, i₃⟩
  simp only [Equiv.trans_apply, short₁, short₂, long₁, long₂, long₃, Equiv.coe_fn_mk,
    Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [← mul_assoc]
  -- Group both paths by their final fusion channel before applying the entrywise pentagon.
  conv_lhs => enter [2, r, 2, k]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_lhs => enter [2, r, 2, k, 2, s]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_lhs => enter [2, r, 2, k, 2, s, 2, m]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, t, 2, h, 2, j, 2, s]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, t, 2, h]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, t]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r, 2, t, 2, h, 2, j, 2, s]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, t, 2, h]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, t]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r, 2, k, 2, t]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, t, 2, h, 2, j]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, t]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, m, 2, t, 2, h]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, m, 2, t]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, m]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  simp_rw [← Finset.sum_mul, P.pentagon]

/-- The inverse F-matrices satisfy the pentagon with both paths reversed. This is the
entrywise coherence equation for the forward associator in the graded matrix model. -/
theorem pentagon_inv (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s))
    (n : Fin (N.N A s E)) :
    ∑ l : Fin (N.N p r E),
        P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ =
      ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
        P.Finv B C D s ⟨r, k, m⟩ ⟨t, x, z⟩ * P.Finv A t D E ⟨s, z, n⟩ ⟨q, y, i₃⟩ *
          P.Finv A B C q ⟨t, x, y⟩ ⟨p, i₁, i₂⟩ := by
  -- Compare the labels and then the natural-number coordinates to avoid dependent equality
  -- when selecting a single channel from the iterated sums.
  let w : LeftComb (N := N) A B C D E → R := fun v ↦
    if v.1 = p ∧ v.2.1.val = i₁.val ∧ v.2.2.1 = q ∧
      v.2.2.2.1.val = i₂.val ∧ v.2.2.2.2.val = i₃.val then 1 else 0
  have h := congrArg (fun e ↦ e.symm w ⟨r, k, s, m, n⟩) (pentagon_equiv P A B C D E)
  simp only [Equiv.symm_trans_apply, short₁, short₂, long₁, long₂, long₃,
    Equiv.coe_fn_symm_mk, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Fintype.sum_prod_type, Finset.mul_sum] at h
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_inj, ← mul_assoc, w] at h
  conv_rhs => enter [2, t, 2, x]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  exact h

end TauCeti.FSymbols
