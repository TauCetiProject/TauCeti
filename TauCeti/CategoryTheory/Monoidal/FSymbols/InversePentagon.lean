/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The pentagon for inverse F-matrices

The F-matrices express left-associated fusion bases in right-associated ones. This file
derives the pentagon equation for their inverses (`TauCeti.FSymbols.pentagon_inv`) from the
pentagon for F and the two inverse laws. The intended use is the construction of the monoidal
structure on `TauCeti.FSymbols.Model`, whose proposed forward associator uses transposed
inverse F-matrices.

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

-- Mathlib supplies the inverse laws once. Each edge below uses the same mulVec maps as
-- fusionEquiv and its inverse, with the displayed rearrangements of coordinates.
private abbrev fusionEquiv (a b c d : ι) : (N.Right a b c d → R) ≃ (N.Left a b c d → R) :=
  (Matrix.toLin'OfInv (P.Finv_mul_F a b c d) (P.F_mul_Finv a b c d)).toEquiv

variable (A B C D E : ι)

-- The short path: ((AB)C)D → (AB)(CD) → A(B(CD)).
private def short₁ : (PairPairs (N := N) A B C D E → R) ≃ (LeftComb (N := N) A B C D E → R) where
  toFun x v := (P.F v.1 C D E *ᵥ fun y ↦ x ⟨v.1, v.2.1, y⟩) v.2.2
  invFun x v := (P.Finv v.1 C D E *ᵥ fun y ↦ x ⟨v.1, v.2.1, y⟩) v.2.2
  left_inv x := by
    funext v
    exact congrFun ((fusionEquiv P v.1 C D E).symm_apply_apply
      (fun y ↦ x ⟨v.1, v.2.1, y⟩)) v.2.2
  right_inv x := by
    funext v
    exact congrFun ((fusionEquiv P v.1 C D E).apply_symm_apply
      (fun y ↦ x ⟨v.1, v.2.1, y⟩)) v.2.2

private def short₂ : (RightComb (N := N) A B C D E → R) ≃ (PairPairs (N := N) A B C D E → R) where
  toFun x v := (P.F A B v.2.2.1 E *ᵥ fun y ↦ x ⟨v.2.2.1, v.2.2.2.1, y⟩)
    ⟨v.1, v.2.1, v.2.2.2.2⟩
  invFun x v := (P.Finv A B v.1 E *ᵥ fun y ↦ x ⟨y.1, y.2.1, v.1, v.2.1, y.2.2⟩) v.2.2
  left_inv x := by
    funext v
    exact congrFun ((fusionEquiv P A B v.1 E).symm_apply_apply
      (fun y ↦ x ⟨v.1, v.2.1, y⟩)) v.2.2
  right_inv x := by
    funext v
    exact congrFun ((fusionEquiv P A B v.2.2.1 E).apply_symm_apply
      (fun y ↦ x ⟨y.1, y.2.1, v.2.2.1, v.2.2.2.1, y.2.2⟩)) ⟨v.1, v.2.1, v.2.2.2.2⟩

-- The long path: ((AB)C)D → (A(BC))D → A((BC)D) → A(B(CD)).
private def long₁ : (LeftMiddle (N := N) A B C D E → R) ≃ (LeftComb (N := N) A B C D E → R) where
  toFun x v := (P.F A B C v.2.2.1 *ᵥ fun y ↦ x ⟨v.2.2.1, y, v.2.2.2.2⟩)
    ⟨v.1, v.2.1, v.2.2.2.1⟩
  invFun x v := (P.Finv A B C v.1 *ᵥ fun y ↦ x ⟨y.1, y.2.1, v.1, y.2.2, v.2.2⟩) v.2.1
  left_inv x := by
    funext v
    exact congrFun ((fusionEquiv P A B C v.1).symm_apply_apply
      (fun y ↦ x ⟨v.1, y, v.2.2⟩)) v.2.1
  right_inv x := by
    funext v
    exact congrFun ((fusionEquiv P A B C v.2.2.1).apply_symm_apply
      (fun y ↦ x ⟨y.1, y.2.1, v.2.2.1, y.2.2, v.2.2.2.2⟩)) ⟨v.1, v.2.1, v.2.2.2.1⟩

private def long₂ : (RightMiddle (N := N) A B C D E → R) ≃ (LeftMiddle (N := N) A B C D E → R) where
  toFun x v := (P.F A v.2.1.1 D E *ᵥ fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)
    ⟨v.1, v.2.1.2.2, v.2.2⟩
  invFun x v := (P.Finv A v.2.1.1 D E *ᵥ fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)
    ⟨v.1, v.2.1.2.2, v.2.2⟩
  left_inv x := by
    funext v
    exact congrFun ((fusionEquiv P A v.2.1.1 D E).symm_apply_apply
      (fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)) ⟨v.1, v.2.1.2.2, v.2.2⟩
  right_inv x := by
    funext v
    exact congrFun ((fusionEquiv P A v.2.1.1 D E).apply_symm_apply
      (fun y ↦ x ⟨y.1, ⟨v.2.1.1, v.2.1.2.1, y.2.1⟩, y.2.2⟩)) ⟨v.1, v.2.1.2.2, v.2.2⟩

private def long₃ : (RightComb (N := N) A B C D E → R) ≃ (RightMiddle (N := N) A B C D E → R) where
  toFun x v := (P.F B C D v.1 *ᵥ fun y ↦ x ⟨y.1, y.2.1, v.1, y.2.2, v.2.2⟩) v.2.1
  invFun x v := (P.Finv B C D v.2.2.1 *ᵥ fun y ↦ x ⟨v.2.2.1, y, v.2.2.2.2⟩)
    ⟨v.1, v.2.1, v.2.2.2.1⟩
  left_inv x := by
    funext v
    exact congrFun ((fusionEquiv P B C D v.2.2.1).symm_apply_apply
      (fun y ↦ x ⟨y.1, y.2.1, v.2.2.1, y.2.2, v.2.2.2.2⟩)) ⟨v.1, v.2.1, v.2.2.2.1⟩
  right_inv x := by
    funext v
    exact congrFun ((fusionEquiv P B C D v.1).apply_symm_apply
      (fun y ↦ x ⟨v.1, y, v.2.2⟩)) v.2.1

private theorem pentagon_equiv :
    (short₂ P A B C D E).trans (short₁ P A B C D E) =
      ((long₃ P A B C D E).trans (long₂ P A B C D E)).trans (long₁ P A B C D E) := by
  refine Equiv.ext fun x ↦ funext fun v ↦ ?_
  rcases v with ⟨p, i₁, q, i₂, i₃⟩
  simp only [Equiv.trans_apply, short₁, short₂, long₁, long₂, long₃, Equiv.coe_fn_mk,
    Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [← mul_assoc]
  -- Short path after moving l inside: r, k, s, m, n, l.
  conv_lhs => enter [2, r, 2, k]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_lhs => enter [2, r, 2, k, 2, s]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_lhs => enter [2, r, 2, k, 2, s, 2, m]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  -- Long path after moving r outside: r, t, h, j, s, z, n, k, m.
  conv_rhs => enter [2, t, 2, h, 2, j, 2, s]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, t, 2, h]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, t]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => tactic => exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  -- Move k next to r: r, k, t, h, j, s, z, n, m.
  conv_rhs => enter [2, r, 2, t, 2, h, 2, j, 2, s]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, t, 2, h]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, t]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  -- Move s next: r, k, s, t, h, j, z, n, m.
  conv_rhs => enter [2, r, 2, k, 2, t]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  -- Move m next: r, k, s, m, t, h, j, z, n.
  conv_rhs => enter [2, r, 2, k, 2, s, 2, t, 2, h, 2, j]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, t]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  -- Move n last: r, k, s, m, n, t, h, j, z. Both inner sums now match P.pentagon.
  conv_rhs => enter [2, r, 2, k, 2, s, 2, m, 2, t, 2, h]; tactic =>
    exact Finset.sum_comm_cycle (β := R) (s := .univ) (t := .univ) (u := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, m, 2, t]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  conv_rhs => enter [2, r, 2, k, 2, s, 2, m]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)
  simp_rw [← Finset.sum_mul,
    (PreFSymbols.pentagonAt_iff _ A B C D E).mp (P.pentagon A B C D E)]

-- Scalar coordinates let simp select a channel without dependent equalities between Fin types.
omit [Fintype ι] [DecidableEq ι] in
private theorem leftComb_eq_iff (p q : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (v : LeftComb (N := N) A B C D E) :
    v = ⟨p, i₁, q, i₂, i₃⟩ ↔ v.1 = p ∧ v.2.1.val = i₁.val ∧ v.2.2.1 = q ∧
      v.2.2.2.1.val = i₂.val ∧ v.2.2.2.2.val = i₃.val := by
  rcases v with ⟨p', j₁, q', j₂, j₃⟩
  constructor
  · rintro ⟨⟩
    simp
  · rintro ⟨rfl, h₁, rfl, h₂, h₃⟩
    cases Fin.ext h₁
    cases Fin.ext h₂
    cases Fin.ext h₃
    rfl

-- The reversed short path sends a single left-comb channel to a column of two Finv factors.
private theorem short_symm_single (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s))
    (n : Fin (N.N A s E)) :
    ((short₂ P A B C D E).trans (short₁ P A B C D E)).symm
        (Pi.single ⟨p, i₁, q, i₂, i₃⟩ 1) ⟨r, k, s, m, n⟩ =
      ∑ l : Fin (N.N p r E),
        P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ := by
  simp only [Equiv.symm_trans_apply, short₁, short₂, Equiv.coe_fn_symm_mk,
    Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Pi.single_apply, leftComb_eq_iff, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj]

-- The reversed long path similarly selects the three Finv factors along its internal channels.
private theorem long_symm_single (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s))
    (n : Fin (N.N A s E)) :
    (((long₃ P A B C D E).trans (long₂ P A B C D E)).trans (long₁ P A B C D E)).symm
        (Pi.single ⟨p, i₁, q, i₂, i₃⟩ 1) ⟨r, k, s, m, n⟩ =
      ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
        P.Finv B C D s ⟨r, k, m⟩ ⟨t, x, z⟩ * P.Finv A t D E ⟨s, z, n⟩ ⟨q, y, i₃⟩ *
          P.Finv A B C q ⟨t, x, y⟩ ⟨p, i₁, i₂⟩ := by
  simp only [Equiv.symm_trans_apply, long₁, long₂, long₃, Equiv.coe_fn_symm_mk,
    Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Pi.single_apply, leftComb_eq_iff, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Fin.val_inj, ← mul_assoc]
  -- The expansion orders the remaining channels t, x, z, y; the statement uses t, x, y, z.
  conv_rhs => enter [2, t, 2, x]; tactic =>
    exact Finset.sum_comm (β := R) (s := .univ) (t := .univ)

/-- The inverse F-matrices satisfy the pentagon with both paths reversed. This is the
entrywise coherence equation needed for an associator with transposed inverse F-matrix entries. -/
theorem pentagon_inv (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s))
    (n : Fin (N.N A s E)) :
    ∑ l : Fin (N.N p r E),
        P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ =
      ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
        P.Finv B C D s ⟨r, k, m⟩ ⟨t, x, z⟩ * P.Finv A t D E ⟨s, z, n⟩ ⟨q, y, i₃⟩ *
          P.Finv A B C q ⟨t, x, y⟩ ⟨p, i₁, i₂⟩ := by
  have h := congrArg (fun e ↦ e.symm (Pi.single ⟨p, i₁, q, i₂, i₃⟩ 1) ⟨r, k, s, m, n⟩)
    (pentagon_equiv P A B C D E)
  rw [short_symm_single, long_symm_single] at h
  exact h

end TauCeti.FSymbols
