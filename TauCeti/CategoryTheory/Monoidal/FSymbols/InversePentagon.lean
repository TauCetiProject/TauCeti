/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# The pentagon for inverse F-matrices

The F-matrices express left-associated fusion bases in right-associated ones. This file shows that,
at fixed outer indices, the pentagon equation for the F-matrices of pre-F-symbols is equivalent to
the reversed pentagon equation for their inverses (`TauCeti.PreFSymbols.pentagonAt_iff_inv`), and
deduces the pentagon for the inverses of the F-matrices of F-symbols
(`TauCeti.FSymbols.pentagon_inv`). The intended use is the category `TauCeti.FSymbols.Model`, whose
forward associator uses transposed inverse F-matrices.

The proof regards the five elementary changes of fusion coordinates as linear equivalences of
coefficient functions. The F-pentagon says that the composites along the two paths around the
pentagon agree, which holds exactly when the composites of the inverse equivalences agree.
All fusion multiplicities are allowed, including zero, and no nontriviality assumption on
the coefficient semiring is needed.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, equation (177) and Fig. 17a, for the F-matrix convention and pentagon.
-/

public section

open scoped Matrix

namespace TauCeti.PreFSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {R : Type v} [CommSemiring R] {N : FusionRules ι} (P : PreFSymbols R N)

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

-- Multiplication by F, a linear equivalence of coefficient vectors whose inverse is Finv.
private def fEquiv (a b c d : ι) : (N.Right a b c d → R) ≃ₗ[R] (N.Left a b c d → R) where
  toFun x := P.F a b c d *ᵥ x
  map_add' := Matrix.mulVec_add _
  map_smul' c x := Matrix.mulVec_smul _ c x
  invFun x := P.Finv a b c d *ᵥ x
  left_inv x := by simp only [Matrix.mulVec_mulVec, P.Finv_mul_F, Matrix.one_mulVec]
  right_inv x := by simp only [Matrix.mulVec_mulVec, P.F_mul_Finv, Matrix.one_mulVec]

private theorem fEquiv_apply (a b c d : ι) (x : N.Right a b c d → R) :
    P.fEquiv a b c d x = P.F a b c d *ᵥ x := rfl

private theorem fEquiv_symm_apply (a b c d : ι) (x : N.Left a b c d → R) :
    (P.fEquiv a b c d).symm x = P.Finv a b c d *ᵥ x := rfl

section Reindex

variable {K X Y : Type*} {α β : K → Type*}

/-- Applies a family of linear equivalences in each fibre, after splitting the coordinates of `X`
and `Y` into fixed indices in `K` and fibre coordinates. -/
private def fiberwise (eX : X ≃ Σ k, α k) (eY : Y ≃ Σ k, β k)
    (e : ∀ k, (α k → R) ≃ₗ[R] (β k → R)) : (X → R) ≃ₗ[R] (Y → R) where
  toFun x y := e (eY y).1 (fun a ↦ x (eX.symm ⟨(eY y).1, a⟩)) (eY y).2
  map_add' x x' := funext fun y ↦ congrFun (map_add (e (eY y).1) _ _) _
  map_smul' c x := funext fun y ↦ congrFun (map_smul (e (eY y).1) c _) _
  invFun y x := (e (eX x).1).symm (fun b ↦ y (eY.symm ⟨(eX x).1, b⟩)) (eX x).2
  left_inv x := funext fun z ↦ by
    let G (w : Σ k, β k) : R := e w.1 (fun a ↦ x (eX.symm ⟨w.1, a⟩)) w.2
    have h : (fun b ↦ G (eY (eY.symm ⟨(eX z).1, b⟩))) =
        e (eX z).1 fun a ↦ x (eX.symm ⟨(eX z).1, a⟩) :=
      funext fun b ↦ congrArg G (eY.apply_symm_apply ⟨(eX z).1, b⟩)
    change (e (eX z).1).symm (fun b ↦ G (eY (eY.symm ⟨(eX z).1, b⟩))) (eX z).2 = x z
    rw [h, LinearEquiv.symm_apply_apply]
    exact congrArg x (eX.symm_apply_apply z)
  right_inv y := funext fun z ↦ by
    let G (w : Σ k, α k) : R := (e w.1).symm (fun b ↦ y (eY.symm ⟨w.1, b⟩)) w.2
    have h : (fun a ↦ G (eX (eX.symm ⟨(eY z).1, a⟩))) =
        (e (eY z).1).symm fun b ↦ y (eY.symm ⟨(eY z).1, b⟩) :=
      funext fun a ↦ congrArg G (eX.apply_symm_apply ⟨(eY z).1, a⟩)
    change e (eY z).1 (fun a ↦ G (eX (eX.symm ⟨(eY z).1, a⟩))) (eY z).2 = y z
    rw [h, LinearEquiv.apply_symm_apply]
    exact congrArg y (eY.symm_apply_apply z)

omit [Fintype ι] [DecidableEq ι] in
private theorem fiberwise_apply (eX : X ≃ Σ k, α k) (eY : Y ≃ Σ k, β k)
    (e : ∀ k, (α k → R) ≃ₗ[R] (β k → R)) (x : X → R) (y : Y) :
    fiberwise eX eY e x y = e (eY y).1 (fun a ↦ x (eX.symm ⟨(eY y).1, a⟩)) (eY y).2 :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem fiberwise_symm_apply (eX : X ≃ Σ k, α k) (eY : Y ≃ Σ k, β k)
    (e : ∀ k, (α k → R) ≃ₗ[R] (β k → R)) (y : Y → R) (x : X) :
    (fiberwise eX eY e).symm y x =
      (e (eX x).1).symm (fun b ↦ y (eY.symm ⟨(eX x).1, b⟩)) (eX x).2 :=
  rfl

end Reindex

section Regroup

variable {κ μ : Type*} {A : κ → Type*} {B : κ → Type*} {C : μ → Type*}

-- The five ways the pentagon's coordinates split into fixed indices and one fibre of F.
private def fixFirst : (Σ p, A p × B p) ≃ Σ k : Sigma A, B k.1 where
  toFun v := ⟨⟨v.1, v.2.1⟩, v.2.2⟩
  invFun v := ⟨v.1.1, v.1.2, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def fixLast : (Σ p, B p × A p) ≃ Σ k : Sigma A, B k.1 where
  toFun v := ⟨⟨v.1, v.2.2⟩, v.2.1⟩
  invFun v := ⟨v.1.1, v.2, v.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def fixMiddle {B : κ → μ → Type*} :
    (Σ s, (Σ t, A t × B t s) × C s) ≃ Σ k : Sigma A, Σ s, B k.1 s × C s where
  toFun v := ⟨⟨v.2.1.1, v.2.1.2.1⟩, v.1, v.2.1.2.2, v.2.2⟩
  invFun v := ⟨v.2.1, ⟨v.1.1, v.1.2, v.2.2.1⟩, v.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def fixInnerLast {B : κ → μ → Type*} :
    (Σ p, A p × Σ q, B p q × C q) ≃ Σ k : Sigma C, Σ p, A p × B p k.1 where
  toFun v := ⟨⟨v.2.2.1, v.2.2.2.2⟩, v.1, v.2.1, v.2.2.2.1⟩
  invFun v := ⟨v.2.1, v.2.2.1, v.1.1, v.2.2.2, v.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def fixInnerFirst {B : κ → μ → Type*} :
    (Σ p, A p × Σ r, C r × B p r) ≃ Σ k : Sigma C, Σ p, A p × B p k.1 where
  toFun v := ⟨⟨v.2.2.1, v.2.2.2.1⟩, v.1, v.2.1, v.2.2.2.2⟩
  invFun v := ⟨v.2.1, v.2.2.1, v.1.1, v.1.2, v.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Regroup

variable (A B C D E : ι)

-- The short path: ((AB)C)D → (AB)(CD) → A(B(CD)).
private def short₁ : (PairPairs (N := N) A B C D E → R) ≃ₗ[R] (LeftComb (N := N) A B C D E → R) :=
  fiberwise fixFirst fixFirst fun k ↦ P.fEquiv k.1 C D E

private def short₂ : (RightComb (N := N) A B C D E → R) ≃ₗ[R] (PairPairs (N := N) A B C D E → R) :=
  fiberwise fixFirst fixInnerFirst fun k ↦ P.fEquiv A B k.1 E

-- The long path: ((AB)C)D → (A(BC))D → A((BC)D) → A(B(CD)).
private def long₁ : (LeftMiddle (N := N) A B C D E → R) ≃ₗ[R] (LeftComb (N := N) A B C D E → R) :=
  fiberwise fixLast fixInnerLast fun k ↦ P.fEquiv A B C k.1

private def long₂ :
    (RightMiddle (N := N) A B C D E → R) ≃ₗ[R] (LeftMiddle (N := N) A B C D E → R) :=
  fiberwise fixMiddle fixMiddle fun k ↦ P.fEquiv A k.1 D E

private def long₃ : (RightComb (N := N) A B C D E → R) ≃ₗ[R] (RightMiddle (N := N) A B C D E → R) :=
  fiberwise fixInnerLast fixLast fun k ↦ P.fEquiv B C D k.1

-- Group the short path by its final channel; e moves its internal l-index to the end.
private theorem short_apply (x : RightComb (N := N) A B C D E → R) (p q : ι)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E)) :
    ((short₂ P A B C D E).trans (short₁ P A B C D E)) x ⟨p, i₁, q, i₂, i₃⟩ =
      ∑ w : RightComb (N := N) A B C D E,
        (∑ l : Fin (N.N p w.1 E),
          P.F p C D E ⟨q, i₂, i₃⟩ ⟨w.1, w.2.1, l⟩ *
            P.F A B w.1 E ⟨p, i₁, l⟩ w.2.2) * x w := by
  let e : (Σ r, Fin (N.N C D r) × Fin (N.N p r E) × N.Right A B r E) ≃
      (Σ w : RightComb (N := N) A B C D E, Fin (N.N p w.1 E)) :=
    { toFun := fun ⟨r, k, l, s, m, n⟩ ↦ ⟨⟨r, k, s, m, n⟩, l⟩
      invFun := fun ⟨⟨r, k, s, m, n⟩, l⟩ ↦ ⟨r, k, l, s, m, n⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h := Fintype.sum_equiv e
    (fun ⟨r, k, l, s, m, n⟩ ↦
      P.F p C D E ⟨q, i₂, i₃⟩ ⟨r, k, l⟩ * P.F A B r E ⟨p, i₁, l⟩ ⟨s, m, n⟩ *
        x ⟨r, k, s, m, n⟩)
    (fun ⟨⟨r, k, s, m, n⟩, l⟩ ↦
      P.F p C D E ⟨q, i₂, i₃⟩ ⟨r, k, l⟩ * P.F A B r E ⟨p, i₁, l⟩ ⟨s, m, n⟩ *
        x ⟨r, k, s, m, n⟩) (fun _ ↦ rfl)
  simpa only [LinearEquiv.trans_apply, short₁, short₂, fiberwise_apply, fixFirst, fixInnerFirst,
    fEquiv_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.mulVec,
    dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
    ← mul_assoc] using h

-- Group the long path by the same final channel, retaining t, h, j, z as internal indices.
private theorem long_apply (x : RightComb (N := N) A B C D E → R) (p q : ι)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E)) :
    (((long₃ P A B C D E).trans (long₂ P A B C D E)).trans (long₁ P A B C D E))
        x ⟨p, i₁, q, i₂, i₃⟩ =
      ∑ w : RightComb (N := N) A B C D E,
        (∑ t : ι, ∑ h : Fin (N.N B C t), ∑ j : Fin (N.N A t q),
          ∑ z : Fin (N.N t D w.2.2.1),
            P.F A B C q ⟨p, i₁, i₂⟩ ⟨t, h, j⟩ *
              P.F A t D E ⟨q, j, i₃⟩ ⟨w.2.2.1, z, w.2.2.2.2⟩ *
                P.F B C D w.2.2.1 ⟨t, h, z⟩ ⟨w.1, w.2.1, w.2.2.2.1⟩) * x w := by
  let e : (Σ t, Fin (N.N B C t) × Fin (N.N A t q) ×
        (Σ s, Fin (N.N t D s) × Fin (N.N A s E) ×
          (Σ r, Fin (N.N C D r) × Fin (N.N B r s)))) ≃
      (Σ w : RightComb (N := N) A B C D E,
        Σ t, Fin (N.N B C t) × Fin (N.N A t q) × Fin (N.N t D w.2.2.1)) :=
    { toFun := fun ⟨t, h, j, s, z, n, r, k, m⟩ ↦ ⟨⟨r, k, s, m, n⟩, t, h, j, z⟩
      invFun := fun ⟨⟨r, k, s, m, n⟩, t, h, j, z⟩ ↦ ⟨t, h, j, s, z, n, r, k, m⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h := Fintype.sum_equiv e
    (fun ⟨t, h, j, s, z, n, r, k, m⟩ ↦
      P.F A B C q ⟨p, i₁, i₂⟩ ⟨t, h, j⟩ * P.F A t D E ⟨q, j, i₃⟩ ⟨s, z, n⟩ *
        P.F B C D s ⟨t, h, z⟩ ⟨r, k, m⟩ * x ⟨r, k, s, m, n⟩)
    (fun ⟨⟨r, k, s, m, n⟩, t, h, j, z⟩ ↦
      P.F A B C q ⟨p, i₁, i₂⟩ ⟨t, h, j⟩ * P.F A t D E ⟨q, j, i₃⟩ ⟨s, z, n⟩ *
        P.F B C D s ⟨t, h, z⟩ ⟨r, k, m⟩ * x ⟨r, k, s, m, n⟩) (fun _ ↦ rfl)
  simpa only [LinearEquiv.trans_apply, long₁, long₂, long₃, fiberwise_apply, fixLast, fixMiddle,
    fixInnerLast, fEquiv_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.mulVec,
    dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
    ← mul_assoc] using h

-- The pentagon at fixed outer indices says that the two composites around it agree.
private theorem pentagonAt_iff_equiv :
    P.PentagonAt A B C D E ↔ (short₂ P A B C D E).trans (short₁ P A B C D E) =
      ((long₃ P A B C D E).trans (long₂ P A B C D E)).trans (long₁ P A B C D E) := by
  rw [pentagonAt_iff]
  constructor
  · intro h
    refine LinearEquiv.ext fun x ↦ funext fun v ↦ ?_
    rcases v with ⟨p, i₁, q, i₂, i₃⟩
    rw [short_apply, long_apply]
    simp_rw [h]
  · intro h p q r s i₁ i₂ i₃ k m n
    have hx := congrFun (LinearEquiv.congr_fun h (Pi.single ⟨r, k, s, m, n⟩ 1))
      ⟨p, i₁, q, i₂, i₃⟩
    rw [short_apply, long_apply] at hx
    simpa only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using hx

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
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, short₁, short₂, fiberwise_symm_apply,
    fixFirst, fixInnerFirst, fEquiv_symm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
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
  -- The expansion orders the remaining channels t, x, z, y; the statement uses t, x, y, z.
  calc _ = ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ z : Fin (N.N t D s), ∑ y : Fin (N.N A t q),
        P.Finv B C D s ⟨r, k, m⟩ ⟨t, x, z⟩ * P.Finv A t D E ⟨s, z, n⟩ ⟨q, y, i₃⟩ *
          P.Finv A B C q ⟨t, x, y⟩ ⟨p, i₁, i₂⟩ := by
        simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, long₁, long₂, long₃,
          fiberwise_symm_apply, fixLast, fixMiddle, fixInnerLast, fEquiv_symm_apply,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
          Fintype.sum_prod_type, Finset.mul_sum]
        simp only [Pi.single_apply, leftComb_eq_iff, ite_and, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, Fin.val_inj, ← mul_assoc]
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The pentagon at five fixed outer indices is equivalent to the pentagon for the inverse
F-matrices at the same indices, with both paths reversed. Only the two inverse laws are used. -/
theorem pentagonAt_iff_inv :
    P.PentagonAt A B C D E ↔
      ∀ (p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
        (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)),
        ∑ l : Fin (N.N p r E),
            P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ =
          ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
            P.Finv B C D s ⟨r, k, m⟩ ⟨t, x, z⟩ * P.Finv A t D E ⟨s, z, n⟩ ⟨q, y, i₃⟩ *
              P.Finv A B C q ⟨t, x, y⟩ ⟨p, i₁, i₂⟩ := by
  rw [pentagonAt_iff_equiv]
  constructor
  · intro h p q r s i₁ i₂ i₃ k m n
    rw [← short_symm_single, h, long_symm_single]
  · intro h
    refine LinearEquiv.symm_bijective.injective (LinearEquiv.toLinearMap_injective ?_)
    refine (Pi.basisFun R _).ext fun v ↦ funext fun w ↦ ?_
    rcases v with ⟨p, i₁, q, i₂, i₃⟩
    rcases w with ⟨r, k, s, m, n⟩
    simp only [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap]
    rw [short_symm_single, long_symm_single, h]

end TauCeti.PreFSymbols

namespace TauCeti.FSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {R : Type v} [CommSemiring R] {N : FusionRules ι} (P : FSymbols R N)

/-- The inverse F-matrices satisfy the pentagon with both paths reversed. This is the
entrywise coherence equation needed for an associator with transposed inverse F-matrix entries. -/
theorem pentagon_inv (A B C D E p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r)) (m : Fin (N.N B r s))
    (n : Fin (N.N A s E)) :
    ∑ l : Fin (N.N p r E),
        P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ =
      ∑ t : ι, ∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
        P.Finv B C D s ⟨r, k, m⟩ ⟨t, x, z⟩ * P.Finv A t D E ⟨s, z, n⟩ ⟨q, y, i₃⟩ *
          P.Finv A B C q ⟨t, x, y⟩ ⟨p, i₁, i₂⟩ :=
  (P.pentagonAt_iff_inv A B C D E).mp (P.pentagon A B C D E) p q r s i₁ i₂ i₃ k m n

end TauCeti.FSymbols
